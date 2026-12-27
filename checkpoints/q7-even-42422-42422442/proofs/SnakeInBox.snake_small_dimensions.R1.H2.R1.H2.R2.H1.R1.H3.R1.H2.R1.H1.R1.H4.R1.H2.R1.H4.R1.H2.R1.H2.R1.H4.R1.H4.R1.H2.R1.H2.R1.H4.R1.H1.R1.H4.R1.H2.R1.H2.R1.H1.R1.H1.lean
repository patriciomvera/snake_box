import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s28017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8560262142076933308496) (lf 57349)) (node (lf 10920940896786378440740) (lf 109955994943504) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107668906181) (lf 8855401035659521736776) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 6789077433839769534472) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140924423) (lf 3187075) (lf 1140924423) (lf 1140924423)) (node (lf 1482805) (lf 1135002774078341148) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 1130533258238197772) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 7231862344203410636812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1225023080250851340) (lf 810734798842003486) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1007677) (lf 9371954882630858309662) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 1130537657895387172) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 8707800032884510294036) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663780156267462668) (lf 900827140072210486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 1135039059036340268) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 13153894427) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 8781623046772594769956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3473751) (lf 9003074085033454960744) (lf 1204363)) (node (lf 11068532865973856059404) (lf 138550142418960) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 9372026971011221946454) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 8560036922513145774088) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 107214061027344) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 9371909845535072895004) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 1130493676355878932) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 8560226075896518934540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147990677) (lf 1144001175226966046) (lf 12147990677) (lf 12147990677)) (node (lf 1466539) (lf 900819985864507432) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 1130537658029604902) (lf 1007709) (lf 1007709)) (node (lf 140204310192311) (lf 828759098526203926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 8265042160611307880494) (lf 15369543813) (lf 15369543813)) (node (lf 876611) (lf 1130531063778312272) (lf 876611) (lf 876611)) (node (lf 3522833) (lf 114360350015526) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 1008918473160097808) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 828747552714588168) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 7969876220142187741192) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093893) (lf 139651063988240) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 7895981169550786134046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482309) (lf 1107970730417373204) (lf 16443482309) (lf 16443482309)) (node (lf 132506789224625) (lf 8781388847497343172622) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819742003734659206) (lf 139651063988264) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091061) (lf 138552827101224) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 138005085290612) (lf 2056395) (lf 2056395)) (node (lf 135255501242552) (lf 135249997512726) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 810742502000967812) (lf 1144031961552699459) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259987013) (lf 7896026217641687826484) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 16846094424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 819740897712603164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 1107970729612066824) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823917) (lf 8707908112678497615880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448981879765196806) (lf 963877533110681628) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9076653869361651925142) (lf 7896026205547059920926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1130531059885998102) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 6051207677487115059220) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275651919880) (lf 138550143377454) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12819292319) (lf 7527091331768779194412) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 12349300792) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 7969822192339821985828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 819750800901554310) (lf 774704900767711248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 7896107283534492270646) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 5239505895649074839560) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 114362363281476) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 118761215164496) (lf 548871)) (node (lf 3154485291) (lf 139646432772112) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013001) (lf 1135039060915388488) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527))) (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864357) (lf 7527091322972686172188) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 1130494775464869902) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 8781388846397831544844) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 900827138461597726) (lf 1543675923) (lf 1543675923)) (node (lf 1007679) (lf 1144008871808172072) (lf 1007679) (lf 1007679)) (node (lf 15101272279) (lf 138000521805862) (lf 15101272279) (lf 15101272279)) (node (lf 13798700558169410289718) (lf 8707908119275567382548) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7527082325669036064814) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 936857579513495579) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457291) (lf 9003056033251550101540) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 1080962874132037648) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1144052858850623584) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 936845488643768328) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740152582155) (lf 109964249595920) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002857885867424759956) (lf 9372026939125384740892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990867) (lf 828747553519894548) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171728) (lf 118756651761676) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 2080563219) (lf 107214061027368) (lf 2080563219) (lf 2080563219)) (node (lf 2056363) (lf 138550679355432) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 101166882185272) (lf 1827037) (lf 1827037)) (node (lf 16577896633) (lf 7969822184643240591382) (lf 16577896633) (lf 16577896633))) (node (node (lf 1400995) (lf 1080976068271767587) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 8855355985369596788782) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 1130538760359821392) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 127554489745446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 1080981565829988368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 891797947497889800) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930564993069) (lf 7969885227341442498568) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918820095354028164) (lf 89620666974236) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015777091751) (lf 9371720695450234617886) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679371776148) (lf 1130494776001740822) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1085498367919390896) (lf 792724803412082702) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870386419851398) (lf 1008913530458210348) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 138554572144680) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1130511270958104632) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 7305658340891777351716) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 138553499082848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 8855337974269622157364) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 1130538761970434152) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 118759604551736) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 16174686381) (lf 138548934410268) (lf 16174686381) (lf 16174686381)) (node (lf 16040648847) (lf 1130481581190922252) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590605) (lf 134149546344456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 7527172388865490616350) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1107970730551590934) (lf 135804250415255) (lf 135804250415255)) (node (lf 204517015322676) (lf 7969669061156398088212) (lf 204517015322676) (lf 204517015322676))) (node (node (lf 237595) (lf 819754099167117364) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1130512371275055172) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 7969876235535350530084) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8486322024707295297670) (lf 1008892084880637968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 9371846809433940754486) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 8707908145663846449220) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 9003074071839315427408) (lf 1138821)) (node (lf 11745452171) (lf 1080958476085461008) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 9371909871923351961676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 792723703497785352) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 1135017067729715228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226405969936) (lf 1130522263255973902) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718443) (lf 792724803277864972) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 963857187447791646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1008901980485435432) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 1130512369261789222) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 7231862349700968775702) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399822) (lf 1144021519950659638) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940559313576148996) (lf 1135006073821233198) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321425) (lf 1044943975603830854) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 936845490657034278) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 963870381587218448) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 7231952413996934955016) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217707533) (lf 117660831105040) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772698647) (lf 900806791724859422) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352197) (lf 1130517865612050452) (lf 14564352197) (lf 14564352197)) (node (lf 132507192107217) (lf 6051207674188580175886) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 109962102112296) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 1008916274136809512) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 138001998282822) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 108861718052886) (lf 16443580633) (lf 16443580633))) (node (node (lf 29140078338053) (lf 138552156905548) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503794375) (lf 1135024765519183918) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 1130531064315183192) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 972891880533196880) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 1144046255204073488) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730827) (lf 972862740790706184) (lf 16040730827) (lf 16040730827)) (node (lf 139104396091627) (lf 8560226073697495678984) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828892453707908) (lf 819744752848519196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100617327796375) (lf 1135002774212558878) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 1130504671606538262) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986913395) (lf 11812323342) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825393673) (lf 810743601377476654) (lf 3825393673) (lf 3825393673)) (node (lf 4228243487) (lf 7527055302971760164908) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1130522266074546232) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 828759099465728036) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 56628003282983) (lf 138554572144707) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852101) (lf 1135019268363616308) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (node (lf 3457321) (lf 130854232637496) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 3557187603) (lf 8264916049926136627228) (lf 3557187603) (lf 3557187603)) (node (lf 1071971074081079438) (lf 138000521592844) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007368016167116) (lf 792711609138135052) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745353871) (lf 1144021518205829148) (lf 11745353871) (lf 11745353871)) (node (lf 3825639465) (lf 8265060166213724373022) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 138000521789476) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 7969732111551181389844) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302683) (lf 963869287243235380) (lf 1302683) (lf 1302683)) (node (lf 1548473) (lf 8855355984270085161004) (lf 1548473) (lf 1548473)) (node (lf 1843423) (lf 1130522266879852612) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174537) (lf 86864103194640) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 1135024766056054838) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 6789041405042750504968) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 129756868477016) (lf 1138823)) (node (lf 59926403915789) (lf 819750793317302288) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 9372026965513663807564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 57731273269289) (lf 8707601867903835865096) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1138699) (lf 86865915133968) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 1135019266753003548) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 10403037198) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 972874285931233292) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 1080971123556745246) (lf 10537312403) (lf 10537312403)) (node (lf 1564851) (lf 918833285130780712) (lf 1564851) (lf 1564851)) (node (lf 1777865) (lf 1044926383417786406) (lf 1777865) (lf 1777865)) (node (lf 16577781943) (lf 8707601875600417259542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302685) (lf 1080973874818842696) (lf 1302685) (lf 1302685)) (node (lf 13490495621) (lf 8264961095818015064110) (lf 13490495621) (lf 13490495621)) (node (lf 1013431976714764496) (lf 13288824902) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375377) (lf 8560118003799113007142) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 963880277192015888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 738675560167014408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 8560117987306438590472) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 16912769040) (lf 95118293049483) (lf 95118293049483)) (node (lf 93694038668630720082395158) (lf 138549068627998) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832836757) (lf 1130531059751780372) (lf 14832836757) (lf 14832836757)) (node (lf 132507191877809) (lf 7231862345302922264590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488007) (lf 123156241842216) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548445) (lf 1008918473160097832) (lf 1548445) (lf 1548445)) (node (lf 1826971) (lf 127555161251944) (lf 1826971) (lf 1826971)) (node (lf 135256306680024) (lf 118757322850326) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1135039059170557998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 1130537661385048152) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 15839133804) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 7526983236581629083676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027382927) (lf 1130533257969762312) (lf 14027382927) (lf 14027382927)) (node (lf 139104127639725) (lf 8707836055084459556872) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 900827138327379996) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 1130517865746268182) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 8707800029585975410702) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972860937) (lf 963877534318641198) (lf 5972860937) (lf 5972860937)) (node (lf 1564847) (lf 7527082324569524437036) (lf 1564847) (lf 1564847)) (node (lf 1810589) (lf 1071957876786708536) (lf 1810589) (lf 1810589)) (node (lf 2089087) (lf 1044931881579905060) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952352403462) (lf 139654889496702) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1135039059573211188) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 16846274670) (lf 16443580645) (lf 16443580645)) (node (lf 3506477) (lf 7969930296323065118788) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3228023) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 6715398554930970476572) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 1130517865075179532) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 82472767504396) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515701) (lf 8265105202209998159902) (lf 1515701) (lf 1515701)) (node (lf 9076770979996205891734) (lf 1130511269615927332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007269) (lf 828759098391986196) (lf 2007269) (lf 2007269))) (node (node (lf 10478020865789331144716) (lf 138550545244212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 1135024765384966188) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1130534361507938372) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 108862657576996) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999397) (lf 1080950779503951888) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 1144052856032051254) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 6789068426640514777096) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 9076770970644182138950) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8707836094666878156880) (lf 90117)) (node (lf 10920940896786378440712) (lf 112155286634512) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 119310502109321) (lf 1135024767264014408) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 7231799291609604079624) (lf 16577798375) (lf 16577798375))) (node (node (lf 2751602697) (lf 3219847) (lf 2751602697) (lf 2751602697)) (node (lf 29140480991253) (lf 9371729701549977747484) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 1130538755796418572) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 7305649320498383061004) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225023080250851336) (lf 819744752982736926) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516147) (lf 1135039058096816158) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 11007123492) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 9076734914359372414996) (lf 2023543) (lf 2023543))) (node (node (lf 10537312397) (lf 918841538581725238) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 9372026947921477763116) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 13154607172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 9076770951952484466724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3490135) (lf 129757942218856) (lf 1335435)) (node (lf 11068532865973856010252) (lf 819754091852234768) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 1144052858179534934) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 8707610875103090622472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 98966985670672) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 1135030261869445148) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 747682760227078164) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 8707800028486463782924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147925125) (lf 1144021518340046878) (lf 12147925125) (lf 12147925125)) (node (lf 1466523) (lf 963870381587218472) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 1130538757541249062) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 936845489583292438) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 319523) (lf 963882476215304259) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1135017068937674798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942147) (lf 1130533262801600592) (lf 942147) (lf 942147)) (node (lf 3424537) (lf 9076770953051996094502) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 1080976068271767568) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 1130504670667014152) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 734173611149213724) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 8264916051025648255006) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832672917) (lf 16845537300) (lf 14832672917) (lf 14832672917)) (node (lf 1085498367919587536) (lf 9002749776382260445198) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963857191810515078) (lf 878300894926897196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 1144031961552699432) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 138005219508342) (lf 1663131) (lf 1663131)) (node (lf 134155989614776) (lf 792724804888477732) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1026919682631049378) (lf 138553498271779) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130533264412213352) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 7969930289725995352120) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 11879702701) (lf 900805692213231644) (lf 11879702701) (lf 11879702701)) (node (lf 13624729743) (lf 1130538755527983112) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 127552476479496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879698046982) (lf 1008892084880957468) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076626847213796245654) (lf 8264961087021922041886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 1130533258909286422) (lf 122610110881991) (lf 122610110881991)) (node (lf 204517015437412) (lf 792716007721582612) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 1261056277933637652) (lf 138550142591022) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 17114325175) (lf 7896026213243641315372) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 16845832248) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 8560118002699601379364) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035927981531652258) (lf 783712100156669968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 8265042165009354391606) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 6051162634893771505672) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 8707836088069808390212) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 8707908152260916215888) (lf 548875)) (node (lf 11745468587) (lf 810742494416699408) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 9372026963314640552008) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 8559964864919107715080) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 8264961085922410414108) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 96767426281486) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 9002749775282748817420) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 918821190502998046) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 819750793317302312) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 828753601303609382) (lf 14564384969) (lf 14564384969)) (node (lf 17114783987) (lf 130851816718356) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551816850382935736334) (lf 138550680248374) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940561512800755778) (lf 7896017207143898185774) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585320401457315920) (lf 1130517868967493702) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 138550545121296) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 1144052859924365424) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404873) (lf 972874285662797832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 24740152582149) (lf 112155286855696) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002839869819446395028) (lf 1144052854287220764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 1130504671472320532) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138960) (lf 129751768203276) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3691241495) (lf 107214463729704) (lf 3691241495) (lf 3691241495)) (node (lf 2056347) (lf 1144014369366392872) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 138001058758712) (lf 1810643) (lf 1810643)) (node (lf 16577798361) (lf 101165136543766) (lf 16577798361) (lf 16577798361))) (node (node (lf 1466531) (lf 1080976071694614604) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 1135019267960963118) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 13959913552) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 936849889374634040) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510375) (lf 138552827101200) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722662989) (lf 8560181037701221892104) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918828891447050372) (lf 783712101566103580) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 7527055295275178770462) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691476) (lf 96767426347030) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1085498367650955440) (lf 6789149494732342476814) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675913) (lf 138550009159724) (lf 1543675913) (lf 1543675913)) (node (lf 4228309039) (lf 1144046255204073512) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1130512370469748792) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 8560036937906308562980) (lf 2056435) (lf 2056435))) (node (node (lf 1368103) (lf 1144037459110920227) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1135017069340327988) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 15570526312) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 8707908139066776682552) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 131953275027628) (lf 1144000075715117084) (lf 131953275027628) (lf 131953275027628)) (node (lf 16040845455) (lf 1130484879725854732) (lf 16040845455) (lf 16040845455)) (node (lf 139104127590573) (lf 135249057988616) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 138548934631452) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772813353) (lf 7896107270340352737310) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 10403102742) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 82473304375316) (lf 16980549875) (lf 16980549875))) (node (node (lf 253979) (lf 900818892459933748) (lf 253979) (lf 253979)) (node (lf 1564857) (lf 8265042159511796252716) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 936856485035114564) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 8560172045895129923620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174565) (lf 1080949679992307728) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 1135019268497834038) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 5534662808028219293704) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391803) (lf 127556503011396) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 129756331606096) (lf 1204357)) (node (lf 15772016811) (lf 138550008184848) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 1135030265090670668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960357789828) (lf 131954482479139) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025196665124454420) (lf 9371846795140289593372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027432137) (lf 1130531059349127182) (lf 14027432137) (lf 14027432137)) (node (lf 16040943791) (lf 7674593209172499939340) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 1008893184392585246) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 138550142418984) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 1130517866820010022) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 7305649325995941199894) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671546511) (lf 918844288233209928) (lf 10671546511) (lf 10671546511)) (node (lf 13758963909) (lf 9371756733043346669614) (lf 13758963909) (lf 13758963909)) (node (lf 15101305049) (lf 1130531063107223622) (lf 15101305049) (lf 15101305049)) (node (lf 3211535) (lf 1044931881714122790) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 1080963973643681808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1130484879457419272) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 7305739390291907379208) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217805837) (lf 123151745310736) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 963857187447570462) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564352149) (lf 972862741596012564) (lf 14564352149) (lf 14564352149)) (node (lf 132507192107185) (lf 6125057700878335901710) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488019) (lf 109964249595944) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 1080973869248479272) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 138002669371472) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 8707800033984021921814) (lf 16443580601) (lf 16443580601))) (node (node (lf 55528894341157) (lf 1144026463994478659) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 1130533263338471512) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 13960085584) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 139654889193488) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 1130522262853320712) (lf 14027415695) (lf 14027415695)) (node (lf 132507057873101) (lf 8707800026287440527368) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 819740898585133084) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 7379508364282998194206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 891797948437413910) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 7231952417295469838350) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972877321) (lf 819750800632234030) (lf 5972877321) (lf 5972877321)) (node (lf 8523341871) (lf 7895990184446622285868) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 1044936279022436408) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 882802294994272292) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88858040197222780681601030) (lf 138554572824688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 1135024765921837108) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 15838961772) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 134152767569976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 7717953587) (lf 1135001674566696988) (lf 7717953587) (lf 7717953587)) (node (lf 1071978771065159822) (lf 1130504670935449612) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368016167084) (lf 6789041407241773760524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 89620801191966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639157) (lf 8855355976573503766558) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 828752501791981604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 8560027921910960783380) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 1269907) (lf 1269907)) (node (lf 1548465) (lf 1135019267826745388) (lf 1548465) (lf 1548465)) (node (lf 17114603743) (lf 1044942876092203076) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 7969885242734605287460) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 783713199668314128) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 1135030263614275638) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 78074452492296) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 8707800060372300988486) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 9076870059731589120088) (lf 1204359)) (node (lf 11068316684945203691532) (lf 918829986595848208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 1144052857508446284) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 90169080578056) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1006739467) (lf 107212987154448) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 9371864809538799108124) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 16845488142) (lf 16174948553) (lf 16174948553)) (node (lf 17114718383) (lf 11812306956) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 138549405138974) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 1008905279020367912) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 1130531060959739942) (lf 15101272265) (lf 15101272265)) (node (lf 16577650871) (lf 8781388851895389683734) (lf 16577650871) (lf 16577650871))) (node (node (lf 1843359) (lf 138551887462467) (lf 1843359) (lf 1843359)) (node (lf 15369609413) (lf 1135007173332877358) (lf 15369609413) (lf 15369609413)) (node (lf 843877) (lf 16845946950) (lf 843877) (lf 843877)) (node (lf 3408145) (lf 8707691956389057855526) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1080973869248479248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 747682759421771784) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 16911982608) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 1144001175226744862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449541) (lf 1130533258775068692) (lf 16443449541) (lf 16443449541)) (node (lf 132507057856721) (lf 7305649321597894688782) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532423) (lf 123158389325864) (lf 118208171532423) (lf 118208171532423)) (node (lf 2072765) (lf 1080976068271767592) (lf 2072765) (lf 2072765)) (node (lf 1728715) (lf 138004279984232) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 127553416003606) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 125906229502117) (lf 1080981571400237142) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1108004265991782488) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 15973351534) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1134993977985187868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845521) (lf 1071941932593037320) (lf 16040845521) (lf 16040845521)) (node (lf 130307900154029) (lf 9002983960264349253640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961376916589078724614) (lf 918820090991370268) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135801968320663) (lf 1135006072747491358) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 972862741730230294) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 9076770939857856561166) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155861) (lf 1008901980485607470) (lf 5973155861) (lf 5973155861)) (node (lf 1564831) (lf 8264952087519248678956) (lf 1564831) (lf 1564831)) (node (lf 16980353229) (lf 1130534360702631992) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 11812503588) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100617059360903) (lf 139654889193539) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 9372026952319524274228) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 16375832692) (lf 15638241477) (lf 15638241477)) (node (lf 3359023) (lf 8560226106682844512324) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 7527055294175667142684) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 972862741059141644) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 6125057699778824273932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44531361882121) (lf 783715955963707422) (lf 44531361882121) (lf 44531361882121)) (node (lf 516157) (lf 1135024764445442078) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 972867689868099620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 11812372500) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164980977407000588) (lf 138551552802868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 1130537660042870852) (lf 2089183) (lf 2089183)) (node (lf 3449251) (lf 114360215797796) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 138549068546064) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 8855355999663247949896) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986798663) (lf 7674512142180183867400) (lf 7986798663) (lf 7986798663)) (node (lf 3260741) (lf 118760544075846) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 9002983999846767853648) (lf 90119)) (node (lf 10920940896786378424328) (lf 131948911853584) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595131529) (lf 1135030264822235208) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 7305586267904576503816) (lf 15638257863) (lf 15638257863))) (node (node (lf 4899086345) (lf 3416479) (lf 4899086345) (lf 4899086345)) (node (lf 64324987412517) (lf 1135006072613273628) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 10403020812) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332567834670) (lf 7969732107153134878732) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1225023080250834952) (lf 878301993499017246) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516139) (lf 1144052854421438494) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 16845668388) (lf 5973401673) (lf 5973401673)) (node (lf 69826975260759) (lf 9076770943156391444500) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14832345229) (lf 963870386754863158) (lf 14832345229) (lf 14832345229)) (node (lf 1663171) (lf 1144052855360962604) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 13154345028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 118758262374436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3539287) (lf 135255768875116) (lf 1597579)) (node (lf 97318390292645) (lf 900818886352863248) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 1135039062526001248) (lf 1925323) (lf 1925323)) (node (lf 13282160193960348811304) (lf 91268592222216) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7453250302387237781643) (lf 100060054863888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 9371954881531346681884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 114358605185036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810733704834072708) (lf 94568939094056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 1008906378532012072) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 11141341222) (lf 680011) (lf 680011)) (node (lf 16577896681) (lf 11812388886) (lf 16577896681) (lf 16577896681))) (node (node (lf 1351843) (lf 1008918473160097827) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7896125293534955274286) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1130534362313244752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 118758396592166) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 138552155930640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 882790748243132424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 107761266884616) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 711654507528044572) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 8855211861385427648542) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443285653) (lf 738675561106538518) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367919587504) (lf 9076536752677232869390) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870386419851410) (lf 900827139401121836) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 138553498271784) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1441947) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 6789149506826970382372) (lf 1040507) (lf 1040507))) (node (node (lf 1026915284114751620) (lf 138553498820704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 1135007173735530548) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 1130534363923857512) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 114361557975096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 132503030849709) (lf 918820090991149084) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040681615) (lf 10402988040) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911371) (lf 1008913529384468508) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 1135007172259135518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1071941933532561430) (lf 135804250415303) (lf 135804250415303)) (node (lf 204517015437364) (lf 6789077440436839301140) (lf 204517015437364) (lf 204517015437364))) (node (node (lf 1261056277933637640) (lf 138551552753710) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819226783) (lf 8264961094718503436332) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 891820483057057819) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 101166076067876) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1035923583015338118) (lf 819740897712504848) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135164195684672269221896) (lf 8855337975369133785142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 792710509358055432) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 9076770969544670511172) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 127557308317776) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 900814488306286608) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 1144052857240010824) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015))) (node (node (lf 9195012228) (lf 3441023) (lf 9195012228) (lf 9195012228)) (node (lf 64324987297813) (lf 1135007172124917788) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 828740405016592398) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 9076536751577721241612) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 900815587817930792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777879) (lf 1130504672680280102) (lf 1777879) (lf 1777879)) (node (lf 16577880279) (lf 792723704437309462) (lf 16577880279) (lf 16577880279))) (node (node (lf 10551960965571011592206) (lf 138550679461942) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953832472922519257092) (lf 8264952088618760306734) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401323098192) (lf 972886381565771846) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244301) (lf 129753378816036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1144013269854748688) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 1130480481410842632) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 1044931879700856840) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957921293) (lf 112163272884240) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 774706000279437342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1130511268542185492) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921232) (lf 6051198666989325418510) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5838725143) (lf 107214597963816) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 918844280247222312) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 138001864065092) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 9076680872263355498518) (lf 16577798329) (lf 16577798329))) (node (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371864819434403758126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 16846028880) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 1044936280431722552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 97318524477583) (lf 138553498271760) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 936833943771676680) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 108860778528776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707914) (lf 810733699330375708) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669479) (lf 7895990176750040891422) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070428668052) (lf 138000521674774) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1085497268139327664) (lf 936845489046421518) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825393685) (lf 138551552737324) (lf 3825393685) (lf 3825393685)) (node (lf 4228309023) (lf 139654889193512) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1130517868027969592) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 8707610890496253411364) (lf 2056427) (lf 2056427))) (node (node (lf 30239724216359) (lf 1144037459110920259) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 9371846808334429126708) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 16846225512) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 127555697705016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 1071978771065159878) (lf 1130494775330652172) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 130307497500845) (lf 5460875833932270125068) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 138551552606236) (lf 10671480967) (lf 10671480967)) (node (lf 3825655861) (lf 1135017067863932958) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 16845553686) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007283) (lf 6789140490831622602772) (lf 2007283) (lf 2007283))) (node (node (lf 221195) (lf 900827139937992756) (lf 221195) (lf 221195)) (node (lf 1564849) (lf 1135017068803457068) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 1130517868833275972) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 8781532974780047196196) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 138548934311952) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9371864823832450269238) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 6051171642093026263048) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 129755526299716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 8707908156658962727000) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1144008871808172048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 9371954907919625748556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 7969732104954111623176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13422895238) (lf 85766403489808) (lf 13422895238) (lf 13422895238)) (node (lf 101716973740197) (lf 8265060165114212745244) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206733) (lf 1130533258372415502) (lf 15101206733) (lf 15101206733)) (node (lf 17114718439) (lf 828759097855115276) (lf 17114718439) (lf 17114718439))) (node (node (lf 3557007381) (lf 1008913529518686238) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 1144009971319816232) (lf 1548443) (lf 1548443)) (node (lf 15101272265) (lf 972868789379727398) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 7969732112650693017622) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095695) (lf 963880277192015939) (lf 12819095695) (lf 12819095695)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1130533262130511942) (lf 15101305041) (lf 15101305041)) (node (lf 3244303) (lf 11812519974) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 138550679355408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 698140414741495816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 7674674271766769500168) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81000833945388945089052676) (lf 123158389325840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424767508503) (lf 1008893184392364062) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443400389) (lf 1130522263658627092) (lf 16443400389) (lf 16443400389)) (node (lf 132507192074449) (lf 792723703900438542) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118208171532435) (lf 112161125400616) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548469) (lf 138551887462440) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 118759068229720) (lf 1827019) (lf 1827019)) (node (lf 16443449529) (lf 114359276273686) (lf 16443449529) (lf 16443449529))) (node (node (lf 88255274378863047984037892) (lf 1144026468625399884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 1135030263077404718) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 1071975468972752984) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 14496956504) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 6346391615862070296604) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966988999) (lf 1044920334828765192) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873069) (lf 114358336749576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25839664226315) (lf 878301993364799516) (lf 25839664226315) (lf 25839664226315)) (node (lf 135801968418967) (lf 7527082316872943042590) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1130512368188047382) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 8560117990604973473806) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155863) (lf 900827139535339566) (lf 5973155863) (lf 5973155863)) (node (lf 8523341855) (lf 8264925065921484406828) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 1130531062167699512) (lf 1810637) (lf 1810637)) (node (lf 1139548160517701820) (lf 891809494249029668) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88859811084653856798556166) (lf 1144046255204073539) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1135030263480057908) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 16846258284) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 7674737355146901635140) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 9371720694350722990108) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065127054) (lf 1130511268005314572) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8855504637150434525356) (lf 6051198665889813790732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9346855575561) (lf 86865915215902) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 1135019266887221278) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1130504672546062372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072821) (lf 90169885884436) (lf 2072821) (lf 2072821))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 1515697) (lf 9371864818334892130348) (lf 1515697) (lf 1515697)) (node (lf 1827031) (lf 1130531062973005892) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 8560181053094384680996) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 819741997224149008) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 9371954895824997842998) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 5534689829625983565832) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 114362497499206) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 130856380121176) (lf 1335431)) (node (lf 11068532865973856059428) (lf 963865983540641808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5167996939) (lf 1135030265761759318) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960349040712) (lf 792724803009429512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 80396297311661228071944203) (lf 10939072528) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716973625493) (lf 8855401011470265925660) (lf 101716973625493) (lf 101716973625493)) (node (lf 16175079633) (lf 698140415546802196) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 101164465455116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626117) (lf 138549068849182) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 138550545121320) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 1130533259983028262) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 90170020102166) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843357) (lf 138551888470088) (lf 1843357) (lf 1843357)) (node (lf 13758931077) (lf 9371765740242601426990) (lf 13758931077) (lf 13758931077)) (node (lf 876645) (lf 1130522267685158992) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 101166210285606) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 138551887462416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 101164197019656) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 16913031184) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564237461) (lf 1130534358286712852) (lf 14564237461) (lf 14564237461)) (node (lf 132507057856689) (lf 7969732108252646506510) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782210711) (lf 16912769064) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 138552155930664) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 138004548419692) (lf 2056403) (lf 2056403)) (node (lf 135256306548920) (lf 130851950936086) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 125905692565637) (lf 138552827101251) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1144052855495180334) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1130538760896692312) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 8707746009480191049784) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 9371657643955939688476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 1130534357481406472) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091621) (lf 9076770936559321677832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448974183116652550) (lf 918841536836894748) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010591510958326464662) (lf 7379517371482252951582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1130522263792844822) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 118756785979406) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155849) (lf 1008913530592428078) (lf 5973155849) (lf 5973155849)) (node (lf 2089151) (lf 1135006073687015468) (lf 2089151) (lf 2089151)) (node (lf 14832738461) (lf 1130537659237564472) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 7231952429390097743908) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875364007) (lf 139654889758846) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333810761) (lf 1144052855897833524) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241445) (lf 16846323828) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 8707800059272789360708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 7895990175650529263644) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 1130522263121756172) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 792723703766220812) (lf 1957999) (lf 1957999))) (node (node (lf 1224988445433233416) (lf 878297595452440606) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499755) (lf 9371909846634584522782) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1044925283906158628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 7674674278363839266836) (lf 2007221) (lf 2007221))) (node (node (lf 10478164998020038606868) (lf 1144013269854871604) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 1135030262943186988) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 1107993270875504708) (lf 1826975) (lf 1826975)) (node (lf 3482023) (lf 8560262117887677497380) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999369) (lf 1144001175226662928) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 1135019269705793608) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 81372987424776) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 127556637229126) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286727) (lf 3260743) (lf 9076770976141740277840) (lf 286727)) (node (lf 1400875) (lf 16911761424) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 9371954905720602493000) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 7674521149379438624776) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638464533) (lf 7379517370382741323804) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 16845471756) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 8560027917512914272268) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1204243) (lf 900806791725080606) (lf 1204243) (lf 1204243)) (node (lf 516123) (lf 1008900880973791272) (lf 516123) (lf 516123)) (node (lf 6510288969) (lf 96768164585510) (lf 6510288969) (lf 6510288969)) (node (lf 69826975031351) (lf 118757188632596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414155484147122316) (lf 1008906378532118582) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 16845930564) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 918833285130780688) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9372026976508780085344) (lf 1663115) (lf 1663115)) (node (lf 13282160193960214593576) (lf 828759097586679816) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 107214597963792) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1135039057962598428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761491) (lf 138000521658388) (lf 1761491) (lf 1761491)) (node (lf 62129722695761) (lf 9076770938758344933388) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 95668450738216) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 1080963973643681832) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 16845684774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896665) (lf 7674674279463350894614) (lf 16577896665) (lf 16577896665))) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 12027736550504451858498) (lf 8265060175009817395246) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 1130537660848177232) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 8707908129171172032550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 1144026463994478608) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722712141) (lf 7674737322161552801800) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 774704907278172292) (lf 878288799225069596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669491) (lf 1135001674700914718) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691524) (lf 747682760361295894) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8892402629997261095088) (lf 90169483231246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091037) (lf 1144037459110920232) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 2056368) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 7231871364596804927524) (lf 2072827) (lf 2072827))) (node (node (lf 1026919682161262724) (lf 138553498271811) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 7896107282434980642868) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1130537662458789992) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 9076770962947600744504) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 16174686383) (lf 1008892084880736284) (lf 16174686383) (lf 16174686383)) (node (lf 14966907023) (lf 16845438984) (lf 14966907023) (lf 14966907023)) (node (lf 132507057627309) (lf 130851011411976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480971) (lf 1080949679992627228) (lf 10671480971) (lf 10671480971)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1130537656955863062) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675403390463279156) (lf 7674521155976508391444) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1261056277933621256) (lf 1144009971319988270) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114325167) (lf 1135007173198659628) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 891820488761327684) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443547838) (lf 7305793448880598712356) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1035927981061849222) (lf 918820090991050768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 1135017069474545718) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 6789032397843495747592) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 118760409858116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 8781713142954398154832) (lf 1106053)) (node (lf 15772000427) (lf 918828887084204048) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 1135024767532449868) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 3473791) (lf 109960357789828) (lf 109960357789828)) (node (lf 93089501971846011145191444) (lf 9371765730346996776988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632368042000) (lf 1130511268139532302) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194287) (lf 90169349013516) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 963859941058854942) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 918829986595848232) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 1130511269750145062) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880247) (lf 6789140491931134230550) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399830) (lf 138551552819254) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 8855247898978539700270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321433) (lf 1130522267014070342) (lf 15101321433) (lf 15101321433)) (node (lf 3326221) (lf 828759099599945766) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 900819985864507408) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 11812274184) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143965709) (lf 117653516083216) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 819741997224230942) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 6789068429939049660430) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 109955994943523) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 963880277192015912) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 108863463579718) (lf 2056413) (lf 2056413)) (node (lf 16577667257) (lf 107762206408726) (lf 16577667257) (lf 16577667257))) (node (node (lf 29140078370853) (lf 138552155930691) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430052551) (lf 8855401021365870575662) (lf 14430052551) (lf 14430052551)) (node (lf 1876131) (lf 1044953871208480856) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 12349472824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221927) (lf 138554572144656) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415751) (lf 1130517864806744072) (lf 14027415751) (lf 14027415751)) (node (lf 110016382146554406048989228) (lf 7969930263337716285448) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980775231620) (lf 878300893853155356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 8264925058224903012382) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 828747553654112278) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1990771) (lf 972874286065451022) (lf 1990771) (lf 1990771))) (node (node (lf 5972877333) (lf 1144021519279570988) (lf 5972877333) (lf 5972877333)) (node (lf 8523341879) (lf 6641611587432091074604) (lf 8523341879) (lf 8523341879)) (node (lf 1843421) (lf 972878684984377400) (lf 1843421) (lf 1843421)) (node (lf 1139548161054703836) (lf 91270471270436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 25841275035655) (lf 1144037463741677664) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 129754720993336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 7527046286976412385308) (lf 3691421747) (lf 3691421747)) (node (lf 999913480043151502) (lf 96766419492876) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127393965) (lf 6051171644292049518604) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 1144000075715338268) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 9371846796239801221150) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662517) (lf 7231862348601457147924) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286299) (lf 918841538447507508) (lf 1286299) (lf 1286299)) (node (lf 12685090993) (lf 8265060173910305767468) (lf 12685090993) (lf 12685090993)) (node (lf 15101321431) (lf 972885282054144068) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 9076680879959936892964) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 1144000075715018768) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013063) (lf 8265105215404137693238) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944167) (lf 792711608869699592) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 7969930297422576746566) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 127557845188696) (lf 1597573)) (node (lf 1417261) (lf 810743593928343568) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1135039061183823948) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841))) (node (node (lf 13422895236) (lf 107212852920336) (lf 13422895236) (lf 13422895236)) (node (lf 134702591025331) (lf 8855355975473992138780) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 1130537656418992142) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452463) (lf 936845488912203788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 1080950779504255006) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 900818886352863272) (lf 2056381) (lf 2056381)) (node (lf 1843417) (lf 1130522264866586662) (lf 1843417) (lf 1843417)) (node (lf 16577781975) (lf 8560027923010472411158) (lf 16577781975) (lf 16577781975))) (node (node (lf 8191210140077751713934) (lf 1008916280780783688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369576645) (lf 7896026214343152943150) (lf 15369576645) (lf 15369576645)) (node (lf 15101272273) (lf 1130537660177088582) (lf 15101272273) (lf 15101272273)) (node (lf 3326223) (lf 7674674288259443916838) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 918844280247222288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 1130485978969063432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 7969822176946659196936) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 131954482479120) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 1080950779504033822) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161584277) (lf 1044920335634071572) (lf 14161584277) (lf 14161584277)) (node (lf 132507192074417) (lf 6789140487533087719438) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 117660831105064) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548461) (lf 1144024264971190312) (lf 1548461) (lf 1548461)) (node (lf 2056415) (lf 138003206242392) (lf 2056415) (lf 2056415)) (node (lf 15638143161) (lf 9076770944255903072278) (lf 15638143161) (lf 15638143161))) (node (node (lf 88255274414891845003001860) (lf 1008923970718318659) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430036103) (lf 9371954891426951331886) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 1130534362850115672) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 15570698344) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 6420178592157042720796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730823) (lf 1130531058946473992) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639757) (lf 8560262102494514708488) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 900805692213452828) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015642742935) (lf 7896017198347805163550) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 936833944711200790) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 101164599672846) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825377289) (lf 918841538044854318) (lf 3825377289) (lf 3825377289)) (node (lf 1564855) (lf 1135002775152082988) (lf 1564855) (lf 1564855)) (node (lf 2072797) (lf 1130533261190987832) (lf 2072797) (lf 2072797)) (node (lf 9335178535360133824700) (lf 972874287541846052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120682653817520134) (lf 1144046259834699888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 9371954894725486215220) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1130538762373087342) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 108864805060676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 6641611578635998052380) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 1130512367516958732) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368015970476) (lf 6051207673089068548108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361898509) (lf 107212987236382) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515703) (lf 9371864810638310735902) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571222) (lf 882795697320525860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 792724803814735892) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 138550546030644) (lf 1286173) (lf 1286173)) (node (lf 104466222612656) (lf 8265105209906579554348) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114587351) (lf 1130533261996294212) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 8781541981979301953572) (lf 3318163) (lf 3318163))) (node (node (lf 31338833158153) (lf 900806791724777488) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 1135039059707428918) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927751) (lf 792714907404632072) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 8560262136579375169606) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 8781713156148537688168) (lf 1597575)) (node (lf 11068532857727317475340) (lf 1008901980485435408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679563) (lf 1135039061854912598) (lf 1679563) (lf 1679563)) (node (lf 13282160193960349040680) (lf 6789149491433807593480) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9597722763) (lf 13086556176) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 1135024764311224348) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 738675560972320788) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 138551552622622) (lf 10537312389) (lf 10537312389)) (node (lf 2056383) (lf 1144013269854748712) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 1130534359494672422) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 91269531746326) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15033680028) (lf 1144024264971190339) (lf 15033680028) (lf 15033680028)) (node (lf 125907840311429) (lf 7527172397661583638574) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 1044949473161969744) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 8707800042780114944038) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1144024264971190288) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 138000521560072) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 139646432993296) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104703966975552176150) (lf 7379472335485979164702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449493) (lf 1130537656821645332) (lf 16443449493) (lf 16443449493)) (node (lf 132507057660081) (lf 8560027918612425900046) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145159) (lf 16913031208) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058205) (lf 1144026463994478632) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 138004682637422) (lf 1728667) (lf 1728667)) (node (lf 1108019664322756792) (lf 134150485868566) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 125906229436549) (lf 138552827994198) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 7527091336166825705524) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 14496784472) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 810733698323644444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 1130537656016338952) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823949) (lf 118756383326216) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879765196810) (lf 963856087936163868) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076653869361651925158) (lf 7527091324072197799966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1044920335768289302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 8707908115977032499214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261038683465875464) (lf 1080971124630487086) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12819292335) (lf 7379517379178834346028) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1130538758749208632) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544365527102) (lf 7305739405685070168100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875298439) (lf 85764591550480) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852041) (lf 7527172402059630149686) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443613413) (lf 16846340214) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 9076734940747651481668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 8264925057125391384604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 1130531059214909452) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574823) (lf 6789140486433576091660) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10035389073414974177288) (lf 810737553727979550) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 499739) (lf 1135030262003662878) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 1071946881670430756) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 101165002326036) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164998020038606860) (lf 900819991971561526) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 9371954890327439704108) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 1130538759554515012) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 8707836070477622345764) (lf 3514795) (lf 3514795))) (node (node (lf 10920724715757726105608) (lf 95660598951952) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455598217) (lf 9371864833728054919240) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 792716006916276232) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 129755660517446) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p28017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa8bac54f0b3145ce26b83aca08f069c16d904685970b2c82351718b8e43ba89dc5f3222144be308912e8c7718ec2a2506d86f200d483650878d36421a277c4ef227512ce259854488cf119c2a2516f870601e427883b8a2db1554265516b80a20e8c2618474a11b159484648558d6e18d229ac88310a911d620f854488e311c429a8474a2d3174437351678312050a3c8c8810f21217e43d885ea2cb1a1c3e787f110c5458e0c98142a2c3011c04747e991121fa4186444d8aaa11328afc5710b3145762cd83aaa2b7035c85e5159856244928abc1a7208d4556021808e89a31c6c17144cd899a14ac268514f8136453a8a9c0430119453e8a7911ea2a30eac8a7c0dd229b1e54402514b8a7614d427947f78fee220c899c06722654526020808ca28f010404751458562075a221c381009a110a8a1c23f0d0d450620f8472a19f068c867513f8c6e193a89ec24d2105445e88b88088887110c1d1513b89d6151289cc5750a8944de1bc8390a26b17dc1d548418306012406446d780b6447a16cc6d706590b4e16982d906591ff644188410b49079e0d381e689db13b43fe51339006432a898c1a300b2433e2fe90cea25f0b340f3512d89a60abc0a3512b86f200d41c8512984260cb2893c03509f544960d185ff03ad448e3039084a243202488b81d4a23f0dec2fd84d5075944761279082a2371b443845119a092200a884c8832211445e41787cca1c343843fa51158b8a188a889d10f0c4544461d5910fa166212a27dc3790ba20e421d4c37b075113e627c853309f5443625384f6a2171b4c2f285c0a2131fdc1c850fb856e43ea26dc5fb09b60eb23c2c82f0f090b96307806f07710b8e171831905c942ae0d090aaa1f7068c87d5107808a44160378092a207068c15981f303ae430431251018f961e5643d8794a1ff004c0078140a1fb003c0a150fb8bea018c0eb50f9881a0252156c7130e2a0512155c2ad06220aaa87bc16b0e8a15941aa875d2062063a87ac575075e13ca823c07b208d41461b39050829301040468019019505160a4801b0289130638a84c0a1e7069402581c0a1e3107c237467b8216049233bc67b0b5219da3ebc86b0fad43be2f98622a1db082412350eb8bd2072225bc4b70a893a8e0588ea2a1d30d7c16e50e78216050a872c5a70b521a72447c2470e8a223a871c0b11529438644088010755437e09082a8a1bb027c07950db813e032a0f4c61103d1426e1ac909aa1b30af444687e790fe1f9a86bc09f0191435625486dea1a7200c438c88310e143460d4820d005542f602d90bca19f0acc0eb50cd803a1702865c5ff07570dec1d550c986f6019c1d647c38f8621d64308874a18f09d419650c5834e18342e050c3907e1e0a860c83f109542fe8598816a17b0dec1d5808b100222043c150bb87c20f1c62550b98416095a65fcd5d050e32fa85bc69b01e611ba85ac5c10e961b642a2438f86f20e3a1d3c37b074d42ce4408800a16314c42a1844696430acc59041b5834206d2857c06b011d42b61bc85c907a60e3a855c2870b9600ec0db50a98b920f5c31140a38416028c07950a78e021d4a068c57f06d21da2066c0cd00220342852c5550726111a851c16b069a04ac0c750a186ba1d243858766a13f1bfc378c6f10b811d563a4835d0ae61d9c304833b0aa61d5431c908ea13b15cc84b509b8416098c12e50998e8e155c37a8756a12f1d241ae8768a12b137c849c77b0f6942462ad8754a11f1d1c3a987550da6177c2e04097834a01142f3829f038d025604b800f01291dce257845909e91dc600687730ee142362c4875f211740bc418508982ce20d43d1c87f0f45421e1b3876aa10b069c16581e6a0e30e0c83844c186c61d9211dc639047512d625a84c10a89420e0d3860703c941be19c819e80130024000906ea10309f4196507f8dfa1cfa83ec27505bd41ee440884aa0f3042c0a3476b8e921daa43bc4a70a89216e2aa85448eef220442d44ed8eee21da22ac44f08aa13b42a250778f7e213283ac5e900a60e8a839c1930282008407947bf91061efa838c4e707de0ee2052c175014941be2e4862320db221c1c850698aa2107c24a8446a0b7116483447b1a0b61ec2835c67d04b91e063d8878110621622834c45704b9419e3a481e90c1a18443b550658c22079a829c69b20a5418e0d381e8a0c3043c0a0505f82160502829c41f20a54176078825ca0b722244185059823e0464015505781e2082c12e50558aaa1322829c49308e541463a4857b0d361da2827c1a70c2607a23c6c87b0f19215e43d8856a09b4134612866716f94136331866f16f5412e3a38754a093220c3fb50478c26079a40dc8891035208e3cf88328fab22143ea481f9076208a3bdc77b103d1f163fe882f0f89411619b903e8ecb1d243b250438c46221e3fb88831099219643286a890d3082c12c4865910e2224432477d8efa21a2820c1a903560cb281fc20b047140f63c087e505791e9e3be879d02011e7e44287a68eff1dfc3cf47e1910a1f8281dc385070e151281cc7bd107f22043e3476f8ede20fc2d2488f8ebe223c3eec86b0fb91f6e44487daa06f042c0155035894e132a819c8890f6140c644887b990761ee2817c889110d40b63bf87aca05705a4056817f205304042c6c7a7110a1e6a2c5c58d0a3a162a813c42508d9) (q (ReplayFast.packedGroup 6 0x410e0a78e749e8f0e448ef400d9e8e017c0d1809507da01bc1dd8f7b208644248a48e872312003478b51898072459e1bc80f70136459a884c1f31ec9410e7b581f31eb93d1e04a83ed00de0fdc1dd8f7b22923d1c7be8f6920863a127a3c06f2292017c0d18f472312442478b8e87001b026c01c842f001a454c779400d86f2042400691e2a21301bc2fa90a922122134824911b22a639d28c4d15323a63c427a3c06f2292017c0d18f4706f2462474380f7013600e48b3c42f22ce478e3fa838ca2cf1e4400680db020e459a8c4c5f50b9242a488481d7109a0abc824907923bd3d1e037914923123d1c0a151e182aa3c5a8efd11b1ce947760ad8eaca3b7100c7b3510f87561a9488751d9a166432a889c5f30756172488951d7807a44da7bcc05f22fe1f3440490cb1ef1466e214842d019608bc7bf4e7b9d0639ec74090cb0b9242cc42590eea08717d48214f47828e06241578f46a30b17240eb4f479ed63d1c740805f0bea45fc07b809b23093bc606e919b07193bb67788eed029e3d828eacf131e2239dc030809b085e45768ae80dca3a73bbc0a78f68a1c33d8c73f90e11eb945662e38622a23700e48ac4ec58e5a3b1415b911a95d74744575812b17c14746097812d15b9214e443838a8f2f1e5c42951cf8afa0d840cb4ef1829a055477851cd808e472e2ed83a2a3931a3c23841d383a603828e3c5f50bfe3dd28e2c275054d470e0aa8f72a20b011c88251c1807a13ea839c06d01213d468398f50a37f107c22350e1807245642f990e0a37b01b4833462790321fe2312c3a30bca132a2cdc6270b3618928ddce7709ae3a128dcc84b0c3946de0378882a36b15fc0cb51ad884602928d5c061235a46ac832860703ca08fc07087930f2a412440283ab0b3617ec7b78e8d085e0e3a8d5c0611cf63d1c8d5809b01b645763c98795209220148ae838ea3671cc426751b181ee39f28d7c481166546b603090cb100a1e5406d809b1cf946ae73d842f1e8d46a64439170a3473d742178e7ea30b1f2c3ca80daa2e31724310516b8c160ee288bd0cb222e44920e9d10103a5456621790ac8da71d0c3698740a28b00dc217838ca13b427486551218bc20e8a885c15b1de5440e299853b08dd429e8328ec4a08710bc01c85c9208642b284ec80b0f9e0752839cf5903e63d0a833c24f205718340f248818a522202444c85f0d0d221630983b8910718141dc48818a5a11ba43fc38122d521f62fa910290f70ccc815486b80924512430c5f5230921562fb9120909301c48394847834e419a422c3812345210e034808c90770f2c8b848398c022152417c3812215136e1bd84da8fe7019c8ac47558e8e429a0dbc755213905f60b4817c831705ac0c5419182d606420d0c1a1036d05fe0b4817e830305a40c0417982d205e20bdc16902f50e2e1bc838a871b0de41c6418f82d6063a0c6c16b031907660d181d883a7068c0e943ad86f60eb20eac1a303a91d863a287608ebb1d143ae475b8e8a1d6a3afc7450ebd0e461eb83908f771fcc3dd47af8fe61eba3d0c7f30f411fc641d88388ef31fc43bc47978fe21e5a3c7c7f10f1d1e1e3f887868eeb20bc3ba4809905e202204ec86b0139204e4358812901f21ac40747d190d61f423cec86b0f39203643f880c8fc721fc3f147eb910a1faa3b6c8850ed9204644288108fdb22243f647e591121f92416c86110f9206643d88188f17220c3c5400d910200322d2c8490b4920ae42385a4905321142d2482790861692293c82d0a4d1fbe41585268fdb209c29347eb9052149a186c7ef06191e263f6830c8edb1fac186409d8f120272006c76d00191dd63ba800c8ef31de4006513580c244d28d3c06b2291449603391248daf0f3436b50eb834a43aa86ac74b21a9432e03390caa1231d1c84850ab83f242aa838c07920e104460b981108dbf1d2c36f4215835208523b1c7490ec51d9e3a487668ed31d243b441e5834e07920f1c1a703c5061e0b78186839306940e441c7834a071a0e1c1a5038507160d281c483c3069c0f046438e9a190a3a9c7470ea51d463a387508e9f1d1c3a743b987060ee213fc1ab04fd07060d281c0832f05c40cb47578e8e1d5a1d1c3810745419603b9064a10f15ec843516f8c1e45ba891c077224544f6039913c81a31d24068504f80f6413a83ac38120e9469603080671d65468e22083a2a3430c8418d82dea33f00ac2da81e4a33b129c279519b8f221fd2884c3d7221143062ce868683af17d40d190c103ad08f603681a7049a079211bc237062608f28ccc52d08e5465e350861ca32b026c06e4391807a0e428a2c183024a008406342e587ee0e0c27282e4a0f701b404647c78be61f1c83d90ee8887178422147ad8f5a0c3441d87eea25b01b489747cf8fe21f3a400c1f322891f1e0d1837b0f8e20040eb912d0759464e2698146a3230b0c196518f883e11228c6c639204d462e0a39189802602328c3c6090c721702884c03d221242a28c2c1f3219e43068608622a0cb069c16d9064a21f443c31051838afa45ce20f846ca25f069c897439186f217241c844c386f645ca25bc4c3096d46060d1824103a9442642683790b9244228bfc1a303ad45160d185f5228944860d19135048244828bec0f5011507a603b81a705b607a28bdc5f3075545e60c181248597069c165517781d2) (ReplayFast.packedGroup 6 0x1e4c030800501b6000c742809b085e00e48ae400380da181c0f2823f2292036c03080e1237639dc1d48803100a41243ca80dd000613ec74581550e6639fa070c061013600e406e91d50f2a135c40283a881b701842ce80e1229a0ea2002c79300c23dec006803700da452430381e5047e0254202840d0776448c8328791223a00147428f83013617ec8a8400580c21fe406d90e7031200148d587950072201488f8e8c81b7036c73f815b1ce9036e03080da8ff30184740914f1edd1e4e0068037012a0fe40368471223a3d523c8c095006e0fe4238459d9ed2135c78844d986ae0dda248c5870fd620ca06dc09b007210bc77840379eb600dc1d2800d00da419c23840b584ea0a9201bc095016a0fdc27f8eb3006e00341dd8f7b1eaa01b483391491eee3a0c35280f701b502d605a8f5a81c33c44740805d2329037e10985c0800b038400280de816b0dd405a43ed822200aa05ac00d00da3dec05a80f707da452474243ed9ef602d407b83ed001a3dec07b806d229239dc0aa8e7e87db00340369153012a0eec7bd91a714923a0c7438e750bde1a9426c83910b9220b2169c84d0c3902d600682d3016a01741f68e8f1ee50fb605a805d000a0034036915320ce02541dd8f7b0f263c5c7898f1b0922136205ac00d012a3dec05a80371d6639ec7b940b59d8a0fb4006806d20ce11c4006806d20ce02541dd8f7b09b2452483d80431e8e1fd43fc87910f1a206405a8e89092317bc2e486a50c3a213482483911de90b4e006806d20ce02541dd8f7b1f0a0b4c002805d0f2611c478b8f1b0c26136435281e5047e1674248842f229239da3c9c00d00da02547bd91a723c6004c0238043028e050c20781890c26079411f80df0f26412476142d39d8a0034036906708e20b4c1f6d1e11ec50b4e006907b008601b48a4861303ca455c04a83ed20ce0eec7bd85f109b20b4c2e487f50ff241243c8878d1032213405a861d0d4a3a22762c00d00da02547bd91e3008e103c30981e51d8a00dc73d8eb29d8b01b48f180130286062411f80e10f2641240a38043008e469c761c2d322163d8a169cf4705a533e629c854308dd33de2d88670949301b483391491d111366006806d0c2602541f68f7b1ea6455c0f282d301ee452474042d380da419c7b686a5049633dc67c8ec309b20dcc16948178afa065a2cec5ef102e20643bb884f0b3913667888f6f09b2099c5244ec39eba478c021815b1ddd1676343859d0c393ace7598f75081a3dca759c3f707f23df273dc06d07760fdc7ab906722923e0473d8e849d1f3e0c8238f149cf71a9406dd11b085e036a416c8870c39201e37e84c6801b00347ad478b80de0232313c42d2159036e3138490806f00dc1fb91da806f3dcc1f68f68801b02541dd8f7b001a10341fc8405006e3acc75e8ebb1d7246942ff80db1d62135c1d68807105a055475b8ec50e663b0a06dd1a723c639bc016842f0fee0e3201bcf4f012a003420683bb1ef6017c01b90cb10062014824878b0f2a206473d80db016a3a140209149234e006478a919b1dda060c063822f0716173c7bf40b581ee02d206dcf7b012a0eec73d90cb100a20643ca88030f16412402f84051de63c6407b8ec70086023400c80db1d1d3b1e7bd805f012a0eec865880320921e2c4028795103239ec2028ef31e3203dc7638ee1029e3bd278ccf7b012a0eec05a8f190086023400c8f67030603240638429045e0e2c2e78f8c9ecf39dc0aa8f4986ea39fa78cc095081a0eec7bd8ec71dc23bb61ba8eec9dc33b8401e838d085210b40a4822f1e313b1e8218ec69de7201440c879510061e2c824805f234e478c016804309f63bcc07b8e751d160e340ad873323453bce05a8e8e9d8f39dc8a28ee09cf702542028f708ef308bc0a44109847e09aa01bc095001a0fe42068037234e3c4c8e1918881b7060c06380c9045e03662aa80d5883e111201bc095001a0fe42028f67081a3dcc1dd8f7b1d0600dc1ba8f1302aa3d7a01bc03900be068c0359166801b3b1c7bc800d012a0eec7bd80d9081e3d241bd80611e9e068c8e390cb006e200c40580f720921f3c06d8f6b1d0e01048d391491e2e00643bc8f87045e0524063842903063bcc01e8109071e1dc42e880d51f12076415887351ec51de621685cf0715036e7a790cb10161f3c8e380db234e1de206dcf4f219642cc4258803209203dc8e38e810b921874242838a806f00dc7c540b5813600e421780db016a123c0c48177100316040cf403787763d2401b90cb10161f3c8e3877990020dd47b24037a196202c3e788050f2a200c8e381a300c20dec03591a70ef200dc06d809b1d0239ec1ba90e09e930eec7ba8f491ece17d473d918986ea3d7a06cc4031f0900de824805f034606240a1814521ce041c15781d901b21dc401b8e81007a39d201bd11b006e3bba400c05f1cf620047884e7b8b9207cc311884d109641248c4911b00d6452473d4f799d8e3de47a751e380d602327bcc3751ef11de603591491d0e026c06d81890286439c0838ef3006e1de28efc5e10ce13de6006809509fe103c0238f791ec6023403591e09ef3025400684ff081e011c046806b1ef23d928e9c5c50d4e18727bcd1c7077607cc78e82b11ef1462602f883f216620048658f12801b3d3c0068ec6858b0b140a3510980c62002006c3750019))) (q (q (ReplayFast.packedGroup 6 0x331a912c0411a8a1af402385430a62483420684472449327e919924f008a327c65bccb71aa633f40f58d18996f32dc0fc81f319dd32de67981ef1a15327e6a291bd196e327c6678ca9029e48dc6a74c9f9a8a46f402281f9193e48dc0ad8cfa996f337c65b814d1aa548de9069236a49f48cc69cd24f1aa634e49258cfd03d641ec68c524f9a8a48cc925924f03f207bc83d8d0aa49f33cc0f9907b19dd493629c853f012a0fcc20484f2a49701148a752498d7a175c33a523386ea351290ac0692465453e116914e9a2b485468a520780e6093490344e38bce138a923c737055149168338472a487034c2375239849a01cc8339238a48307b4045523f89c6071c14e84caa47b15b40c8523b8b8a07d431052398a8614e4745846ca46f150c29c8095246b0fdc2364e8b80f63a2a919c06f08dd48c617c83769d630f247584c45988a3152917c16f02e2067a913c6390c1a0c7419185d7244e431438782e0972f175c31a4acd959a04ac5cb5215829e328a694cd0719960c7419181711a520b741588ae101ae2e5a2f0c5e1008e0ffc90a522d84b203ca915d12319c9489e0d39226a45305746ac4f738ada3dca913c5d7064614fc31c85c10e661cb436f52258bae0c5429886350b621cc43a98670a427013c2674d6b85ea0aa26b3c3150a62484a624c457188a0f6c1e78d66988b31241e08c44989b31341ed83e11ad5313662683d31889488e08a8b889acf115c6b3522180a219ea1d6c05b0759487e31c90c4a43b0e041c18414a437178490a52198be2188a90bc5e107f6485621f83a2a4271cc43a952118dea1d4a907c6a10c3d48360b781710b2e067a905c5310a7e13228e3c567238d45968b281d4a4130e0c23b520782ea05c40795205825a0632901c55724030d043aa51ff816605fa8fec6530cbe17028fdc5e10bbe131a8fcc5790e3604f427b51c989360ebc07891c88c7f1d3431f8544a3ef152c7b8412382461bf426651f5826a04ec01551f38aca1d140b4854b0fd547c6253850b099147be1c08385088947b60418104a3d7198c22551e98a9646aa8f3c54b2356208c2c351e58a9646ac8f0c8230b1147763d8858a907b162c08087a18f4220f28edc62b0766103a8eac0c1030d471e0c882238f62161a10fc22305fa087a8e1d02f20660d548ae81910cfa46ee0698476a36f129c2ba83af0a1643d427a91b18e06049c87b5141892e45028d5c333015a05fa7edcfdb1ca20f0c7f851a98ab21bd4870c3470ea53d362af90e09c3338647c381f51e9915de2ba83b708ed097e38985770ecd096e12f831b04b546963318444a347154c825519b8c22078a8c4c33b209545fe03981e0a2fb45bc44282dea2cf1a048aec3550ada1d7a8a8c4270149453e2f181c4a0d7034c83547df8fbe091a8a6c57b212d45162f181c2a2731c543b3510f8e8a30323efc7b90fbd442e21c85230b0506063ec902d030143a61048220a1c30d1c82550c38faa1f84110830b052143060ed90e8a17b1dd441546618cc219542e0481f903e137a7bac3451ee9429e340875ea10b09d415450478e06049c1715043868a154c3a950378fce1ed27bac5531ee940ae30681e29f1340bc3af4f8383da3e4a7c0c2330bc6071a7bfc4a709e93df61da85c09ef3073415d4f778d0221927bac66520952196432875e9ee70d543ae903103213dc608a817c9edf129c2634f6d863608d27b5c7070eb93da613787e89ecf3b0c21a481f903e22427aec5e703853d5e40984389eab013c0e04f53824e1c0c1704f478bba070a78dc1c30382169c00781e49e331e743db4f1787f246da78ac071206d3c4e2ff81d4821b043413f438d80e60e32788c6b50c693bd62f483fb1089038603980e09de7012c0e24ec1809e3b02778c5d509653bbe03b90849ddb013c2f382a3038d16a62d482150659015e017805722f9138e14f81c689c3138c2708544875309041d44ee187ce2112763c5ef221d3b162ed83fd108b01344224ec390261fba233c46308cd3b062ee8ebf853a071a75dc2891d753af62ea838e9d77174c0d04eb987860eaa758c5f71d613ace36083fd0c693ac601780fb2179108621086429d1f09d41704783a3b21e0a746c5f900b203e4120808b2186075206ec09b04820372745c61303c93a261c788870c413a1e03182b122fd3a161e0806522253a0e2f381c69d0300fc1e081a120ee43ba73dc27506be0b8273bc5dd038939d62539138949315548c747c58baa06d43e2913690bf17a40e3481988120252402c6c10c691fe62f481c48f2708ac0e24791808a07022cec5752281130e2ba84f28973011404644b3807e44da1d4c5f503ea07521d3d1bf083e14a4236438d84a6183483140e184a640aa01bd1a9223500361b082e0800b12e42594003812a003400180371d7601b40028eb107ee3af40468043029e3ab2002c3f705963adc03680051d7900de001800d00da02541dd8f7b011a00b402380411d7239bc2178eb520ce3b042fb80e11d7e103475e838d0fea42cc1d3803709aa429c75840e18bee1a9406dc5c9105a446a01bc065098500168a991dc80070034036809507763dec01b83f90c0e10140f2823f2292000c07b91b1011a3a0c7408a49005a17dc89a8803100a412442f838d226e12148604003801a00dc03691490c0e079411f8095080a0fe420683bb1ef6) (ReplayFast.packedGroup 6 0x3c86d40e781ce0852276c6d109d94a362ac903aa51701dc0f24117822e047401552898aaa498286fc33f21bd4a1e073802a908f07a4423807306054236289908c871b0e344238077032d4a16103832ca50715ec3b340e581ca00aa904c38524112fbe5f7812d15c54a0613c86de89db13b48e0527f854e0aa402781c4a4fb0d9c92f820b01e2482c83282608c871094321527b84ee00aa93cc6fb0e7549de2ae81868e3f1e8c0b2471d8e3e1c7293ac555088949ce12c926f04b9037e82080df065949c60258e76a4df01cc0f3526d830608da935c0d7032149a642590b32269499e36c85c0a4cb01a4181526380da0782930c39308890a5614a832ca4bf15fc1b4876aa4bb04840c3471d8e3a170292dc4931f8910861078420a4b315ac0c852578f3e1fba92ac4932149494e1a180c5047129260628a489d8f035c763479380961e4a928c1310ad6063a927c33d024203140c3524d8a32048492642bb83fe06b415582a7022609b40b382bb09fe1c0c39f4395872a17aa926c3930999492e28c8742a40f0cfc90352458b821c3c0ee82de8e1f1c3c38c85c0a4771a2434585c0801b09d400652398aea11ca915c0b123d942361d784f89eef0d4c7bb41d380be074a740c74521190b061e082c09a170f1c6854c4d8bea48ea624cc49189917562ea8e80806f0f4c01b4d2987ae34a2889c3c12225481e37e922aa14f0d4c85352058ab2481a69cc5ef1a7134562e392188ba7174c68a4eb980b63ae28f5c56b2409458e2ad91ea9ee30cc47b84eb38bb63aca3e2c07122c50ea602c83a8858b00fc3e2416d821e0b1204ec16d013948de19991fea45315b49144f6b869e3daa90dc571243546d62b891b4a19b0d0486647638af61d8a84ec55121393af601f8ebc9e27019c78944db87b2449a032c06509b5482e2be920a8ff3014c3fc51a38676468a870c55f21c1221603d8884a1d7014c875518786ba425c8c38766a46715242408588a3ff15348ff522d823e061a915c275024235aa914c3550eb93dae2b48f6aa44f1c3c38c91fca44b15cc1b18766a437107c24a8472856b15b4819902f031e0ad43ae47ef8a9a1fba905c36501e2065a903c1210dfa132a8e7c5630a96161a63dcc7d18f615128e6c13d239d46d62a884950b31425684a818ea32f064478c8102a31f15ac096818ea30b140c2c551698ace1d142c4908d106219f4819909b01a6064288ec58721f3422c3ae50f18afe0da43b350cd8dee1d42858c68d01a11d8e34a87110ec5427620f849508913bc624281009d8f04ac0c54db5893a16626d7c5170b31364633790909ae71a442e04d53892e463a3f7c0af02fd0c0e1b491b48583172483690ee857f0b0418182be8d0b18dc34242ff86020bfc3f74d4fa0923bc269cc5c5232d34d678b857507f2473423ac555094e11d2697c555083e39d2694c1f32309349603590789a333ad476481ed1bdd345614681a09a17019c7634d07892643c2681c43f0ce133ee034846e9253019c67d485580ce21520dac03f0baa06d2493c17302ea249c494802a99ff199c0644cfd803e433267dc5ff2139332e08a8178996f117c9164c8b8b920e3a618c3e7243520e61f38807887e41d2287c50f1a8908c602582308a1f374c41c850f100e32dc40385d7229e08b402781c319160be46184c8b8bae08b40e186bd191616c437b86729917175c11681c3229e310402586bd172e1bdc33b84932161201e4038cfb191636d42878ccb19fe07dc0a9922b1ab133ee3039067049e007c03b922703c5332e2eb8607229e08b400781c3223a079c17a92291b69201e29c867d100e481c2a18ccb19e70fc42394ccba40e150c29c867d08ed143e2878c6498ab013c8a74c518e66132a620c053229d30c62878315064630e4154822d1e8d20e641c8dd2946321d4373483986ea143c6188a311072332a518cc4114623152618c50f1916453c0278cf3188230c40ad8c5099e733cc6d7815d1aa533ce0fe8ca902b2353a645c50f062a0c8c906837519e6178c8a7822d009e070c1548731187648e467d4c3b9916315461d81f3188133ee2a1920d19e6453c0078539248933ce1ba920d0a1e150c29c8c39247233ec6208a3119e6315267dd20d0a1e0dd461c92390a8614e467d8cf3199533ee906850f06ea30e491c85430a7220e4679c80707ea11ba61cccf3187230ec0f58c40996f340c0f68d2489db13b48b44c8b991632da679ccf303ee07c46774cf39a1607b46794ccb9aa607ec679483983fa20e265bcd5303ea342a64fcd91078635ca645c1fd03e23462518c1f903fa30e241ccc5503ee33f2403c6bd0c0e2e5a118c5e304620712287ca31100e01ac919817302de14e429881711a8a050c9258095033e143c2cc924d20ca32da403d2331072010c69c883921f202540b7817300860494298853f080a201a518c16f0a7214c40b88095033e102c20685989073327c87c8839080a482a41cd23319f648dc2eb85430a7241cc048806900de28c441c8d069463332c29c853f09ea48cc191831d05ba0c9c1588d1504ae34d46978c8b09ae34a45184d158bae150c29c8839907211da665ccc703d6332c9258cc499f748cc9128d1519f648de6678ca9029e353a68ad2251a8a1af42eb816f0a7214c40b886070c6a102c2cc819e99f7011468a8cfb02aa331268ac1eb1a2a)) (q (ReplayFast.packedGroup 6 0x3ef409582ef0e861ed427f871e9d330a9c2f1927e9be7080c0cc8df315fd2b8e74c8ae29be72ed406b8203067e066498e824904121bf426092b31be61edc3ce87dd048e19f495c8275054e49fc2ee86c308f2040408180b125794ae610492b49be7035c935818b1d8e2d1c093827501064bfc97482e10c2207940368df2a5672ed406b8203067e066498e824904121bf4260831906ae0a9c93f8ec70bba1edc3ee82470cfa0db43624fbda57e2e6413a90de9e331ed43d1815e84934c6c26082030dfa2d5419f819915860d4406b8b7f25661edc3da87dd0fce09241a88b0725722d9413a8357054e0aa462a83768493080c0cc86fd09822d54561835116fe4acc3dc88910f6a1f9c3db87dd0ada035c101833f1e322c1c05380832572465c5b2847904ea0a9c93f87f90b86177422686c316de19f4218842f08fe09243b08fbd1fd2073c43052c581062d1295ec083257a127c59c4ec7a4d63b1c5fa52b98256073417792b8a56b2bfc95a92a325893c6698e8ac316fe2c1c06b92b301063c6407e528586ee0d6c0cf4521a50a148299bc8910f72463a99ac7471a5d080e9018202a667072c16f420384062a8a998c0710281148619982a7055206b40898520a65f43740bc532d815a4abe104821aa06b09ac1bb42bb8a1a40d2101cbb5066a1bf41018275054e0aa40d6811305760ccc05682090a434c840bc42bb89822df2101c335176a1bf42608b7d1c424a8c5f98b45066608241a58083040646ac0bc852102264aba101c2ef06961e943d587a90fca1f443d1820305753a6617781cd1d314cae0418b10a653122c08253278afa4502733c35120661f6c0c882470ac2399a992d02d1121466e614919b15fd2dee5bf8ac325ba2dea991c35d06ed4c8686e821aa63f07e47c952e984ea4bfc97482e0a63b0d441a98b00a6370d749484e2196fa02b45514e1f954a02b45bf4e0f9c3e383c0fc8e20a63314f429784c8a62f432c7e0530f8afe40ea84ac8110f3a10e4080841b23753e0e2b590949eb3455c23b4f439e863d647c18e2c9e874c3c0fa81fb1e85213e42b884e80d301a40368256a62b15f481d46978e8e43c4068857f0c121a5a989c6651edb3db41bb52c3a3c64b0c04653119c5e3e540f68f5aa61f38440f78e1c8983480c26047698c1a1a7238ec57b0ed21d9c348871ca61b02bc0bd4cf399e611da985c667092e1b22940c4ad0e1a1bbc94053098cc2190c2e05307a3c6319a94fc3550ada4a7c8ae53058d36421c3089272a607020c1778e34a6030f04723503186aa40c297fc27505b949960359264a5fb073470e52fb829e37f2958d2b11c5d33fe67f82329d9b4a1c40b4e719bde39c407d8ecca5f314a42968476a5ef30fc69581fd1a7537966f78de501ee38a297ac6fd054d4bce20f8476a5e3150423b4ec99c3a3b2407a8e90a5df0ebc976c57508d94aee95d8e24a5d7358c6e681fd18cd4ba6308807303c94b9e33e8470a5cb3b5c971ce3d25c301a4046801101e54536177812b1e564b2471e4d738cfa45323b1c57b0ec635cc3b452df8ad60d547b58131253d4b761a892d0a5b70a6419652d99f3a38940fb8f4ea5af07341778e1ea5573f2479c81511cbd399e33e87688c8301ac0a3436786ce3bbc937830289830be419e864106ae0ddc320835704ea399c57f826304d22ed4612835125a230a438a84c105c20b7c8bfc07720cd19067338aff0c8245fc1ac92d6a063082c12b886901a619f4818923ca2ff2ed495180d722fd466e9688c24a2ff3e548bf8ed08c83399c1318aff176a035c9518bf3168a0bbc3204765a056466c3b2518b80d6462a949c06d03cd399e1ad8171168a27244e2833d06ee098c1348bb5184a020c767827525364b3c614868125321c3c17082df027204cc8338e671bb2454c9494ecf968a4a8c5f982ef1d334aac71e4e2b9d3238ac07a8ecea5af0cf41bb52d581e2426a969c6fd0e854b46340926b206340c48ae52cf8e2a43c2966c083039a498e71792631f294b2e0418e2ea49f157492752c9a1fe478a963c265041641761b2905ca58b1edc06b87dd048549762ac925ca58701a440b476b8aea0d8c390876aa58314340f052bf8ada428a8dcc76f2371481628684a724090aee0e682ba83c3466c82781e100ee13e295ec083010a2cc295dce1b03de398a95cc24306160ae295bcbf302562bfa1c6c57f06d20e3295acbb515fe3b1c5f952a3a5462fca3b5c68d0ed51f7e34087dea5672b0c9358b54a0bb1a3c82e52b19d3603d476852af815a4abc10d81ad0dfa0aaa957c1690fa61fa413686fd05514ab63048722a557498c7ce52a9814e02c40c3855d18254a9e3338236908f084c32146419dae45fc7ce40e7865a0c0c32080e68d2f40ec847436786ce1a5c12c861124bd0e36423838d24bd4a463469290a54b198c84852a3968a07345da42038c2e080a950c3af08e14a7e818818e9ea748a47a9818ea53b15f434780f1228149ee0d5927aa0d74574835923ca4fb1a6c93e529b8e9a083c1965299867a06ec37d82a6a52f15d48a0526b8ada49aa94ac06901214a0e38a9282a4ef031493b5293867a0cb415281b921a14a462bd87688f4f1e9c3db477f8efe1f62943c0ed250d4a3e13687e8a2ef0d440c840eb81de45da072c0eb01c9475608e91d4a4b3035c1a89258a1bb1f5c3d54215a1ba) (ReplayFast.packedGroup 6 0x38bc00d8efa96ef4f0c19c938716ed3c661788f6496ef4f1c19c8f19234e2d9413782eb229a4af49c78b770ab206649b58ac3014e4d5c9e0536ba57a05bc1ba8d471d3638bc6978148a29b2d940cc8ac3257a45328d3c0f7035e469c96280a70162304c19c855d030e0dd47aa8f5aa58b0dd496251a7835e0ce407b936325513c669e3833902de0bdc0cc936b257a2b0c17883550ada38f48d380a70ab2061c089811f1e3241ec8f1812d09a22dda8d3cd631d3a05248d38d2f1e5604b45bb536b85ee4f1c19c80f7035e0bc4954d36b1eca3d5495453cb892602529e4cfcf228a3d929e3c339270e2d129e1d38927854f167ae91450ea14f0e9c58ccb05ee38829e0c34f0ada04ac78ccf19031d4efe38d8142a6db43cc0e080451bcd38869c58aa316fa38845f981af04de0bac198936ca77b0cec9ddc35727254ee61208f94a7070d949c1413d827a482a03ec13b076e01f27decfbd17694ede38684ad09e54ed638687170cc14ece2ac8e74a16b183c85a53b188fe04129d7c34d06aa2fd23b6c209065e1db2929c66724a54eb60898290a6bb15d49ae9238a7570bb414847df84121f7a9d4c71b274f143439e53338f661edc3b687dd04da4ccc1214d91868a3642375c3450dd61d4a9d2c34506594e8e2f18670a743008c00e80f28d2f155c34b42bd85da0af234bc33706ba1d240b890412312196434b4f6986963da28c3c57f21e21b6c8c3536784de1eb236ec331022a4d9c7b844af8dba12bc13f50e3a726438a9cfd0ff0cf54666294919887e70fcc047539d8a32023a9cdc5bd005209fa010c02100260322835d033205e41aa84cc3370cca42629ccc2ed051d0a4e37082928ec315a43b053978d9a117c362484f909e193a9cac45f102d4e4e17b8376a7230cdc9c3538f825e43628b1c381070a48f48b1474f8ab61d3a848c64523111d3e33486f30e9d1bc62ad90910ea6195c33486f08fbf0d443ef51ff8c0a170286ed0e921ba47fa3c4c7e30f114e363d68178a7172d149c4c33b270f1bd42ab8752a70b155c8c4528386c64a0a0b1c1630f514e0e3f287e9040e482c078812704ae072c15c50d9869e1c1c86c8f6aa0bb081c82e538199962d129bfc2d104ad4df611a937b80964de62ee81c6a3431bb486a424b84964682962ce9b21e63d6a767d033205e3d4c190906a99973b3c1ab819f154603dc5ea811505e24b1471e8eff00864b0a3eccef90fb240b466553658e061d02996d0550a76429277cc1af26593b3e9b28a671d9e0cdc1b98b07015a2c9407b8b1b05da045474a886b1df14dde00d8ef8a6eb1be43a153659d9e0dcc9b28faea60b0d64982506b86aa41aa9b9c04302494c161059304a4a30d349285305a60a1a6c4344ecf9d9e2d129b8cb1b05da2c929b7c20b06ca438a767cecf01ee0d641bb826317aa2fcc5be8e2105d606bc9b5536d822a4d9c0bc536b9d3a43cc7b253698f3e05f242fc05310bd3b3e9628ecea6cf1ea43f1828e8037454c021801b02494d061339340a6cb03dc9b1c2ef05e22f0a9b0c35904c60dda9afc01300360232741c6f90b811ba60258e828dcb0e1c1c084c68b3f1ba42cf86e48343172c0d0535d88ee0ebc251535b82563c929a2c2a9009e0a9a07bd20301ed48f60128017018d3d662b68355031d0ad61aa82b49d7b0d5491e49c58aaa112c29d84ce8a430eec75e44c19eb20982101c68f228103de9a2817109822df44e489c5040603dc1af8275066a0bcc0cc9129037e4b147108aa30dde0aa4290915318cd4d2e0f98e24a68b03dc13a819f09820bcc9a550878afe03c4905841f0d36421c974c47325e6124c8b7525b842202ec8d640f7a68a0dd49ad819917e62d1417792c50982080c07880f694e31e748f640f79c7a3b5c97480951d3a29c407b925aa6b74d141ba8bf3168a4b148a68afea6b317742ec82aaa6ab03c49aa4af9825e04ac57c53578226061a9aac68f04b54d4e3d187b4a68b0be49a250c18a16129c82ac39320a906fe09c90c0823b04740df82aaa6a308448a8534f8352069c12c534d884a39d29a5c33f24ba3bce0908ef2a06f40dc15c5349854a37cc0e253478bc619ca3b0c7070ec14d161019343866a4d061ac8376a64b4c943af46ef84ea1bec3779244a2531d34894533f8d261a642e0533d894e142c99dc5550726131a99cc5a724e504ce09c81330055438e078920b21c601dc12b50e384ba095c30681e690ef155443b4d4f9a9e2132538d0e314e202bc5b752ff8106299a974d1490082006406352bd81062c1a738c083164937966f28e7101ea03e474b50e3815a438a8eac55d067e475295cc79f2355080e17c82029def073477b52b5894e133c265850b08854ace2578544a3371ed40b1c7a302c53df62398471084a3df289cc6fd21bd3bce6f98ef305493ef698e919a9ea715b41aa9033205e3d4a74cc363227137ce15285e705512dee38184fc95c701e40a3471f8e3e49aa101d20304050926153832d035a081c10e420389820924101833f15c60d7481a4ae38492080c0cc84c115c62ed457f8c29184a082498e87df81ae1f7c9354ae396f62d52124d31b04911c7e3dc830c84931bf46f9824904060cfc0cc8acf09822ad474c808304ea2b8a124c203067e066437e82491be6130474c831904ea0ddc35e871f04124c7495a471f84062edc5888b990106)))) (q (q (q (ReplayFast.packedGroup 6 0x3dec80190051fb23f0c0dac64d051206d43e1859e9ec718c439285d727422cd43178b490bb61cac9e08b45090e4eb42aa84cd098e044c29d84a708962d040538563030629a47b1817b104616129e0c72b23694eb62808b410aaa3dba9d0c33b0ea147ee095834d044518ee8fd86710e9a18ea9c7c26f271d4a96354877d106d469e19d92a48eaf4e248d346ffa2ba422c2c546698cd21bfc3ab539b8a22067a91cd23908e14e461a99000a61b060c267524d8a9a4c32379c6fd2499174e1a286f2807700ec2e951f7866247da9a8c0e926a1211e34988468f8f019c3e3516986aa45a28e1c56d2385430e19790c2a2fb01e48be538b8e3613ca9c0c35311f93e262b28f890b0d4dc627392fc9ce339c4418536b8a9623b28cfc1a7233d3e4671481ed1f214d8e2b285670ac62bf29abc53708dd4cae25e9274a63b12ec1544c2781ae309a4fec5650ace27f2873c07721cd286650c89f2a2ef035c8bb53098a6e150423952ff8aea13d25f7c53317dd4bf603c83b89c2f385c2c452c98c261702962c3551d0148e691c83b89473141c2818a38a57b41942795269a4d234e295bc6fb037617aa954c5c1041e4c2293dc53b0a5a132a710ce21112143e687c85889f133e24418502b86320c3c1534139a05607941b08139102d49de82791cd110949ae02c887ca1b3069486c52678abe1d5a7a1c519082d0a567a182951a7630fc0fa8d08a4cb0e0c92ec5370a8211b2916c5491679469e2a589eca30f152c548514d802609dc08d9348a2670cfc92e511d810a059286ec8ad08f622a2506d2f7141943660d48234941b34c461f8d3b058234b208bc5071419044619f811724f6044281bc5d90bba0a9a70fc5291c3d40062b2911c9fdf156c2224f998aba11120f4c1e909e5332e1998cca94ab02bc52a4f938a0e2afa7bcc3a3002a17027b1c54b14d128762d785bb0cf1286650c925114390a8e83a82a29ebf152c2a48a989e9715245224f458ff20a8e26482a3098d3c3e008800f01e53c363cf92369dab3fbc80083cf1c9d385e3d8818e8447159c111818e8537011494a429585360a52707ce171daa3b2c0f781fb1c1d3b5670b81fd03e6383a765ce1303ea3d1270bce171d9607ac0fb8e0e9d973e640f68e389c2f3d8c7a581f11c2d3b262f786209c5b38b47c78f9303fa3872716cec91c5a07cc7134ec983ea07c47d64ec78a922bd2741c4a71cea113c27a4e71a066428a710c7f10b11292633384971491387e296846c9997141c5b64c2786a2471a5cfc48909062e7a5fac34b1ef104460c3802b0a5604425f7c53b08ed2dde04392fc95f3141c042848907c92a960428e088ddb1bb474149cb8166193486e469786a2463a16ac17105aa065a320c01b0c820ce434b450f8a62424428746db835e3d6a320c19f0db6006c32083710d2d1b6e00d83730d2f4e1c526464186b60ddc19d8a4c855b1b849d640e7872e131a00dc0f700360d74073857b0ece1b6c320825f055a0d9c792464186ea1b6c00d869706ba15ec3b380e704be0ab43204697a6c64dc2320cf2b06cf2be45f74303a7422a942e042d5821e0cb2167c5590991089e1b492cf04be051a087c2d5021d039e0cc869700360d74073833706ee4e2c07b82f704be067c181801b0afe43c41ae8337245e1d24828876506ce065c087832d044e462c76482cf1c5d0d9e07684b925950c0e34b80e7066e006c1ae8377033e43c4396872f0e9248bc820825f05ee4e2c07b8303041608d41198367065a095c9cd82c7230e004c33690d68607006c068835d0eca3d0c932935f012a19040468303008e272a34bc3750d2d2c0681d92670a891a5e34b819e954b33f401280f28d2f006c0738697270129c67658eb703de3b524e5c46908be103a3b8c57b08ae425a379c66b0de61d4236dd28300350b3e73881cd2655043e08782c681cf4e2407342c78db609fa073c01b033e034434d80f72716332c1b8801b033e0344878922f06ba039c7108bd481cf1d2416382cf01cd04c62ab84c6825304c486c4069868649da00dc01b02522a945388b4701061dc4105826306b238bc7de806901191dc607b8bd7168e0bc40418b01176e4c7406b877105ee4b923b8c0f717ae0bc45fa8ec704de04ac0e6903682532a9400d81291e9a191407b8339278a2f5c5a38b7f035e0bc47ad8375279104a607b801b17ae2d1c5bf81af154a0ce41788129258a4aa2094c0f700362f5c5a382f101062dfc0d78aa5067229c458089cb139a029c05880ab015230542ae81871eaa04a417b837517ea3844095804323c63c32094ce13012a010c8f1808d20f60eec787805500de3d140948f5f0ee244ca552c19f14e306645bb801b184e2d1c07b8bd7154a0cc470f8d91182a12143f780af14e21eaa70fc01b18512dde0cc801b168e2dfc07b8bd7035e30a470f833b278a0bc49628f6480372ddc9c8801b01ee2f52871c1f51f293ef62ac8343017e48b200dcb77066e4e1c5bb801b1f7a0cdc131819927762d140418e2f25924adc7924fbd803606647de401b96ee006c131820b066e2a2e1ac90e3033d006e9c5938105ee0dd400d92ff1516498a00dd38b01ee020c00d4761869e1d82875c0d7232d3d761a9926a951729fc0e68a8a9df715e48864ecf86be3b3a4e2cf5d228a43cc8758f5513892dde5bb80f727122f5200dc11506ea) (ReplayFast.packedGroup 6 0x9045854fc18e961d243078fc0a63b116464b4fc39f863552313c0350c4d4b263a6874b07064b2216dc4e905b54c5e25e931ca22b44542cd869f25b2340e3a687471a7a340c69952d98d4a34fa888c05b22210b6e3a587490c220b6c39152418782470274ece311d3a171c6a04e9d9a660f8474e86209deb014c19483171de9485e2e285c71ba2369c41c8d96a0db17d469685c90c4617248364ef59dea485c11c520f82b232e28ffc3bb22de386a06ec05901ea03728eccf631b35475e3a6874b070647fa8e2c04b0456436a89dc3cf00b644ea7e9c6bf1fa5454e2e483db225545463a68541065614dc2978d7f1ad21f1e1c190b480af0f3c405885102ba1e143e3805700e232428a3c02f006231aa87cc0710f8d401668e90251b6601641f1887c9baf057468b4cbd9c6217a41c0874d0a820cac29b852f034a42d43058cbd1bae1a848124cbd9c62182c1c490f91b9e347c2e2805910c20f8c80284bd02ae32f287cc6a102ba36cc25e90c982ae32ea685c3cf00b244ea41dc5f50b8e20ec68586211aa2353435092171aad422e219838ea0bf116464a4d119a26343c68888391a3940ae0a88ce29fa71d343a38fd2a00b363c6b88db70c1638c27ecc74d0e8e1a7c3508c591fa708b49a34fc382a233827e0c4e50e453efe1e783db1ad13e162e2920e9edf36c41e78c529ec7361c1e18c669e2f3c5c6298d8f078635c278bcf17188e0f346b44f17877e0f646254eb39a26019c6c54e9d8d4a34c4719c60b1a7d38c63a6874b034a0e042f485c09c37364c6ba83c318ad31562e485c71af5216e19d8752908f0be49a04299949e1934522410d85320432405c5f50c45201614e90f28fff0c849bf47fb8d023a023aac0870c0618d21a0c3410aa61d523c7c35d0ecd1e1e09590a305da466a3c1c41f10b51de601a85cf226d1ba6204914689f70a7c37443f187e213ec72646db890e122451446cf8d9e397c0ad8dfc8d9f05740ab8f068b3f4b640f881eb1c350fae1f58ff51fae0f447fd44fb9fae0f647fd43f982aa38321f8c3f11cbe0f0c7f343f1877e0f3472243eb87d63f9c1de900887d70e941e2859e82130eec04a4099810e1cb4301872b1f92358c6b0810901320fac71e8d351f820f147e283f91f5d0fae1dd83cd1f8245bc1f840998e5a042404c8e3d080a025204cc72b0e5a3f241f881090e5a02647e083eb22dd135e38d814081331cb48328f9d01324764437409982121cb43928fd30e563f2404386030f06026440590ca8133016c3c780991dae3ebc7598fc501f2135c74e84fb058a3d9227dc0332481136e11587f889af03e40178057013607b47b287f91882085c7e78431016d0266038878f0f9e0e040c984d703da3ebc7b28eb3034a1fe40298c411f8a085c11581c71f9e3a7414085cd086203ec01786e7016e1b3c04c85c1108e03ca26bc159224a3bfc157905e82131cb40848fae8717056477f41098e5a1cac7e4838b1c7a04241f8c1531e550b16115927082131cb41628fc51f7e1cac7e487251fa60e2c71e84db0ffe1e1c3fa90b3006a1b6c043860307e21044319838300f241947ce805902123f442348ed701f2022c0f681591eca3bfc0d2804f02160714015822b044a4542084c0591f7e3f247e984db0ff621d43fa883f0ba2358433e85f902123d940d284d705021b9c36785c102b23bfc62a804f05420a6432181c506364a6a26bd379009e13321f8d16f1c623f02162c0870c061b0431a872d1f7e1cac7e487251fa60e2c71e84db0fea42cc36d83f11f820b1472d8f9d02a6419479542c59c7a136c3fa90b31c6504260f682c503aa085c084438b8db61c94396872b1f923efc7e980870c063ebc1c58fc507f3102c402438b8ba20fe42698f171f82135c79590651f3a1de44019049071613ec8eb842d007e3bfc7e78c551ec91de678b931687f317441fc8fc10ef20e2c3fa90b31cb63e74832806d1e56454c0a78efe8ef310a4216842f1f9e1de474e43f987f2025272dc5ff219138ce26b8f2b1c6341948658f9c8db71cb47df872b1f92021c30183bb07a23f144028fae8b3f3f841df8ff489d7122c23e8a02836b01b48aa40878e561cb436d8fc90db6021c39587250e5a18c42ee85d70bb606d42cf93a1012a022428385051c62293452584eb0a9e131a36dc0870e4a1cb431885dd0bae06d42cf93a10db614141778a4b0e3628d236dc72b0c6217740da8f8503ee38ca043c72b0e4a1cb431885dd0bae06d42cf80870db638ce04a8e5e8db718c4392872d0bba175c0da80950b3e021c70d8e3d0db615c439586310e4a1cb42ee85d70bb606d404a859f03d638cc38d92d920ca455c7bf4e3383d6021c96c9065110a38cc0aa8e029c670efc0aa8e049c6338c41df8e328db718bc00d872b0e4a1cb431885dd0bae06d42cf8087012a141c72f459fa7423d8c2cf8e5b16da1b6c5e54f6386e63d8a7b6c5670b12422c9144f63a74228f404180951c7a0bc41778bcb238a2f9a51dcf63147611ec5214f638912120c5fd4e5b866a40ac1bb4e418aca43e271bc555098d3856243848d146d1f0e38d91568b3f0cdc7b641b58e4a175c9d085db0c5e1774318872d0e562d2459a8f63167a167c3e18a07012a021470a8e591c6e396c0da8e408f874e842828b410a9e3dba2cfd3a1166a2d1428393a1167a2cd45a484a308fa)) (q (ReplayFast.packedGroup 6 0x1d24005837b0bf6315438482810f960a74276cdd51fa6329c69684ed1a811c2635087090a2626623e5c3a5053601fc506876f9fa63752342c4090125001e14d85e3000e37543508dcc800f0a6c2f385e30b8617ec00580071b8635dc6e8861d109a212c82490b32482019489a8cbb19c6325408580710f8a12e426983ad18b1001e3c6850d0bce170c3c6829b0016373431b85fb06f61d2430e884b21661ddc0329135000e1dbc3688ce7192e01c43e5870518161a145a58409047e317c0f281f51a411f2e60083ad0812317a003c5fb0c3a212c859800722f51e362fd870305360e941bd800b0a6e14f46d88d7109e617243c685e30bce36cc6dc86a10c6e1b4430e884d10961ff485981a300ca345c39f8eef19b91e362e4800b0e9a1d2c3a481a50b821c246d98fd31a6d1c2635086371126275c4dd870523711a1e0ae8d3685370a6c203864f8b46186629e852f098d16960f891308b473bb498c4535886631ea271cd87224e377214dc29b00161d1c59a8747010628f21f6cb3716661a04586429b98ce102c14d8537074a177407a92f0821304241e483c31ad9042662783bd188d03d63008f1081371504297844704621112005c1090016476407a809b1d823bb471884bd0c061cf207ac09b0212002c297853d01ea217c8d98f1681eb0c5c29783250a7a1bf492384ca813703d4084800b062e0c9470d8c571b26217c1e683c91ede026c6d041119f7e312c1e08c4681eb002c08480f5062e0c941f68c4b07960f046298111188d0fb6005810901ea0c5c19283db079e0f8c6b48d8f0223217c04dc09b097612f41ba82a881eb42ec62783cf1b1502de05b907481373bd43fc400b8776002c88380f48017026c3ca83bb022235d483a8217188202dc6e1800b0b9a371c25d83ed1b61085e3ca8d3a816f15042978c4109b61122005c1110f2a026c6ba8e310c16371429b8383034a14bc3a68541065617a485a8dc92592346c2f687f9042e0eec83a885f107221146e18c7f0c6e02dc6d883ed0016371a1f6ceed241d002e01781a308520a0400540b782221e5404d8d750bd20eec4228c7f005e38c43058dc51072370c31b87f9034a4b2468d81a30a6e0e0c297874d0a820cac85a8dc920ea10a42f6885f0502085c25d8dc700171b44373808510de21cc3b7878d001602da088c09b07760f841f1811103b2186c30c81fd03ea0fb46b68d711a5a35246878fd30e5e1cd47459157110a35dc6bf8d7b047e093c15784d30da235e43848637111221e21f6c383074a1d342a0832b0a6e14bc0d280530ff217a442f8e3120ea085c96490b50502182c2148d111a1a348c68f84e3227e348442c86d1146107661d281a51b0e1fe42f48e3120ea085c96485ed0c1610a40ec8dd91c6217b42f483ed0c3e3e1434f8d03188237521f6d07508521fe410b884d109614d441f83a907da168631b86a10c9d0fb61f684e59b46310469943ed9072417a0eccd111a3e18dc350884f1f09044604d83a51b0e217c37e921681eb026c3ca8c57188e217c07a85c70dfa317a07ac09b188e38c43058c5d077641d4214885f05021fe410b879518ae04442d085a301ea313c1ee86a518a612ec62f86e710e6215c327810681eb04442d1809b188e38c43058c5d034a17a49648c3d077617b442f82810ff21e5462b8329062e20e442280f50472216429a8fd910ea213430f81f30dce310c14f8c5e8223069404d8c470bd24b2461e81a31c62182c62e8537070614bc3a68541065642d463185ed0776014c3ca8c570222313c41c80f518b2215c31b88270da2317c77684e3188612ec619815b18a504460d18e310bda217c14083dd18a612ec62f86d10dce21bc3b78637020f31646208c3e81eb38c43058c5d20ea10a43fc82170bd21e5462b8329062e20e4422823918b23f6489f409b834a1d2c3a683830136170430585ed0a6e14bc2a0832b216a4b2407a83d307ae0f6c2e483790776441c6298c4f187a318c62e8459185e090402f8c3f03463f647e98c590c6e1a1c42e88630ffa1f3c36881d518be07cc39a8c42813703d41e983d707b60eec02e9107189d01762f385e30b920de418f832508b2017402a807900f601bc61b8c3d18a6316462f8c2f0bea115c62e86370482026c631872f05ba3f0204dc1a30da20adc2d287cf03b101762f383890a5e14f490985a70772115c22c85e70bc617241c483830652150418b8537063e14bc0d2809318a6316462f8c2f18ba4dc427286a10bde18dc61b819718c601743688107014a112c04d849d033e04440e082690471041e2d3845907724dc418f8537032e179c1c181a5020e1274297853d261a067a083c59709464e6c192853d030602ec1f6409b985e0de41948541185a029401c8433013600ac4d48107217903d63ca80f518ae0eec8834795834a17748eb40f587b20f541c483bb1b4236c47e180f50f2a33843978dc922ae346c15b8329063e115c22c8dc504c2324c120808916151e563978329063e0c941738e8b06ea416a07ac72f1b921cd46e386d10ba20de41c4807920e2139c165916b0bda116468d8dc51926068c02c824120f20abc0ec87c90f961ff43ca86371b8608c463f80f5232941e6297853d20f2133a7e1c07f07760ca418f83251aaa3f0c8ff807920e2139c6e4916b0c2645f422c8dc51a36098464981f10566) (ReplayFast.packedGroup 6 0x1adc6a340378e9a1d1c3578670800f0a6c06d842d085e001c6e1823118fd001e2d1878d0536036c216842f000e000404d83a50016150429b822d006e370c6408d1d04561e4c8e281f321e6179c64a8d57053a019403040db8f1a0a6c000809b01b61a1469d84331b86173c005824f1a3613b48e287cb18fd1a1606d800101360e94005876f17f6104c02288430d091dbe3c680db0b46093c000809b0866001c1d285410a6e1a9c68e81f518b208f423745a380021f3c3c640db8f1a000404d80db0b4608c41168c7f0fe61dbc63447cf874a150429b846f0edf0384684800703ea1dba2d1c0db0f1a001c000809b074a150429b86cd006e1f3c3f985a3238a31b40fa823d1859168e6448c6903ea168c61747f3874a150429b92428f9f0e942a0853718fe012c11590db08dd1f2e3fb803881b70a6c34f800b1b9a17cc06d476f847a30fa219c74d0e8e4e8a14dc00101360e943a68747086635d42ee876f053635da3b7c4331aea00046b683a50e9a150429b87490ede1a7c3518d791a5a180434e825108dd1dbe3b7878d874a000492e476f8c8a10cc6ba85dd000235b404d874d06521d2c18b81a50c02170400b81c50ede31d411c84310d6e26b23b7c4331aea17743c98d2c8d0b0004276c3a50a824d5a219c0011ada026c00585f30866323c030880910a234b411691d31aed08b63a687470bc608b433c4433800e00041d2823d188e07d468780e124b908f6022884280c301848bd40678a32103a01bc0e108dd0026300925c800f361c0008dad000e044c98c80070226000404d800b0a5e14f4267876f0a6e15041d2846d034a1d2c00585e70a32145c4998b31247646ba003c0010136002c297853d006e3bb42638433000e10bc3b74007886600dc776853d0a5e131c000809b001613b411e800b000e08c463f85f30012019a003cdc30be6001a11ec04f0d0a177411e82310f2634f2342c00b09db10b43b74433806e3bb4000853d0a5e131c04d800b09da368c699843318f2168c342443388661dbe28c8b2c8d0b00041d2800b0e8e1e4c2ee84131669168e1158148807300e484544ed809e453c699429b8ce21abc92e423d9902453c6384067a22631fa01bc0011962026c297853d099e4c642f3873119721d343a385f300ce31ac01b869f0d4e19c465d40678f26329a003c00922250006000800709fe168a003c00109fe1862000c00b000e1dbc00084ed053635c46a88dbd00ce07f40f98c531a2e34dc3088fd3237a08f46d98db724d23242033cd511b7a171c2f99159109a212c824883f2166490441c8cb518a6019c68b90651d0a3372033c0672212075c72d8cdd055e134c692429b89da0004005868508120a6c63385f322b2212c85988391b0d0a6e34284090ede0a6c975468589da1dbc14d8d630f1a07cc97586851a4d1e36005802d8e8e2cd2000c007053600046d88dc70e4e3722000c0010b92361a000c76f104e21344259049107e42cc3c680011aba35ec3e7883918be00b467387f30f9520e62f98eb8800342cc3b78007001606942f38eed107200046bf8d49195a213c2048157188d213e859874d0e9624cc2e086112196343a000c00b226e00048bd45358a8214dc297853d1fa614d2413c78d0be61dbc00588270c4620e63b7800710721c9c6af483983fa07cc41c8819187920e6342872718c5209e0058d5d0c461f3e0fe81f318be1f2e3428d208edf001c6ef872f1b81019640190490f95001e14d83a50f9e001c032876f0829019628c80078f9e001c6e080651b0d1fd6005861c80cb13b414d869f00ca00b439a85fb0a5e14f43fa8615099d1fd62e4800b0b4e178c77787f518be3744690912b110e31323fac5c90da2187442688710dc501966e6800b0bf6172430e884d10964124859806522a6025461b45359b661e4c29a47cf85364d942768d87000e209c2e4869f0bf6002c6b187cf03fa187442590b300ca1fd463348278d3e17ec0059171109642cc032882719a200b475c8c42904f002c2fd869f22e2212c85980650b921f3c3fa8eb918cd1fd6016868519911f3e03388608edf14bc29e8097098d1da668d8703063e0c946aa82df03e20acc593424f8e9a1d241278768805b011420490ae800f001c14d8dcd1b8237646c38d470ede3754005874d0e9200b42d3869d047e093c693892903ea2064633402d8b92002c0168793190e10cc64587f5209242cc426806521de33b43e7882722fe349a413c1f5260d1f3e3a6874b002e01148628c6703ea349a016c02d007207141158c868edf3f4c6a3400789da001c350803d8ede351a003c29b000e169c27685fb0e06002c01e8c550e76187442690490c2a1f2e6ee8d872482330a30ac04f1d7d00f61d2829b000e169c2768dc10e0619f430a85fb00161d343a38eed0e6a361c66185c9007a1874426884b209242cc1c78065085233b433880771baa10cc64386e925d60b04633478d8b4636e2384cd5703fa3162342c045081241ca276c29b1b99001e14d874d0e9606943c680070b8233f42768dcd0bf60dec00587490d0a171438446858e6a3bb414d83a50d0a28343e78fd32192355a342c0170d0913b60d2874b0e9a170400b81c719fa17ec14d83a506f6002c3a48dcd18aa1c243e584ed0d0a1f3e62c8fd3141913b63a4800b06f617ec62a870905020a7400584ec8f97))) (q (q (ReplayFast.packedGroup 6 0x69485a860b25b234ac684805910fa350a01cc031000e11e400085e907021d342a0832b0a6e14bc0d280b71882365462c8d570f2a4b2485a83e91b8632f48024031800e11e40008e31074a351c05b84db1882316464080311aae00e46e78eb10e1207c46e186071a3900e63008f428063000423c80b70a32026a017c00701f634f41188c708013185c00085e9001600c40048231204a32ec43e86151aad002600085e9001600bc8a3861501b5001e0038009187e11e401e800100a6150429b884308dd002623c80011c6200e43ca80088073000442f8479016e146404d92d2800f191423c80011c6201fc003803900ba02dc31581d881b731fc6368c8324d631ca02ec479000238c402e87950c161b1a02ec00108f238c4004800108f217a41c0874b034a48ec3634039800e01fc3228479000238c4116805d042e093c01c841701b5093e3518d3b0c0234fa02ec00700fe11e40008e31016e026c12786a3006e105c305805c806f180401b424f800e000423c809b016e08b471885e90702069412787950073180401c424f80fe1d342a0832b0a6e14bc20b92c9216a1da46e4422d800e01fc3228479000238c430b86a701b607661d8841681b700042f4800b0a8214bc29e9075016e2ccc22492f709f618548b6409b800217a4029852f0a7a48fa032c6150995001e03f84790002001c20083e91e85018603f832906560c7c14a92f680bb1a9c3518dc4807311e492e400780020c5c25d885f064a1504322847920ea4cac17c82a88003001c23c803900c23a2c03d80db00721e5469d81a50072018496485c322ae01743ca800100fe001c00586a71a5a189c824884d0b364bdc1668d430be21872030c0390f2a37346c3800b0002017400386a70c4e41244268c4d1a4d017601c87950706000400384790136002c3a6874b034a01740308d771b8600d42178c8100ca373c30585c10bce37440ec8d1d0bea07d402c8d3d238a325407c808b0f0a21448ac41d980c200e40328dcf00f6419c69e406580c234f403080070072076468e8e8b0cfa11e403241d980c2001c02e8d77085e320401c87951b86000401a84790136002c0fa8e8d192a471469e406180ba001c23c809b046208b4030842f18e1018600384790136018202ec00708f2026c02e8d7700c308b4696405d80721e54003847901360764000803500fe00e43ca800708f2018420c809b001617248569049109a017414d8433049e1a7c764429b8b920174005829b1016347214dc5c900ba00e4000800b034a4b242f38dd11a2a409439782db2056355a02ec0390002001c23c809b001601740fe81f5045a355c68e872f00f6419c8128dcf0be21a9430e406180721e54000800708f2026c0058541165a01741168dc303ea3474745861300f6419c126923880bb00e43ca8001034a34ec69e81f50bc64b246844001800201743ca806080bb000402e806198960114046800708f2150429b8cfa80bb001c23c809b00ba018462c822d187d0186030864e849f0e0c003847901361d343a581a50bc608b471985c080c301bc022806083b3370c1168d3a80bb00f402e40dba0ce0196126930880c30fdc049405d80ba191400384790136002c62b8c5d188e1714353842d00c2214c8e9406198ae17d42f88c3d18c601ec833912f25ee1b3459d405d800e002c01e8c57188e17bc61f805d185a446c824884d23a50176003867d08f2026c8e29308807b01143c540078072001c3ca8dcc800f001c01cc0011b35001e0038dad08ae376201bcdb702ba356a003cdad007a171430b800b0c6e17bc032824f006e001c6968c3f1a564bdc1bc806102a23334343874907de139c59b892f22de2cbc3fe87051a85001e6d68037049e01942f7803d0d42002c3a3805d00c2412400380db07de00e40fe8b3481b700f42e280010016069406d81fd0c42212c41f81d91af6179c96491510b4a343a0ecc00b006a322c0ae8db90bce14d206dcd491aa235741c88eed1955001e0038dad007a093c01b86a10bde019402e80612092171400583ef007207f43bc81d8807300f42e2800b062e0c946a480350072322c06d8c7280c317bc35086370b8a002c426885d0c4231340fe84e31a19017601e85c500160b4c623803d0b8a002c297853d209200e461687930bce017427f84c6806f093c03285ef007a1a8431b85c500160a6c426884b209220fc3bb8061006e138c14e8c4718be00e48e08c2d07e630ca271d1431d150a7601b9049007a1714005829d0752343c6908039238231b465283f38456201214ec03700160a7498e40379dda00da14ed0490dc2138a030c00b187e018468481f520d90a6e01e85c50fe9093e03285ef007a1a842e28001001635a46988c4b049e20b4005803918ee08ac27d90f31b2e0a748e08cae849f00d42f786a10b8a002c18b83251a9607f48b8884d209200e46458c7701b710a411580cd1de643ca032c03d0b8a0004005852f0a7a01946b48d3101b6102469c884d209200e463b822b1e8a43ca06dc0450cfa150429b929508ed0196022806f07e5017662983ef00b90186194831f20b63a2a01bc7352631001e37086188003001c0008dac800f0a6c000809b074a1d342a0874b0a6e1d240d2878d000e177430085c1002e39dc01b80610d3a11bc070825101e234f418f8749085a26d4818890c80c3) (ReplayFast.packedGroup 6 0x1cd46fc44e38c8a112a0f2c4e302ee00a400b81250b22163c27d895d00ca16d400f82f71276079477b89888b371e24147459186ea163e29a858f139213ec4ae84e312ea0cc40328269234e24ec45a8949134e3be4056854d0301163e4e4858f213214d22c7c9490c8213ec4ae820913920cec2718975066205a48d3932306ee269c4e7834906ae48dc3a29367131113ee2c784e302ee22d4032801f002e13ec046893b010637da2c7c2670a6b006c45a44fb8052005c09244e385020172032c11309c6044c1c082cf116a01941c18029003e066448a84fb0a3214344cb89b9028602140968e050782380a27dc113059e007c00b939c80cb01944728017003e13ec04781130a320b3a27dc11309c622d408982cf02de044c1c18029003e0e141c083870ab2146428684cf132e1cd439880851c3638e42a2814d1c1615f40a142cf87020e1c16744e391ca0454271897489db0d1c0c344d985e61362271c4e31391130e19a86fd0985139619a84c289c70e041c387010aae133a26dc74702de157c81d44c384ea35aa259c35705b910b60418de8820f26c42dc85ad002e0e0401280cf0cf2253405992371d3e3aac3cf842d020d1126411858a886723644c980b31289024e1a98f8880a7024c81d83150ea61b94917805307ef14544ce40938dca0e046c385d1000234141c18d9b003e005c1c384cf0a320fdc20184b312da4124144884d1ac61cdc6e690ef03f6024c63344038706366c1c08401803e005c0478f6287ef00046828317064a0a04153873722aa373463381fb0ba90fce1c283871bb637742a243ef8aba031422543ed8906162207fc1270296065c06980fe87d70e141c091a487d3226c8ae88c087670ecc24c808a877b007c00b808c87670aa4098899c8723098c82242db8e8e2672169c08318c90b0604182c0859b246406b895e85930d6485c42a9802e0eec00f808f055104c637a8130857b15ec3c742a987060e041f8413187020e1c098429d87060e1c261429b891a225a14ac567069a385a127c383070e4e2a118c9d3091a22f2116c55123dd014e0298383070a0e1c11680b70b1e164c1de8d991b361512116c053070608c41168dbf077e3662118c053070637041df8d9a845b0e0c1c28381070e0fac2ca85910a89014e1c1838100a611e41f583810b1e164c6c38d832075085e1e18e5483b30f6c98041d78aaa111a08dc01f002e023a083c8330b15036e19a8846816f165c2c785931b5636b481d409b84de0af2045c383003e005c1c0807f811a1042029c07f0b2a014a03fc3811fc1019608a805c80c31234456405d916a03dc4ba40599136120c48640578e9234ba029c3811b06361c2c8903a807b0ce40cc93bb1212428c4c0403185924642017c6390c7a0972005c5a70b6219d2004c6250991001e2a9885a800300bc003803d1a9a00246ce80011c6214dc18f83250a7a002c6d087950c06181c27982df02aa056c66c815d19623494627400b805e001c01e8d4d001236740058eed02b632c2005c02f000e00246ce80011c62217c140800b1b4e171c0188da500a634e42724053800e00bc00580011c62217c14080091b3a369c2e38317007a0c9415486171a9a2134425887121661b9c3688da90c1e18446c58d131d6605540f981d71cb633641578d3309a6349420b80b6807b002404d40318c1618343048d8b1d6600c46d440378e2e13ca017c02f00021bf442f402f8002002401785e90c2a14bc29e84ca805f00240008e3110be0a04029800b006e0ffc1fe83e7005e310c6aa8d511aba352c2e3805b0062357c30486111ab634340fa8d0b107500be000803707ce0ff41ff831710be0c94154811b001238c4005803d0c12184402c84db005e015c62f8c531896317461e85c702aa07cc42a8c3721f230ba02bc1fd0c2205740a88db91b1e345c63e8cdd0b8e015a017c009005d0166000803707fa34ec000803707fe0ff497b8e31007a18241f385ed0bd2002c61f91151a62000471885ed0016444201ec001006e0ff442f800920fd00de004874300020c5c3fc8807065217a44228239012a002471885ed00161e5430086030c0e1b0401b8c431a96355c6a88d5b1abe34341bd86370dae068c4018d5d0b9a1b443fe4037864a0c7c301860705be1d2402c8037007a098c1f640598a6e14f42798c3d18c6312c62982b309aa2f8201ec60703e2375a017cdb102ba315a004c0090002217c18b8325262d002600380010ff20dd477a8d32800f000402985410a6e11e40048007080648540494007800238c4003860f08f2182492e4007805e001c30b800120fe217a01cc3b309e500be00480010bd214bc29e802e80631b4488f90d30dcd00be04b8064800f0024000802f080a001c6e18c411a7500be23c8001001200f402985410a6e33ec0494009800e00040188009005e1e5410b8c411b8500be0178000801300040188007001200be6ca8c411a61002601c84790002002405b83e9013500260d280010bd24b2468480011c62182c96c885f00ba06942f492c90c2e01840178537070214bc3a68541065642d401c829f0062001c23c85ed00160164004808b0f0a214474e405d8002001c0834039807230fc01c8031000238c402e86131a61017601c803100ba085c698405d807200c469880011c6217a41c0800b0e9a150419585370a5e)) (q (ReplayFast.packedGroup 6 0x23b42a58e810b120bec419879f02fe029c0eb4231892e02da116c0851c8a09547264109870a0e0423c9275021202dc23c83eb0baa277405b822d11221ee448f88bd1eba1a3c4b2422d8aca02dc33e915d0ebe0d4c34788fc821311e405b83eb021206644764109816e1abc333847907d602dc2ea89dd129a159423c8383070204244ce840f09fe479c45e4109891222f205bc109016e0b0c116855b0b1e189a116c22d00ba08c405b42c3845a017403080b684ab0f04731425393a6253432689b08263247c38088bc816f04c405b829d021108b608481310b2e18942c9858e821316e42da8401070a0e0c116825308de04242ba89bb0d3a1adc48c89d706aa19f499b915c84a70b0c20085b90b5a0e141c0846b0b923e6426d8672845b16d42dc869d08021adc084891913ae0b0c116825504a60944818422d87060e141c08881088a19bc4e94109858616d42dc869d08021adc2d68383070a04242b88551045a11bc12a825304a2351481d87470ce6247c81889dc8213042416185b50b721a7420086b7026213fc33e838507020174246844707ee3e6432292a50b15111e24685650a361bfc1c083850aba111c0538f990c8a1b9422d88f910ce1f54432830505f6088228dc385070217242c58831205e4574315891e88b70e141c08f990c8a1aa21fbc3850702172431589dc821319f409885b90b6a1a7420082c30d6e230444d8355021201741f488910f721fc427f858b231e188428988b082131adc44d83830052007c00b8385070215c42a8851b0a2211bc454808f1162050c128812d1a8a40ec0848cd48587100409882c308b60fdc00f80170a36023c327869b1332264c24280b68d37076423f848b1359193e45488b7115a11f40ec43f78b6a16b41fb83bb0c691776000823488b70b0c20085b50b721a74098867d00ba1adc27f80610ede162a083c10711d90b0e2dc85b508b611ac29c85290d3a1d1c2dc85b50b5a007c1ac833b231219d41058263065a0ddc12b82c303cd116e2da85b90d3a10041c2838308de1d1c1288d452076154c26d86b7033d1006098859708b604c420085dd0776046c251864f00ba11e427f8383070a0e1c2c5883113ba470c48f81710f05193e09883830702156c81d8d671892327c62245dd8802017422d8479026213fc32784a3133a162c2ad8831207605c42ee464f8802116c098867d0926017423c84ff0b161a6c32781990edd1a6e917875a8803116c33e840100b9100e1dd811b022110063a3840308022674249864f8f0a23b2200c3831b360e041dd8400880711e4327849308061c22327c7470ef104460888e1a8bbb0e0c1c289a1238624220a3c7470eb504c6373864f055204c40a3849311b1051e098864f05521c141d9805d0a9604c432782a90e8e156c0a3858f08b6117c34d849320762554454890901ae32620a3c55b0e8e193c23c83b300ba0aa433e845b092640ec4d081711d020d5448441318dce193c1d9805d0cfa17740a381310f0b168c23c89dd13621594740858905f622f492b8832828f16d42dc85dd0d3a0d64373864f08f20aa433e88d911e21e149ca814711d91e2619989ca8eb7155c81d45dd87660a76113805c828f0cec1ac83b300ba168c014801f002e15942c48831106620dc817879f0efa1d6c381829d028e023490e861705ee4e4c39e82630dee1aac2ee91f711d11e161d9805d08f20b32373c3b300ba193c373845b09b619f4154870908f21de62e681990ede16243bbc5650ace248a3b7c831205e247c8ae89dc8ed30004194831704c608d2384c4db0e0b124c4ce4701937e49644b246e78e9205bc327845b25191b961c283810aba0314223464f8766017433e85b90b6a089c34e83b300ba1adc11382a9011626844cc862112120d5432746b787060e142be80f108dd193e2b2838507023a0443285490c8a26747f789928593098c164462b8cde3fba2e4c5b90b5a0e141c0923d088e11342ad8672859b168c2b28e810b120bec1aa88331136231c92b890c80c30184315429b859a22da113d3890baa193c1b4858f0a8e4b3c2bf909704be00a400f82270332065c14d8017117a263c4df8231011a24fc2b185030b9225ec17c845f26050a6e47488e111aa0a6c09793951e691a9e0ab8ee880c31204030468d8a961722343c33524611a1608a8ee28c9f15ec3a48581033e48bc946462b935a120c45b462788f218962bd8383003e0e1401290b708d9188631088b709122662310c48d090e22a230eca3b090238520ecc383070207647ed83c1079e38fa0ecc38307023f540ec8ff08c33161440988368c23140c09682228c1f22f48f4894c8bdb3c3441945e79b22458a2c7c1710b1d17764b78943246e233a2eac383003e0e14012857b0d1a11dc858905101e517362a489b08b9316142e3c82323ed133e1c083870aaa133a2e1c2ef035e09bc36e45a38a96152446e459186a243aa2c7c749261d14d63328f4c89f7198c7a643ef868a19943a843eb8ab60faa0e4c633243901961c283810cce0fba02ec5ad002e017414080651292072445a801f002e24ec04681e5835e020c1788e1301470dd4708406580ba0a0429a85ad002e071c13481e511ca066448a88b506720194014801f002e009449d808d01060bc42ac84fb030608cc10580a312ba467c06b8d1889f70e041c384cf0992) (ReplayFast.packedGroup 6 0x1234084c3530ff5033e76893b91f7501961ac826310d100f600f85b5004a0cdc13493bb00a6418c04b805d00fe005c04680cf250a019429a81990b9a00f43658e2d08f224b447b812b052900f62da85b9004a09a402985bd0b5a033c19b8097250a0664181805d0baa1ddc29a80650b9a0ddc18d831900fe0e0c00b8633080216244189033007a0aa423887310d7608d486f81c6819f007c00b808d0b6a009419b82692776014c83185d50b5a0be40e3931105d2007c00b808d128224b4495938f126e046c08480cf1265046e28981c880a7009419b93bb00fe16d41ac820b24e500fe2b283ec804b4e2401f802508f2025c02e88bd00fe0e0c1c288ed129a152c029887b0ac246ea088c2f31d1d0426499822d113d033e39b82a8807f033c9c4816f007e156481d8199012e009402e85cd0ac211e42bd85750b1220c4819891f13ba26fc083c355231d033e9c480cf0ab216e42d68385070219cc2258183099e0b3c01283ef0e621c1411688bc819f125c01240cb8106465a05bd2bb03da07ec7d44091a57220ca045cf51021207ac98f405982d61d141aa871e80a7152c8f0860e804b009403f838307020e9c02c851900a5016601285b90b5a0e141c080590b923e649c4867280b3009402c91a7012e017445e848902360e0c1c0821680b300948d3899c804b025c02e8059080201641c1801f002e0e0404580251fe63f740488e530786041a012c059016e16e42d6867923520094154833b00fe0e0c3988e1f0ea5009600b8025019e10cc75240b780b216e42d68029003e005c01281c50cf219d408882672352453c0658091233e3dec0ec8933086602da0e2c08b00b20e0c1c08ff31fba402c1e081079326251400b802501963a8c454408b80b201fc322808b0d860fa4083408b8c8a01fc04586c90c8a01fc1c1824f04a5022e02c85b50b5a18d49c480170b5a07147bd801f00b20244045893e820f25144c9864d133101662dc85ad020e19d402c807f0706093c2dc85ad0cea094c80941078706007c00b8381020e0234209410780b216e408392491f65041e083807f0706093e70f9188820f0ef4127809700ba0e0c1c0841109fe041a127c05900fe16e42d68383003e005c1c091a90cf20ef420981c51ef624fc364808b84ce420c72a81ed1f4101661c1807f08e2034c1c2846d0afa15ec04584ff012e017402c829f23521734127429f812e067a127d1c706aa2772088c07f0d9500fe03f8383007e4972029c383003e0e048a48410807f1d1c01f82a90e0a1d1c02985b90599014e24d803f05520b6a01fc5370a5e00fc3988052807f044412787470b7216b401f84970ce500fe14f8111049e14bc1c183850702112c69e840308520e0469683831a7634c42e7800100fe007c2f98cf11a7e00fc3508e8903f61ba461f429f82220a7c069824f08f213fc2978747012e01741c1838507020fac1f98445089636546bb8dc3014e0f041d944458b7216b435f867287e7093c249811087d70a7c127811101a611e427f852f0e8e025c02e83850702191422580a7107a22f21d9c83d1151044614f824f0e8e0e0c00b838107660fac24d929502210fbe204811a822304444ce43eb862e0c7c360873706ed0ece2dc8747059b16b433c82531ba90a7e29b807f2411093e03f9264846f0ca42ee42319f223dea029c05307e5051e6a2903b062e0ca4000823282133e3c0f78fac816f3a4c0f78ea080ff01fc02e80978a2e0eca03fc07f053e1594084867d046202dc8d481990b9a025a05bc23100fe0a7c084867d0b460b3474080b706a6259205bc1710afa051a04bce2122ba4e043af407f8cfa0a7c04b80b7021222b434788a106a615241278f8908020e0c00f8017070213fc03f40978906042414f80b70d1e255c33e856506a61d7c44887b91eba01640cc867d053e15942418109016e1a3c4ab83530ebe22443dc888b0f3e10041278383002e0e0401285a3019223748f483eb1f123d744a3833b09fe01641348665046e0fbc208835b012e0dda200d0dd090612244c943eb917a120c4d8429f816e175408489b5053e093c7d980b70baa04244da824f002e009413488c1129e032c24180b11d49085e7f082171fe90fa608d81d8853f120c4604255811a167a127c24f021202dc35882550d721ad423c85d50cfa0e1c14f85651d02162417d8355069e20cc48289830f3e066445387ef11a90a7e14f83e912450a7e1c383350b6a007c00b835b06ee27749d08941011a079c460829f01064aea1f4c567070e26447388588870f0cd426c42558b9a3d342d1424f82120fa42e680b708f2175433e825509fe140c12781090b9a02dc23c85d50cfa27744768199258a247a127c029002e0e041c38177024a277474089bf09920d3c294824f131d09561f4847904aa0b0c4bd425582120fa42e680b70d721ad42ea867d0052005c12a8125016e1ae423c85d50cfa066419c93bb0b1620c481783eb23f6248c1fbc34f1d010fae4c8915d120909562e6847904aa23c40838e81066e0d3c9dd88d484ab0b3c28c850d08f2066408d936304a90fa605b86b127090b0e22491f684631a3c05b41d7835e39f2084c109016e0e141c081d704623e643598fb284ab1624418902f07d208b4484915d134108b61c183810459075e05b85e7021202dc2ea867d070a0e044ee85650462))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc29b853d005a1cb439b809709e637040a383cd077e319c0398d86828f33b46ef831f064a085c69382e7056e2c8a04bc72d0e6e377c26a8dc080f713f439784f480c701546cd809518ce0f3c0008d0500c6172c89d90ee80c7000468281fb028d015601980011a0a14dc29e805500c601ec6e681ef1a4e2214165809709ed01ee031813100661ccc297853d0e6e132a031c03300c6370403d87371b9901ee03d81b5034236b41f0910518cd068601980631b8201ec0d08cc303aa1efc42687c110ae01546ef84571bb2079c22081df190d079e2f880011a0a172c3a687470c3e3e1434f91df1ba9077e0008d050b9610a421f8dd5043216820eac0011a0a00ec39a8ddc836b018c6e0807b00aa377c0008d05097612f46ee8cc31a2a41dc01d41a180f6018c25e8dc080f700b46c3807b1b9a0f6c0a3407b80c6370439b803280c7018c6c3807b07b2051e04a8c6680f7005c02a8ddf00c601ec6e686050e9a1d2c0a389310b81051e27f852f0a7a1764263407b800234146c385f107ae353c8544073808e42ba031c05500c6181403d84ff19da053c0a3406389fe01546ef80011a0a14dc29e80631b9a172c0399219109620fc0d08ced09ee43ec4428d2683430154031807b80f6319c27f8159028f330c262873880f701e48b0407380aa377c0318dcd0be213fc01985370a7a0f8c1ee8c671b5a01bc22b85e108b20ee46ec8dd5193613dc7c282cb1096349c41f824100be0752031c01709fe1d343a585db0b823de48da89310a0e24e202ac03305d2015404c8dcc80ab45bc67680330e5e37040008d0500aa319c8968d2703de17d4031807307ba0f5c6d68d8708ae178422c8dd91baa326c31b86a104824592039c03300aa319c8968d27000234140f7806f0b96202c42687bf0e52377401d822680ab45bc67680330e5e054c6e040339ac6025463381a11b9a01540198d9b22de094a019c0011a0a172c0fb8033079e01ea02ac0011a0a06846e685cb00e601546b1809518ce07dc6ef85f1028e077c6cd83cf21de05440ab884b19da330c859810b23260eb20a3c1a11bbe1cec6e68d630002341404a8c6703ee349c2d281470f920f6c3df8d872156131466141a19ac6025463381a102ba37020d0c1b500e601546b180011a0a025463381f700661cc46ee8ebb0f7a20fc2d28d270c0e079a039c0730342366c0efc613012a319c6b1815102ba33b49b88dc08343005c03981a70e9a1d2c0d08dcd0c0e0a542e041a1800234142e5809518ce0f3c6b181f7006601ee877815d02ae21346e08cc30f7e3aec25f8ddc80e70abc6b180011a0a025463381f700660c7c1928d2705be0b748b7807a80ab358c0008d05012a319c0fb8033063e0c9402a82af049e01cc69382dd00f201ee6cd91250f921efc75d815d1bba3704392822d03423732039c0551ac60004682809518ce07dc019874d0e9614dc18f807300f601dc0ef81db1936065c6cd8cfd052a37341e785f3161a456c55842959ac60004682809518ce07dc18b83250bb2176c81b8ddd1ec60a2458b424f863e0c9416f807705c101566b1809518ce015403b825280ab005c02a801d1ac61d342a0832b0a6e14bc693824f1bbe0a546cd80791f8242d46768dc1010e1d0c2f282b11b9a34a46c342959a4e17fc1278ddf1ac60004682809518ce07dc019874b0e9205746e087271bba3aec3de883f1e263a1c676807109d2326c39182410c123762127cd2700aa358c0008d05012a319c0fb80330566433c3e487cd0f7e202475d8ddd052a01e46cd824f222d0a566b1809518ce094e0a88cec849f319c36b8f6309763702116c0011a0a0a241438ddd097e330a113d1551985085e00b81a70e9a1d2c1e583bf1b9a361c30385db0b8106d63958dde828f0c7c192870305be2c82098c0011a0a051c6b181f703d604c20a3c017000234143a6874b0a5e14f404a8c6703f607b46e68d27034e181c2e087330bb61cdc263413198ce06d469340978002341439b80951b9a07ec633407f894e1424263404d830e1324265804d0bca10f41d140618e8e143c196405d810e18d2029c1af043d00f600b85e3243d00a600990fc804b09d47a9401f891a162a00bc07f002e007c01280d11181009604b805d002e00a44568549003e08b401e88b7004a01fc2b28589106240bc85392d5114100a600b801f02e222f43a3855b2629007e00b802500a6364445e4017812e01741138061012e085c012807f002e098c84d819f0aba0314372845d028d005e0308217007a01fc2dc85b50b5a0e0c014801f002e0e142de830308ee4be4238857508f2124c0a1808f0262246414d89bb133204b40428dea826304c49c489dc8263025c02e813111fa25640c8c355231e140c8ee4131812e01743bb8025070a0e040c88f77018a138a030c21700a7025c02e803d00c2093c3bb807f0b7216d42d683850b7a014c181938926ba17342c48831206604c2029c02504c6014a127c0970539085e04b805d044e085a116c03d012e017403f838308f2460c0304217842e00f49c489d2842f08b40cc9389042d08b6012807f25a9085e04b805d091a4dac4ee810912c9064604b805d0eee12340c888c71246152c0844191812e01741a880d7032240cc418848d0b124b442a588f083b3020c081411186ae04420e4c2f320f907162b290a68237) (ReplayFast.packedGroup 6 0x23e02b8b410a9629a428f8503011d05061ae825e80af033c55c854b14d205bc9168057169a04a68db838080af152c534816f00ae48b2067c54b033229a205cc20b24a5023e04781991571023e1ae825f168204b404792831651023e1ae825f16820d347c18703057901863a393a4804f09bc09440238e8e005400e80b9068a008c219904102e20b340a1806104c636442878927096624d447988c9015e1282011c08f01720d142dd85b7034e007401381a5004609f41b5836d06b20d5c98984cf050e065434e8841054a05040d580cf09ae3cf40a68f0a83570d641b888fa835315947bb408f81720d141a4808f06ba06a205cc015004606ac063843306da02e20cac01d0046065407941ab811e09f4267836d035310cc0cf4061811e06a40d5833b06da018449c44d986621fba04fc3af013d135e0d38f9d1fa23b5c795824111f604ac4a944d58c9a3d5a046c08d2621023e1a0808e899f06a40d2833b046602e213ec1710e8e09f2259c483091a26aa250c3ed08df035c3d342a58356069419e82a488bb1e7c41983ee8897145c22143ad8e260eb2222c56721450d260b88348887b397c79c814b1e0d0ffe2b2875e87cf02b40bc4381805a34ba1a4c74906d24102187c2830ed90bae2af84ec81730bac17c80b9061e10f2175c0b906b20d5c1ae835b06924e244a589d912ee246c4c582eb12c10dc64a8835706b2254c1ad801d004e050409582ed06d63caa067c67d019d0bae137816b0e8a1db43d992be8567127c93040b99a8e02e40d481ab06760aca10cc3ff0812133205cc94b05d60ce405c83711d36069410c8f5a86e3005401180c685d706a40d582b2817302e445c423185d63d9205ccd45208216ec2d78fb90ce6287424b8339002a008c06381a7034a0e041b880b91cfa3a4474a81eb127902e60d381a5017208c407d8e271c2207ac70e42cd835206ac19b82b39a8a0cb2143c66f068a436213ec35b067641020a1c337002a06a40d2802304d233fc86c408f804e00540ce812503360acc0d3801d03560f9c0a18445011e230c487827d050e240c17b84b2850f04bc342427d86ea0dcc22e82871205023e013801d03360f9c0a18517033a22e4235827d033a066c1f382cd0a2e153c2358571236a023c2cc42cd861e0d5c225408f804e00740a181a70352008c1668cb7011d09f61ba837306da1174143827d11a211bc82081151969112e1b582871315023e00a801d011e008c1b8833708ba031c715846f02560bb4225446f930a14144bf42cd8b7616dc2d785bf059a351498c904088d7145c2a783a688bb069c0d584b288973b940ac8e00888b009c00e83e70286145c2a788ff12e204b41d388a3002a0074222896a87cf145c2a7856f094e112c2cc83e70991116e0168782889714442b7801d004e3dfc26b82ce87cf16bc00a8c3107ce3b8484e83a288931c1c04d42918dc20a42223c5172369111604785051549110e2b88db48883153c6d742e58ade14448ba42b38a2e46a40138015024a46d42a985af002a1bd426582b3099a14cc1d184a10b310ace2dd85af270e4e141a2867485631bd415d4287887a0ac4143802704fa06a400e81ab1ac60cb41ad8141056623fa158c28704fa0ac4172843f9ac64102172c01d004e0d6c0a088c3056704ac1b68f20856304540138015087a049477f828785da10f49c4897684fb069c00a801d004e05c40b7843d024a09f40a0843f050e23fc0958ccf198e3274159815702b633a461a8cdb05ca4834395851919a6335c66f83c712d50a1e013801d02e209f40a08d61034e06942208287198a0ac4677444199460ac464e443f804e00740b8827d028200540b7843d024a240c4688969022a32a464e8155025a32cc9cd8984863b04ac667427d863a05c40d3801d004e06ac13e443d8356069497a443382de1d1c1a3904084fb0b749df82de8173249405688c8807b0d7c105825d02de0d0c196827b04fa00f405c80bf0055104e05880af14e90a6614c8a12819303247038f2702ae3b9a064c0c91bf6054477e40c9829a052c71a40198032003c06444118aea0ebc68344038a021006244858a82071e8408143f38a06161a098c1310ecd0fbe28191ce87db159c8bb43eba7122fda12bc3af25fd00f61058257207e00f411943e9883e4ba21dec5730f1d0ece2659221098d0eb625390f4874f12648af4385a336063a1c1c6950d22042a1c0c015003a0232195c57b2141027e88190f4802f027c0248016860716c417a82750b66169c10b42e7868a1bac2e9904b0cb2042a098c609209618e409842e18e2a489216dc0fd0b1a05fa167c56f2339005e00b8f14859b005c7bc42cb802e4aa215bc0170dd904ce00b81328553005c9da429f802e1bc214ec0170ddd0a6e00b933e852b005c7be428d802e48ea145c0170ec50a2600b8ecc84a7005c38e40eb802e03aa127c017250d039600b80e481bf005c06f422d802e489a113c0170cc1085e00b924483cf005c38741df802e47d20eac01723f906de00b9058836b005c86841a1802e427a0a3c017036d04c600b908e8217005c2e0402b802e00aa04bc10b22f1018e000806319ea34041458ca080c732fc144828d1955015630392928067000419483170466110c11b402d80c63734019873700c637340168131006614bc29e8c50805b018c6e680551b36)) (q (ReplayFast.packedGroup 6 0x24040a181670b15050e23c84890286241a1dec563014e0ef42c785731239163e27488f482cf20d43d1816711e90ef61bc837d0a92120c1de418d8a3616ec0c683e506f60dfc2b184dd0ef620d42c585870a9206642b9c90b234e226424689168ad315fc09844198956079a098c5570261063e2bf8066831b0dec1bf856309ba20943dd8821101e05ac0c792511eb20c2420c85470a92063447788db11d60a562bd8066831b063c1a88f59031a0a549c489da852b034c1bc837b052a2be42948963135e266c2bd90528a5315ec0984295867222ac45288bb052a065228dc20311c614a44e682030a360664489451b840615ac28d88250f7622cc92c905112b514a61018569033214a4489451d833222621f2c19912390ef630c843685ff073415f42038a3a0bfc235837f06f60ef44e0899f0336248445f856b025a141426e8821104a203c3dd83e5031a496423f848b01a6259c4d989d50ae2080a1dec08d033624741de8703011a0bfc235837f137a16b40968f8306a241444b1451d8ae616641aa851d0ae6163c17f846b025a063c3da877b0a3606742d2451d8ae60bfc28e458f85fe15a42b688df033224422b9d3890a2e05dc0cd8573236a16d22b9c1690ae6163c8da890a8b1f1d1417f837f06fa15b41aa87eb0f6646d42c7457382d21d141bf837d0ae615a43f587b3020e24722b9c74505fe11ac4ca89110ae622ba2c9c37906fa02bc2a6843685ff142417f457388fe15b42a6857285ff06740cd85b90b6e16ec0b4854d05fe0de41bf837d1176164c44c91a30e8a15b43228f6685ff066c1bf837d0a9a0de40578437102620543d787ef05fe13640a0859f0ada4e2448e459f8b3e276a2ddd38911d516e623c82e48ae70de41bf837d02d202bc2b945b7a36a4e244d745938b2622ea2dac8eb0a9a26ba20cc37f06f610622d7c5af1a5d0c9e2b783268b5f05cc0ba837906f636346b783b7073a008a2d6c9bd0a0a266a2d2c8df0a0a235a2d1d09309b9112e2a7844a8b43021472743e586f20dec04283e48b3f0d044be44198832207426e4599833606744624593811a22fa2c7d18f134515ce76184368ac3452c97745378e2643d2299d33b11b514be1d788de8a53146c41287bb020d14760ce88de8a370dfc1bd812d09b9143e2bc8f7e82cf020c178816689eb0cd486344ed81ee2932274c58b0f4247b2271cfcd1cc607c47d4446f815e11bc8bb44db807e208c26c44cf886615640b783af099d135e21985750ab205bc28684a709e643d4267c3b7005a39d42128427002910661be837f0fd50e0e319849f083101d603a88828623199c1c8403f8a9200fa033c35d0676156c03343038ae212548b9425d891a479200ac01504b90a7e00a829e85cf00541884067802a019a098c0150261005e00a801685b300541c142b7802a0b9a01ec01500790aa600a8302853700548eb41ab802a06aa146c01516010a2e00a82b6851300543e34133802a04ca12fc0150551095600a825e84a7005414d424f802a094a116c0150519089e00a828a842f00541444195802a0652075c01501d5079e00a824e81cb005407241df802a08b20eac015044d06de00a8216834f00540f341a5802a077a0d0c01503a9051e00a81b6821700540d0408d802a051a015c0150215008e00a802a803b0b643a94015804609540d38015003a069404644c986a6223a011c93d00462272259ce1909663e9c0f68e60896707ec0f78e228953073478f44a18b3e3e747b281ed1c7910fe0f58fa886273f347ce81ef1ec902de05b92bb1e9e07d47c54255887e0dd40d38015003a069412a8312887f0dd46b0843e865340bc819856d0652063a21fc36d06e610fa189c313127911760938b7a884340cc8178f590653411c9144327894e142427b431386da1d1c19d90410a624842167c36500c1097615b845c84b3129c286910d0f8613d206fc2670d1e10cc2ba84a104b2129c286825b01be455c2108f7e81bf096c286871b06be443412e8eef059e0c4c193832901bd10ce253850d0aea0ed401b40df8426468406f82b70c5e1cfa12cc4a70a1a096438d90f5005a10ca12cc68f0aea12a4219831f06520962219c50d0866153c2214433894203a407784b30866067a259c4a70a1a15d40b7855908ba06dc73a8467099210942798037105d12a6253850d22ae00dc93744a18d1e0d649a7445d8ab206dc15d4433a41604f4253850d0aea108413393548843455c95e438184c64dba14fc33b053d0b5e36586390d990b4616b82d106590dc62f486148623155c37a93850cba19443a98739062218a486a810a86c712a43c14349810e4dd21a3c34724cd037612080dd22023c4a1a2cb1f14d62d1c5a1831788ba47da12fc2f504bd0ace2aa82b2859f0c643ff413985da4e3a070c0e102710b360698de48563155c15840438086478a165c509059d0a9619b9360853b0d5c0e4407f8a9e01fa04bc049012d0a562ad8668846f0c5c11b42878cb6108210bc35f042d09f619f8ef284bf0d7c14e42538aea0a5209cc60d027106ae14682ca80fb03b403e419586c6094a0a1c393237d04c619d835d00cd033e9c48056811f129c285825680cf04c484b4057819e2ae40478b4d06aa015c5a08a07245a147c28e812d0a06463c3da90330ef620c426e858b074a11e4244848d166a2d24319839300cd) (ReplayFast.packedGroup 6 0x9b61a5809a847b031416c40d181a23072101c41f0cce0aca0e6c095259503461019051047a080c0cc8bb1259e2fc42bf878f0e062a7c0688bd323ee0bb413787a50fca2fd45a040d181a24b3c1c68bf117620c0498d8c1f091a0d6c17c8b410106073417792d71f2e462c9ca4203860208f4611826d183e15845d88199183e12346118565056a2a7c131854b0b1220cc3cf91f704062f4a2b0c48d06a61fec2a5857284db0c0411e826d0ac215ce0cc8a9e8ac3158461185650a96036c5e991e123ed1586241929d181d09b6611823d17620d4c2b287450602066454f856117a6136c8fb8c0f0f4a09b481782690ebe19f4985456197620d4c3a2835b04da14be134868684db066454f816917620c045bc820923d20ccc05687a50f561fa43eb826d043606b42978bd3035e2d02297c33505f24bd215aca9f183e09745bc423d847a0c0415a801a847b08f42979051184514be15a852f060114ce1f680d706a208243db87dd1ae6091a297cafb1762307c2b3848d01962d0228dc2670a5d0ad611e931b1845032e06b8351019508f660e823d033e0c0415a851b04c60d641058afb183e41ac2468831007e162c6078507018a107c92a8c02856b08f40cf8301056a09a405c835904162bec607906b106200fa15ac23d056a067a297c33927750ad61808afb17623d748198831007e2924607423d983a067c11e82b506ea0c0460f8b41091a14bc1808b410106307c5bc8fc51c7a02542498c0f0cee19347e742b5847a067c180851b0aca2bec5bc8c1f091a14cc2b0814517e20ad409588311e4648cc2c58c0f0a0e124c601456196820bc49038bd28a670c0457d848d0a6614de57d814526b62fc2299c30105ee3b3c5a08fab0f32020c9158e272796303a28dcafb17624b7460f423d833e08f428d8b410a5f0bc41778bd3240e2fc228dc26706ea2bec1808bb11682035c04192e4847b067c11e83390a35149e1aa816b0e8a3d7406b82091ee61c0c999451ba7762fc41778b40847b067c19c823d2776036c0a283011e4a149c5bc812b1782146c591452795822b5c559851b835e020c267cf5b09231e44717423d833e0ce49dd81451f5e3c9417c8acd028a3c94180823d02564b34559423d86022b845b18b231782035c04181af1da238bc11e8f5a846306bc11843958222439c14e437f8af6089e3b3870b044d0df61b2905686f7482c0b6c0f100ef0a94164807702d90de603a86c2861318cc44143078cc6433208cc11920a90c069c48a4a856317b4919422384c6080e17c934282fb09a49dd416783760e52094d38902fa080c4ed82b102fa276c3a48223123a05c4101812902ce158c4de88bb21622744246858b106620442c98d2f135d059e09482030a96161c419879f06fe0df40b48491060220dc407837906f622ec3f78af9135e266c1c98166844704a4101854b0ace4e24267851b060e161c18488311066088c819879f024e04b47b890a3137a25e44c687210221146e28d85030405146e9c4851b099f4e244ed817d840604a42a584cf0f5e3dc429381290406152c26787af05f605f408993890a5e130c4bc452f869e2632293c2030252152c1bf837d0e8a05a42b284910a0e149c1bf837d040604a48f9883307de14bc9c489bc8a5f04a4101854b02d20dfc1be91f310661d142b284910b1211e427f888b018114a637e933c8a4f4e244cd44cf8252080c2a5816906fe0df43a285650a4d10661ae857b0656089c1a4876685cf0b9c32e865107d31c5c386802a85b3107c92a421787360e7416c83bd042e0fa492f43e5875e107c24992ec8407080c1f24129840604a41f2d389138d0eb62bc81a5032d06362499288802f129c208841f20aa005c8524129831a04a427f85070a06235c46f84a7075a14dc47743ad875a063444a43ad831a1594094850311be129c28388d709fe0eb4462857923f2234c1a7852f21ea3dfc38181270eba223444887e70fe2026c01f88cd0dfa14ca1d6c18d0252140c46f8507236e235a060c3af0ebe1d7433e87030ac102ee05d80c100450636094818d2352276c158c4ff0a0e140c4cd83ad13790636094938907ca063428189bc831b13fc0a1c4a709ae133c8d892fe8253050c09489bd23520632094d389031a1064158816f033224742948129135d14a620c816b056215943a2837f06fa15243f688310b0a120c45d42b1883206340a18203136e14a410182b1138d14a610181130332244c2b6812112e61e1c4c3855902de271c3a385751cea109c0a3813f076e3dfc25f90e0868f34bc20f84970e9600b415981a10a160e4c8ed42eb85d6157c95a83468a3b157c2944419831a050c8d484190a3705044de4419831a46a44ed430786fe0df40b58567092106360a188df0406238c1bc837b031a152446d88eb0e8e22542d7850b11ae122457c858b101a20d20c6c8950406238c0c685650e8a050c1bc837f06f60df42488587060e05ac41888371f124004462902f101e19f43818af911ae106446590a711ce14bc24d91831b12120c46d441991be05ac462857906f20dec29780f117de13cc6b283fb08e1063647781430282237a0a1c5bb0a36050c0c643bd88321e0a0b3c37906fe0df46c28d810921050e09685630672066428e8559077a44cc0c389010226050c485854902ce161a0a1c55906720ef40c381132266))) (q (q (ReplayFast.packedGroup 6 0x1342ba81e10c5e18a43968733035612b42d284f7064217cc0c983b3046e1aec11dd37d047108de6f2919926f61abc11a41e1812a0cdc01c93bb03c20be4073804d0b0210cc0f3817b272e1b140cf807d037905ee32a817a837b05c421985750d121ac422b828b046e4edc2f38599074206f20f3c6cd05ae05ee12f828b0e71039e19b803901ce043e2c0804d2509039e0268581033e15d4087833700724eec0f082f9028205c41ad817b075e129c7bf90f5026a064c16380e721ca4be20d2cf951f6e07bc7ad417b86b61604251809500fa05ec2ba845f08b2064c14393b70b7e1dcc27c85cd0056079c394872d073d05ee2ba8197026a079c06192b0821f043c2ba80390b02129c2198123245e1e0a091c74b0b9a08da087c04d0b02067c17c833700724eec1ad810f075e048c086c72d0219048e2078417008e4b0a087c0390c3a02542f1837080bb043c38b805c821f1cf412785d90a7618d41da860125d90436318862d21ea14fc2ff409f86260b540f981f91e9d011627181a51c7a07d47ce40398c1a09a419b81710af20d6c1ba809f00720ebc9db80450c5a0adc113852b0ea21c9412740458ba61d043a1871b0e2e0fa437b929b0bfe043c12b4039809a027c01c835b066e0dd42bc817104d205042c083af276e10fc30b85c10e9a109494d84690082129c279850f1cea47e437e82770b4211dc440867d08f20ff409184cd014a044c08680a709422d24355886710da1e7c3f8817b0bca1622020c425041e4b0c2058041008a08ec977446981c244f4679438b8d9e38f41c58fc8887f027c1ba835b02e20cdc3a186fd09e50b5621f8f8a83c714dc795409f86b60cdc1ba82690b02078c6c884a30ba60b543aa8635013e064c2df42d58ba61d1c2bc81710e821d0c369871b0e2e0fa437b8227041e4a6c2ff82d50c86043c23492fe83c702541ba835b0af205c41348337094e10cc12791f903c61d541a4874307d21bf43a6820f25360b1c69782d5021e004c3b9861d038e383c1b84381827a0e02307c26304160cdc7c083908c1b013440045bb8b4e33da2ccc33706b6205c09a827f0b3116860c9819e86e32cd428385a0805f0d641058337072213440178670863f067c0c98efa809b4e241b88269009a07562ba85130c66126c1d786cb0d9a4edc34581d4809b0dc45248269066e16ec1bb831b063e05bc253850d0ab210cc73a8425009a0a2c0c184c720ea08ca2ddc37104d200b4524857502de14342ac84d70b7639d439686c508a21b32073c4a70a260cdc1b5872901ce0b1a2f1c0831c5113ce1d785130aea129c7bf90f5021e13ca2dbc63f0d3913ce1a485b6849f1cf43a085d909e5027e39e8741013e176431a86010b66093a2dbd29b07d113ce2ba874109e643d41da86348a7b08cc268861486e316dc1b844d18472178c11943718a1a13442ba816f066e0dc41bb831f094e156426b8545069210941f4437189a215d40b784a70ab2135c31d8729098e132c1b8926c89a315d40b78375094e14342ac84d70c760d241f4820f0c7e190a09fc1db027e1342257c53d095e0cb22a0c54125de00b2304c549175517fe25684af253600aa2fac48d09062ea2163c3e9058e4a6a2f9c4af09e613dc1db90608be309bc08a93aa8bdb120408445eb8b9e03aa2f4c6fb0c5e1d0a03cc4a709e601e488645e7886606aa2f2c56514d516d65798acb02362bda0d4c48d035116be52e83ed1505151e55581c5150100e62a3857902e2144c7af84a7267a16d42d7803905151786253850d23f116be28687170b5d11361ce80c308990b3e10582ce8bbb107c24b846c8bab012c86b45ad84823e921ccc399081d079e0f385ac8b9f05cc959439f873e06f60de85ea8b5b16b405e80228b9b19b432d802a8b5b16b4011450f8a1a143a211c423028d08a69bc81b590be10520d2c22909c5040e081858a8277000496d40a5827606940da80a48b6f03140b785b68b9312242418bfe8b8318b4318802a8b7f0ed438b84f88b7b3f2479581531c7916ee253825f0c7516de69782d9005916d631f82868b5f129c14583e9073638da2d6c1b52359169625686de828714340a1459f8e06135a060c513018116660da832c8183126c060456184f603aa29bc14b1dfd12ae0a68f3883674e2401841b1836206cc09440e381c619fc3cb8622823312ac08c43638162193411042fd81060bc40b242278cd61964015417f866205fa0b3c57b044e1d9c043866d0df6059a10bc73d0eaa1d0a106c7490afe1e0c255836306d2085a094c20d025108a60fe934a844b0894114832c856b159c3c083ec806303442238c0f0ac20bf46118afb01a20c042cc8359033a2a7c05782b5183e099c6a28d471d36033419b820b054a40c40188536856b303c18080d10ac22bec17e8c230b32067454f854d015e1a7c24282b516f2033433b864d1d550ad615a80d306b2082c131909b20d619f43cc87a5253e04140a5817a8b332bec5d88f5d0f6e1e740ce8a9f015e0e342358c0285fb2bec068830106ba067454f82fd20a22ec217ec0af01ae0bf47789291183d0bf606b87990f36399c3cf82fd0fdd164e3a590808b1f1d2c1b14129825220aa2b9c12910510836094877482670834099417d866e05f22b0c19b01a10e3604293b08707021499442b58f4e3af2132c3930a320e0a05cc2650171) (ReplayFast.packedGroup 6 0x123415a82c2814b066457a403380d6015c01c87590066141c0528143050d00ce1a987591f1200cc6138287833216d2035c0570072050402e8141002a01ac28380a502360aa2052c565014a290c0198a3704120424264843308f2034c143406b86a615943ac85871f1220cc01986810f3e2dc48d58a9680af00e498d806b05ce291c02b82d485cf01ac01c82e70a0e050c0cc808b15d10b9e2cf939085ab309c161c19915ed01ae98d801500720b542b282c305ce0bac0358a9885d7005406680ad23ce141c0458b2d012a10b2173c06b16e50b5e7b88b5885ab00540668a4716ea2a6c02b91ab015a1e7c75488330a2617242c542c380d62912154d389182d07a60a0805c822f4e24763405da712306a02bc50701162ffa01cd389007212042418a4f0072120c23d9389011628f201cd3890a92017408b81e9055202c45dc864d00ae2e8c0a08bbd007e20dc3be8575075e00e435442a9822e09669c48a2083d3045c00a938916ad045e02e93890a92045c0f482b50282093c6158b050f12095e0cc8aaa849f050400a8b8483d3045c0a08a5283ab06644fd4117802a15242b28109149e0ad45818b8123ca0664553405da71201740a08bbd2712005402e8a21007e20dc3ce8b5724562c4a02ed3890282075402e808b0183141c606405d8a924e240a081d500ba0ad400a856506a600fc4188833106e40bc3cf879d0182045c0cc82591f25045e0f485490542045a0f4cccb0fdd045e2838a6c80bb045c045805c822f00542a4856506a61624720883110661c0c817879f0182135c12b811683ab050400a93890a92162c41988370f3e1e740ea824f03d2066406681b9170a3aa428982a083d315241a98e81033215249c887030af21604253850d09ee47e418f81e90b5a3b72150d1ab01620e34548424f8282152452993910e06066400a825f049e0be437e93a684bf162c419879f04ad07562c588370f3a20c48178141002a4e242a481d5056a2c142b283530182096456341d5a71205042c58831206627f4529835313f6428c51a82f703a90966058838d15d9095e91b89ec849f27841618a0a847702c452a42298a0e2bba10cc54923f62fe2107d1fb173507561948e8b03a908361618b9083cf1934563407d8e8e065c213855702de0b1c1da83b7021601f20ead02f206615d48e18f5903aa48a20edc5650b1220c4819857523863db47ac81d58a7611720dec9eb246e284201cc67d007106e620989ef016628520dac2632609005e2858016832f05bc9d94185866217c209dc2a1027505ee0b8820c828f0d5c27a40b7869e02da091c01503650436131934281d30d7c15440bf8aea3a0a05bc12f0891029600a8a0e8117144c2538575075e126c31990f5276e103c1cb83e9045a409a03ec14705d501ee042810280d71434173938480af141c1c685490f361e744088837221500e64199095106d00ce5218a470d02286a00ac58100660054131833706b20ddc10582570702067a00ac01501be00ca00ac033002a0cdc13193ba802b00cc2c0803901e2067c07780e90aea48bc131833706b20ddc10582f9095e015c00a806524e644bc8ab85a70b6213f4338906100c100560198581033e1a64349801480af0d64131820b066e0e443b48235017e06140ed9339038d00e601985750b0248bc131833706b20ddc105909b05921a641ac82f9095e3bbc8ab807a806f48140cf4033807209a42c0803300ae067a019c1d5086615d428684a702de15647de8a49058e0a2c26384cb0066448443f85db096e00dc22886c480af00e4134833706b60ddc17c803904d2075401c817d00721604134833706b60ddc0cc850d00ae025403e806b063e097c396939680d709a419b835b06ee10cc28685790332129c0cb806b0c5e1ccc2f383b30a5a022c39690d5064208ea045c6af0d7648e2035c4330a1a09a40f3817b037a1b1202ec507147d00e601c80578aea10cc12c40418d023e2201cc581245e010401c8575066e4eec0a084a70a1a10cc02b808f21ea2124143805d00d6010c10c8729011501761d7850d066e4eec02e9285094248147de822880af00b4697805680bb144c1d7833705f20dac08681b5016d015e2c0861d09463eca01cc575028200e416a841f0866048c43b404186ea0db42c0922f066e15d402b84a70a1a093c1a483e90e9a10949d9819f00ba025403580410972027a02ed22f0a1a129c127834907d21d3421293b3033e34bc107870d0e361284022822b014a06e402e4057828200e419b82d51b22015c29484f285ab28144ff8a03141215242f6405780ae0b52049c68101250966945825885ab280450289ff1412121c08441e9a09e07a2163c74d26990ade52789fb22ce294a143c3af19f20ebc2ba92a1009a440c2db427794a21204523425780d2031429e41b99092023a09ac3570b250296000857502e247340cb80a5065a04d40dc827e83b715d423285ea807b098c16481db0079043e131820b066e043a11bc1db059107863a385571ce9022e20584b90115029640b8135075a109c05241ab95ee47ec5f6406b80d601bc7bf404d875e220201cc3370b02013401c820b04c62a2a087c3910baa08d2073c6070c6900e6286803880bb128c02e4039a7120cdc01c810f01ce00e40ea81aa806f129c36581e70c1600da0d5c09505f2039c19b80392776)) (q (ReplayFast.packedGroup 6 0x25e0cc8083271215242b185030b0e20d43d18b05025a05941788bdc807b158c2818587106240cc55d803d012d041655d91fb1655025e58a805d157501f6097836c807b47ac069803c80c700cc190848300c606e403e8aa10a0613a4535407d83660fbc419879f271201f2031c3210906152409185630a06161441b88350f3a1e8c0318097151e04bc1b68a6a812f02bc8f693891699018e2a483210246140c24185630b0a20dc3ce88330f3e025c0318a6b0207040c926406384460d5c2a481230a06120c2b18585106a1e8c41b879d106240cc04180630b5e07640698817024e0584081c1130985025e0198581068a120c04182c300c702bc082401980324e2403140778e0e207a031c1990a9200cc0d980e90aca140c2c380770906018c41b879d157248ac5634063833201dc01981b30a9215942818587106240bc7b580e9012e2b94111820b090615242b280330366140c2c388370f3a03a419c816f026a2b6c084825304c60ce410584d103060bdc1ac816f1f7a1be403181028213426c06981d91571040e01e85610659025e01981b300ee025c2a480e915a200cc0d980e902362c0a04bc077090600cc0d985490aca140c2c38831205e3dac074826902fa3ecc24d81cd155d01de01981b30a9203a40ea4019a712006409b85030aca15242c3883300ee120c4f6879f246e284a03bc1370a060064066806500ee025c33b80c983b629ca04bc1370032033428180650a9215942c388370f3a20cc3cf8a7301620a8424d8ea480ef15242b285030b0e20c48178f6b10661e7c16a924d23ca044c2618b6680cb097c509402fa136019408781dd044d00669c48103003212042418a4e803304dc2b285030a92160c418902f1ed6040c00c802f146a2a341118286805f15245fb8109173500662b281370a0615242c18831205e20cc0818337100205c4019813f041a082c131810d026a0bdc13b8019150a0df4078920b04a600bc16480970bbe018c1684019821a098c105833706b605c43b48391021e08d419680190042426c02584b900ee04949ca80c884ef1e7c2b287ef05f61d7c33e837c841b04dc081813f0aca140c2a48583106240bc1068547154d08362b285490b0620cc3cf924d09b6044c261820d02362f6209fc5650a0609dc086813f13d909de2a48a4f02122882081d099020604dc28184830aca15242c38831205e3dac0be8a348207426409b880106b605f496385650a0615242c18831205e3dac13482770a5e0a1c53c8a6106a6020c3af92630482040a143c4db178909de7b585030aca2794346852f144504fe3468a2a826f00cc0d9411d8a922c1402e8bbc81d30d54308405d86a21842021c71b06be05bc19f82f501d209d494082e7027e44a4015813704aa37cc08e8023054e084409d40338282017400a8287008600cc5238c1916ea0664246806b153646ac05687ab0f3a47b459f40338066017414380430332159400a8359019a0dac0a180f1027a09dc8f282ea86db020c177816484ef1594035858910661e7c00a858104ee2d841fb867d26ba14b49008b7286d715e423c861d01e24d441d7851325420eb49db83990d2617020a1d389148901760a18141008601720a1c04302864e2457a414382862002194c1af099d0bae9c48a9885af279c7b88a2685632efc8fb8a88851729647b88ad4812302442c5427785ae29ba127c4f109ce1ce2021c03320a200540218033050e093c23c8481090609dc30e856501e204f40cc92a1146606f433e834f2649093e9c4824f0332010a127c287002a19dc2a480cd0516093c05881db23ca48dc29185650f56135461541db8162076c755424f802a0a1c14580430066093c2f0803f10661e7c00a85490b0229cc5b382d5249a0fdc089867d01e2143437e927b26b90a2e509828b0aca294a145ca4f056227b211fcea5015e29ca11dc4330515040683793ba8087050414382eb0086120424189f880870bac143804301c74e2458240438066005418f85490aca162441b877d0f3a20cc40887d5047e0ca402180b12456193410f8105071a10e408086a90d5a172c040841d01c5010e00a85490aca162441b879d063e0ca42a485650b1220dc3be879d1066204400a8581155a020c0ec810501a6029c11d833906d61aa4356867d0c2e186c9ae8abf083614ec2968513075e10d40c392ff0712010c20a436b8c8a3d340f34329958a48ac55b431fa71227ea175c28705d6120c13b91b70c390bae14382eb064215242b38589106e1df43ce88331022160419480b124560c7c5a54329802a15242b38589064220c481990a316d22c2438d85490b1220dc3ce80150106041426b81b886434e2452942eb90021524175431f8c9a10e408086a90836034c33e935c86270d7c86342eb8b3e3db2173c2f51cf50b567b8923716b90b0e9c48aaa850f037c019410d85e604320fdc1fb24c5076e3268aa6822f0664582407da46e2e1201cc1690f5a46aa019c03300724e243044039807200cc03e8141175901f601c80331436045c2fa801516a21d642b291e5175629ec0cc85b500fa076a08bc0390066045c0f4d31b1759045e01c80330aca045c0a181991595045e01c801500662d4450d8a7b23ca022c5cf4033806600e40f4806b0332050c08b406ba7123d7a02bd1a9183500ce01c805700d600cc0a08c19148e) (ReplayFast.packedGroup 6 0x107c2be817103e6084a076c307006203b4113c56314a6140c8f340ed82e215f41838497041e45042ee80ed044d08b601683bc844f00c418486fd0ac6152c281807723ce4e4451a870305ee1cea10cc57d02e2125c697820f0a81084e5098b6d010a122404a8e54842300645e8420f8d16107c2c7822d03420e6c93a420d838a0fac7b58a9c8403292403141fd82e24cd20fac1d907de2e8c3798a8083e718cc28c86fd0aaa0e4c9448739081e194c32f828883e32a343798be683cf15e429484a708b5076e093911c83b3141c20041d5a51e3d4a0e8c26f0696166a0e6c32f0a9a018418586dc837b45147a386c483773d6c7a387911e363edc8718e2e8373074412285ef040106d60da81b903e607f471141b99f4e07c473041b59f9638ec0fa8f9a8357394476a83cb1c8d060e02883a2827f2b0c09f8ad882c715cc43a86e282c304b494f413f835e2ad209dc1af16490326064925080c302cc9909236805f3a2c06992e680434e0c3d2401d800e468c2ef833b0aa61d1c1ac826304160a946a28061003a067414b8253005e09fc00980210c1d04de22784ee826702bc778858d09b1043e7ac8127064d0436176810f1ee1018e03192030265018e09b81990b0200cc0688503021a00647af8063106a1e8c5f58a4500fa2cf209bc1330b0200cc068810d0032051409b8beb05f23cac1778b3c8267015c098851d0262066401981b30a06043402b8019028a04dc5e88f3917d60bb4795872f057904c609d8057026615fc098413b80320434019858101a23d7c03188330f3e0b5c7af8063106a1e8c281813b177e04bc1b68b1882773d7c03188350f46140c18b8a89025e0db45324133a71204ca09bc12f025a2b7a099c10d003200cc7af8c0f0a06018c419879f051647ec15841318262015a086d28300ad029698d8057a712006402b8c1a80ef140c2b2834f0e0e01dc28f900080d7029c0294057a712015c0358f5e80af015c035c19900d5015e01980190062018c418902f1ed62fac00c8057006600c403188330f3e20c48178a99182e3dc409981c517a204345d5406b8032015c019806b1d8e305c60781070a0640cc418858b091a3d2a035c01900d603a457a406b803200cc60740578032029402b806a814b02948d4806a80ef3dac0978076814b04dc00c806b0a3e02940198019181e140c09683551f061c1c5f59207033200645e88033181e140c57a812d020e29143da87a305fa2cf209bc06b235204dc035819900d60ce401980191822140c57b81ab00ba0bdc9a08bac826f01ac00c8033036603a405241258dfa0032035c06b271204dc4008019024a0d6c2978a9900c620cc3cf813396e646ac5224125826e018c419879f00322a647b88bd0823b04ec1088022821f04540b1400d867a05c41b082f504ea42149a282a725364a6409d81a7001903fe03e8ab881931ee4448876080cb1bf492540638ac60fca00cc0ff003201942bf8063006604c40cc80cd0906160401885630a0642c433b810f019208fc05784a30a323aa2087c48323ca076a084c12f04d903fe00c80650ad20064032927d00ca066400c854900c6048c28184830ac6161441a87a3106e1e7441988110f3e20c440d80650afe0da4967878f06fe1d94381808701fe043c0848a80821f0be40dd809f14d104262a485030906158c2c288350f4620c43f28a8d025e01f41a5809b14bd03fe057924d09b203fc26f8525087210dc3228389256e041658e807d178902d617980b480cb018c00c8581020a01942418019006616040188503024a19dc0848b0303ce404c80c84a30ee2101c20483fb1ffe408c73282c11fd904262a485030906158c2c288330faa20c481992590c220c1417d905117720d8c5ab4065803201942c081058a3a067a04cc535033d019600c90510246152428184830ac6161441a87a30032019455c807d25062b92032c5490a06120c2b18585106240cc92c9283041d018e0878099020a480c0cc801900c6140c2b1931b0a92161c419879f00ca06f2082c10f0132018c90189fb00320cd4082931b02de152428185630b0e20cc3ea835d0e92184417d8299021204741898a1304ea0bcc1098255049104162818125149e01962408064813304140878019006602640cc85490602140c2b18587106240cc0a28133036a2862099c05d13ea04bc17c89f105de3caa04cd2030066006440085490602140c2b18587106a1e8c41887e5146a04bc8788a070e060bbc15f816503ea0be404c8fcc824b4c6c00c410f80324144087411d8a0615248fd8a34821f041400c8033021e0c042a481990a06158c2c3883120660d740a28a1900ba27d44f88765025e12a2087c03300320414180810f0ad22002087c5490a06158c2c388330f3e20c43f288010afe28ac8fb878f13c627944ef8703025e0bb417f41098a9201745104105a5060062031c03306010036099800c807b0c2c14740198066006403181b3007a0c8408281992712152428185630906161441987d5160a184418282fb170a0d8c615410580c60664031803303660ce49c485030a922c1408e91fb04ce4eec5fc4097825a059201ec03300c606cc2818321007a088c90380970332152408240978a92158c2818587106a1e8c03e8b9d00ba0664573403d8332140c01e938904322c1201ec199012e15245a687470079)))) (q (q (q (ReplayFast.packedGroup 6 0x411241bf86764d020ddc171059d06960128b8c80fb0a0403e419382e20ef20c6c1211eb5059e4f9825d14ad04762b3811d0b0d05365e28bd325be2f7201ec03d0435048656d81af157103fe553848d13d9036e00881b2800b001414080db00f9010e04781b2800b018c0028121044e010c52792070de60fac60484450f620762021c121008606cc281800502ee089c89992070de6029c076858b106220dc819879d088a07c41c18a3481db12342438a3c808748140904005844e00145818121044e00144fd848d00862bec281858b106a1e8c90380ff15c9010e00289fb091a47542ae828100fa050402180ed160a2b941fb867d083e15d41f2802d029a173c92d85770045038604a80e0829b15d420f85ea82432004002c28100fa088c0318167000904769b48832800b018c0b8828100fa023c2be81710b1e107c90580f1210e1bf419a82f9229a04745718121029a11dc192821704a64ab4002935924f1048693f818d024249e208ec33506ca05c413a81bf09ca0a9c9a2811c831f0f247fb414d8afa341a070c0e10299063681b927e82f7094c130416785024a7403e4125a2461b2a090c5ab0b4e1c8a049c6a71c1101f603e8503004a0034049812106ae049426141218a0604b41a8805d0a3e3e0c381918f206620c42c587b91122152c031820d09a6160415e8167031e048454680771555059e15b8167091a01dc615409380c60034012807d05f20cd4269858102f609d4049818f033e15748ea827d26920e540ef8d5281274a0c031820d0a06481c036809282f7018c006807d041a05ec0c641218dfa0be419a9133024244e4155831904f20ddc3c992710b4e1c8c39d418f84d214bc18d9253033d06365728077160905ee98d835d0d0e018c2c0819f249e09aa0b3cbf7091a28d2098d1170485049608983510ac6134c02e812d0a3e0e147c182e90e063a3c873907c80fb01f40d941058342354a076d20500d901f6006807d10010296047803281272c0c0498b0480fb0044019406d8a96296a033c48d056901160898384806f469c0524025804a4e245c84025801a01f417c8063060e019c022803700da2ef45408025176220c41f7406d80da019a01bc581006d0116006804480fb018c106804500ce01b417c856717722ef45408355004a152c30888311762162424391b7174501b6031820d05f22ef45108025106207d49028bb0804b40cc2228b9b06ae0092033c063041a2b42022c063041a2b440a0820d176228840fa8831206600662229283173500460b7808e801b0034022801100322e22008c00d008a2e44008800d008a2e3c0338b930aca285c246819914ee36448f28b4e80cf0034022857f00ce2e42022c011001a011402b820d14420664106806d02462ef403b8125173501b60b8858100da140c0f380d080db2a042a5806d10661e7c8f48b5680db162c2c3848d0aca2eea022c0630022059c0e44011a16200340088a171726015c2b2819914ee08645c5850300ee479c5c3817d169d004602b821306b61a1c17c807c801b0034022801100c636445154011808a0034008819900da018a04fc41f031901b60918d9100da20d43d185030afe3a64082406d87de2a12022c0110afe00340cc80450262019c5154045801a00440cc857f0b0204c403685630a06019c022406d831e05040684045950a479c5ae4011801a0044022819900da364402b406d8246015c20f806d0926048c281809f145a1d5c0498a28813f140c5ec848d01da14647d8406d82f61b6c280858b106240bc5ec81c517b901169c48045001a00441358b1d00da0bdc04f4045801a004402b81990b020114396873704d63ed4283850302f603448468193082105ee8c38bcd144a046c5e440e183c6055c0a88eea808b09ac58e8f470089027e0dd8fb703de07ea036cfb7037607e47d740459eb63ebc0f581f71f2a38bc036908280230044134801502e207cc02b40118022469c02b4011801a011417b835b02e20dd402b8b1d013e00440d293110c660252022c00d00ae027c0228b1c813f15f474580e10bb900460d681c1038606ec00880130b560dbc13f809e829b383471e814d1bf9027e00085a9038501160228791012a18cc04f404589423d1c022400d845a0034858806302cf15fc1b4832b0f1e059c388837f0eaa17340bd92b6845b003485881c9866a0da417c9034801b00340e4822780c608362ad92008393066411680310a06095c03182f906b60724106875700830d4c02089ea8393095c03182f906b60724106c07d0d0d0726018850306a61594031835b0b02089c418902f0eba0ffc10687030cfa072408885a1083e15f423992f3092649da116c21300c5089e2c5848d154d07ce333857d045903b6944822f214901f624b841f0afa05c42aa820f0dfa01f48c1865f0ca61af4144873a80fb125c20f857d02e2083c0f9932706f2460a006c05701da084c11f9389042608d401891cf106a1e8c1138a53170a1bf40068bf900fa2d3211ad203046908fe11f938906a6152c01882351f124e443408707170204945fb423fa4060d4c2b2854b046a3e248f38681149d08d62818030842705c4047cd2f005a005e2498017011d03b6183821901da084a116c497083e083c15991410bba01d43634213892e107c2be8171041e45041098667056611341164213892e) (ReplayFast.packedGroup 6 0x2f4a012c00d000a007e00c938917b900460068005271228aa006c00d0006007c13380370032015c05c855d000a0664563833903ce0632006c00d003e006402b801102de00cc281810701d204b43da87a305fa033a006c0110672007c01b800304ce003409c93bb1469007e00c805702de07ac00f80250022006402b816f03324e245818b4905e2020c04781b3020e4d4c04b401f804a006402b816f091a007c9c48043002204e40c8819915c9007e012801900ae05bc04782f72712000c00c80570332123400880050366007c0c88ac7138a2ae409082f103ca3dec40c8f60804b06649c48a4f13f6009450980110032015c0b7841f011e06cc0c88107025a11e407687b3253e42943ea86a300d6281a020d0c1055a4cf2012c0050032015c00f80028023006402b8045002200dc01284890135009601b8019004a146c0014033868e06ca008c0450032004424693891855004600c8011271200965fc811704de0bb400c80570aba11143d990330fc220c40ec858b181a140c1c98123036647c45c2933d02260cbc14840118032015c0b7801100860064281858b106a1e8c0cc8b05025a0bf45a6401180f2000c1ac801900ae134c14f93bd05ee1d3c2d981dd0e32092c16f827b0021007e1a1820b00d20314131823309a2013c0e3401185c60d7c3e2817a801b000c347816f060200cc2ba929701de01f2001c00302e200640088057001a00dc0124011800601040b88019003e159402b805d0022023c0068123175e29f412e8b52801b000c02e8041001a0c5c9c48a808023000c02e801900ae010400681710022278a020c0410032015c001800d02e215f40cc8091092e00dc2c78555011e077c01891410bba0c5c28180d300ce06841d88a91091201ea048c01900ae000c0b8808f0122140c0d940918082027c0018199003e15942c3858b0a961234048409f8006066400f800d106220cc817879f038a47dc048d389154d019e06a809f073a019a03ec5dd092e157420f85410b9e0ed42a280bb095a0412036d3891521010600c8057000605c408480030332010401b800d062e27b2020c01900ae007c001800d02e206640848757062e140c0204067805a064a02ec1990005007e00181990032015c006817127122aac18b808f1845004618b8108800720040b780630086004400f805d00c6080403e84d3234e2b6c56389c500062ae202ec01f13f6006402b84fb0021007e400801f002205bc02e8a2100ce01b40318119174612240c8406d80322ef202ec16f00ce0d4400f8567002201b4002809107da035c3db87b520661f743d1877b1062100c05292df00c60464281805d025a147c26e8b6d1796082417e8130814b0064031809b82323032048c06d000a134c1a8801f0ace05ac0088a2b00c6046451c80910e8a4b7c34b805d025a06443da851f21ee4a7c23c877b142628d4381867d09ba0bdc1ab832f04120e9423880d32665024600c8a5280db08040084067814a06ca00fc063234e004600f801127122c0a008c067003e018c04d809101b600c4568811b002201b206dc0910aca026c09180630aaa019c00f80db01c6059c55e40e3a12206a206dc09b00f1024604d812300c6019c00f801915fa2b24008848d003229742a58091002e08a204dc067003e036c04d938915a1036e00f801901c5026e24681c511221fc48c24067863e007e002801f00ce4e245dc40678b02067c033807981b6018a033c09b091a064400f801927122ef200fc09b00c6019c96e80790a96007c9c4803100222a9a00fc06301360fb403392dd00f2152c819883125be100c1f585032712007c5538c09047a0bdc5c08357065e149a03cc09b07da1ee4448806722ba19f406b8f730e06018c61382b509fe11e42819389006215d4047859d00f205d4079406781360fb481988310f661f54031801900ce2f6c0b0854b15520764605823d013e0b645c18645014e0cbc87441618032309c15a84891816005c2818c2080cf026c1f690331062018c033848d0a96461406d80191542076400b8a92813709640318581013648bc084c08f0601026e0229389149e1a040b04045864200668288019052a018a00cc063003205c401280190afe0664006931b0a060c5c54080ff259e1e3c2c58a8d0e0620c413782ed069604bc81e4025811e00c200cc07d2636006401281410062140c5158adb003f0fb48198831003e2f6200cc0632636026c00a8031062e140c02280191606296c55c848d00d20bc4041858b0226422200cc5030ac604b400c87b520661e8c41882fd019e161a022c01500620c5c281856313f628844f68a07025a0d4403482f10089026e0a080310a060d740f7809b091a162c41890330fca0064568857b25061d9c5728703021100661f6801883df4c6c5c08bb9160614cc52741eb8a06010a0cbc1970365025e281809680a706bc029821b0c8a0c2c14993a0823318cc24f82650726146408c840f00de02ec85284232659028e3a28f688007469c0188503035e020c0f580a3012a4b8424f800283d706bc17880831ec2384c40c92e10005079e8798f55030d05fe814817e8137050418089fb14420d44096918f0f6a15ec94187e70f1e28d4381809a83c729cc54281af14d100be819902f08423af4017915c83bf125c1074061866601820c9c57d03250726242846e8387)) (q (ReplayFast.packedGroup 6 0x13607180d50e8e11d201ec191007a011634f801a807b05c401e841f008a0784090404580c6469c074929d066604540bc87ab0fae469c0988209043606bc05d403d86660084031811d01da04540bc87ab0f521f5c3f18053012d00860c88021003500e605780b100f50086031802100674e240744021821a15340458039004203fc07185c3017500862148191019a0cc43f787ab0f3a1e942a680af02d242c4019838d02fe034c010803d093601349508e970d66462201ec04f00ae01140828209014500861988267239231bc02b8105069e0082019c4790066482c0df82670d1e04949aa403383220cc43f787a90f4604541ad803301a603e440b812702be0bb417880bc806742c40c8833b006500e60c8808b021a15340578115066204f48e6876b01a600e419d817f006711fc23c87ef0f4a1f6c2a680af0066020c062809f018602441a98209048e00f41d7867d0c8a387c825403986621fbc3d287db0f5615340578115027e04c4077806701c60d4c104803d21da00cc43d803900c2090c32485f9010210ac1398271013a06c2045c17d258e0644134909901fe04c4045806b012a02ec9608b76821b046c84c833b08520644031818900f603340588079278a0bc40d78f4903ad03be3a28066804305a4176826f00423dc2021c14515d6010a075c0e1078e395a070c09301360f741e28e4a81370f841ef818e812706ac76a83e3079a3fc203ed389149d01ee9c48a7280f3026c0cc80c0805f00bc133816c80c7480c008403d86660604110402f807a04e40178063263609aa03acf1b228a3d1c3c881b4807b09a403a402f805e191401e8f4d026100f6062813b033e00340d2832f035e066403d80ad022a0bc40bc87ab0f521f5c3f1803c805f0314049807904d204ec09c800d034a06bc197802f033201ec0568115265e087a017c135012601e41348139018a04ec00681a5035e0dd41b98131234e4f1403e82311f1a02c408686bf043e00bc3e940938d3e01d600d813a80e3067453d40498a2e1062021c043012605740ad8df48087380479481591dc9008e6a2837501de010c0b98315064605d401186fd2689010e1268173064605c41ac804306ea0b7416f8071277d010e917837504a2099c1268263034205c40b9933108d602540218ce518b605446ac4043812a05c40b99331008605bc06980eb01c201440249069026613ac0d48459034e0b9403a8d9e8353150c29c846d0b2e0fc2099ca63162e28040998b2c81c305c40b9933101c1010e0b88043164e2adc176831c834f1a946d541a18a8605bc29c853102e2068404a819f093248d41d341a186ea30e47a38c3a83273adc1ba8eb483234e24047418d84de04549cc417b8b762e5a001c00306cd05b600186408037000c00d416780064eba0b0c00325450536001904c827f000c4e1413b8006287a09cc00316a904d60018ace8263000c5da41238006123a090c003184904760018c128237000c55141198006269208bc003148104360018b988213000c5e1410580062f8a07fc00317e503de0018af081e7000c56c40f180062d6a076c003179d03a60018bd481cb000c5eb40e380062df206dc003158503560018b6e819f000c58d40c580062c42061c003160d03060018ab4817b000c59240bb80062d1205cc0031529029600189e8813f000c5a3409b8006299a04bc003167102460018b30811f000c526407d80062e9a03dc00314fd01e60018bb280ef000c57f406b80063012034c0031829019e0018c2880c7000c5db405d80062dfa02bc003180d013e0018ba0808b000c5b54043a7122f62020c33307cd00fe25f91b4806f006415d40338a9a02bc16d40258e961d34015401f88c6138200cc2c70475005e001813e802b15c42a24011800613b2006c00301ed0016001813b16c9000e00280030032003402b929d0021003600b800d00061604019854b003e15949c48bd914560844246825d16ba048c00a916900ee009456d401f802e007a019c017001a4e24542402581e205c41bd82c9037601145e24017806e00949c4803300c61594001803f0a0600c406f854b23ee1e7c4198589091a005c2838c08807f140c2838031002e28f201bc0632712009400685030a0e00c400b8a9080674e2401280630032030428180170061009601b8565006600dc9c48025001a000c4f68a8d00ee048c0188a73065e00fc2c580df01fd00fe006850d05da09bc1a7801900ae15944188833106a40cc81787e10f4611143ae804114b61c0c03681db1df500de9c480250086152c001801917f204348fd812724162c12012c0370a9600949c48037007e000a012c565004900fe198854b00320c5c08a8031023a04f45824037a712010c006801900ae0bdc01b8a6903c6271478c403785ee0064006805700060d7c2c08123002a082c1318337006e00fc917866d0cb6011409a81a7036e05b4171404584160cdc09a81dd0b9a00da021c00d00322aaa01bc769006d00fe001820b001a27b452d906b106200fc2c58403153203fc1018a90806f067c0b8835f04160cdc1c8832d018602f413d80e5046e008a019c54b004b171c2c34011900200360cc800d000a0094008803715b50096008800d000a006402b816f00060ce401b8267068e4eec0a64011801a001400c805702de0044012938917b22b6c2468191011e) (ReplayFast.packedGroup 6 0x1644057842f25c63b4c6f88405008e41ec538405384ce09a4020817703320674017837500c6014c06b8061018603c4041931b05e201742b68f5d0b221edc3ce87d101fa08140ff84310c2e072c03a8a7125c23b2a030c19d005e09a40bb819900c60dd402980d70082099c058806121e607043c88f551e1e378473681571ce5018602080b1033a00bc13481770332018c1ba805301ae099c030938900d239bc9708de3010602ea034c21510d6052475681571bd9018675b82151cfd014e03d806100f2014c041936d1cfe052470940418896010413480d5012e04641048083263601a43a283530172066407b816b01ae3d7403187b30f6e03b43ea876d0f3a1f443ee82f1035e0cbc10e827104e603f40dc820503fe43b42e280ab0152073c06340b981aa009c05c807186661f6400f404184ce00bc038826703d209a41338b51015a00bc587819b159601043d287ab20661e7408391ed0b722e92020c2671756469c13380d1246e0104901922281a3469c134826716a213649018b4e818f1a0c09440098a9e0022060c3bb024502f61dd838e816f0eec1d5400187b2000205ac3db000102ce1eb8000815f11fc00040a589160002051c3d5000102861e98000813b0f7c000409b8a0a0002049c3cf000102461e68000811f0f2c000408d87920002045c3c7000102261e28000810b0f0c000406f87820002036c3bf000101ae1f1800080cb0f84000405f87ba0002026c05f00990096012828c80af176c0c14055805219ea025c3d1000101268c48030808701949b9403f810a0002019c47d0001008e037844f007a0ee200fc00d0065007604480008033105c02b800180aa066c9c4800117960064035806d00aa3dc42a6844717f9000600e920300aa28f400f8bfd05e609d419a8001011600fc1534001803a480c51e838704ea0d5c00c806b00da0004011811300822db40e1809505a62cd2000c001009608ac06381750142051a011c01d066a0bcc13a8df3011e480c1c38a3d00d601b40ca8c0d004602b45b6826304d22e8c96e8c088047023c00e9203181a0d548878001035a0e1c179827506ae01ac036816900462db41998c85028e081c10d81d50fa5008e64281c2803f0064035810300d9007602a801f00d601b400c801d0226480c02a80230a1228f492691b517f9008e02a854f066a1bf417c85170e861cf4301872304f21b6415391b50545007600e8054803f0be4024401d8a9e1bf417c84c30a2e0aec04a80428033015400c801d0336007c569401d803a015404680190f4a40bc819801f179a3d649148107024e1c0c1938bc6803f01541a0801d80aa00643d29033003a008c04980550f4a40cc00e80230a2e1bf417c873d0e861d5417c819b066a17a44fb80951562020c00f827502fa49fa00fc4d323a2007a00ec01d0121024e0cd8ad28123024402a401d8f4a40cc01881410126007495f8c0c8127015428882f70e361d0439e85d901260e1c14e81110c0e4a2c133863481271c6c0a0805500321e94819810f179900663d2903300aa00649c480930062008e92881070045024e02a819b011f4e245764023803a0b8401140198032007402a806b00da1ea43f18141030a1b84003808f0123066c576408f8f521f8c035806d06620634176811504de1e8c3d287e5206604ac1a692bf0572057c0f68b3680330154047851105ee1c6c3a0873d0bb20d5c07385110e361cf416f83230a9e0062047c44b00a901ae0ce8055a71201aa011d3891819007e00e814505de380200eca2f020a2f9c0468be9011e2a1c0cd8add003a2d7c00f8be5234e2f7c06692370f4a40cc24e8f5d1d7a2e5406982670d1e0b34365805504b5007e00e8b5f145e04145f3808d17d2066c56e8091003e1f7c5ca401f820a46d427f91a30cae02345f48add0ada001c2a987470126486c18180d300460e94233801f1d7a12945f08aeb0b45024e34c810a81230414517801d16be023c5438be70ae21a7c8d180070bbe2f7c33a854d090a1e2431c84250c7a21ec5ca80d306b2130200ec10517ce02345f4819b15ba15b40478a87145e3dd46c88be517be00740e48b94811f06740824045808a0042045c335016902060be816c809f038c08d811d017606bc0e64005800a0422013c039009e0352008c02702da4e2407f80772162023c0b6801101d209bc0cc811b066204540b4806701de0d3c040813101160c348168179249a029c056811d0622038a045c16d002203a40478081026200bc82e408180ce0d3c07782ed04de066408d8331022a05b404080e304d20cdc0458207012205e43d287e5016e006c068409181c6029c0578239029a0472045c33104de03bc033834f0102038c0b4830d03a240b40d68179249a029c953811c810305a40568209271901ee06d819900f5018602780b1033203da013c16d2712018407f808f001a03a4176802701a2037c07f812b069a023c00680e904de0bb495f87b50fce058415c4061a636019a02bc09301c2026c0758e4880a703cc17880c0802b154420f8014809f013c08b80b30149013e05880ad017101362fc9180807b153c73a4021804200f40aa815b1dd500f62558f0680433f2477f814f1e55006e0cc801b023600840fe80b8803700840c8803d0426047484c801a807b00840c8857902e200f4056804c807b00842bc8171007a))) (q (q (ReplayFast.packedGroup 6 0x252027c01f1e71009e04a8ceb19da3ce4706800100d63cbc79d8027005d001e0038030809b1cdc055404980f60512023d389140d00f624d8083018100ee01d8ffb00de3f5a01dc06d010e3f9a007cf3501423cea005c5d702f618d4052800a800b003c0028037801e399400f8fff01224062013c07500ad003e732800f004e000400f9018804f399400780a32025003e6e98071004e003c055807700360362007c071001e009e6e18d770bb60a6a007c071001e3fb40138dd3014e41d422c8457110a00342598085006d009e6e9844f0079003e7f68083001e01c46e98027007a374c00680812016151404e84b12029009e83a800f00e2118c2308027110a003480584b3013a405425d84bd006f3e1c76f901f1f4e4084784804d207200ea013c52d001e01c40138dd3006e013c805403780ae00da007c0711ba6390c73085db008e0e8c02b8081001e00dc441404798b2374c02e841f002a12c402380491cb101c60388e64814f020c22784b4810b020c22784b680e30194038801d0152009c442808520ea12f404084bb0962007c780814b00ca01ac1d28dd31b463e7c7bd9011014e119c01d860b1db21ef4807883f075102166e98084815301ac80c4085803e368c00d407180ca185c054801f1fb9006e2588014802739ac00980b5200e006c04080ba8027004c0428070816b004c22780b51b7636f401e40b588b2007401f86050602221497e845701363e8c79b901b1db60904096812f03a501c604d803f013a00040a983011fbe35fc6be8f2d00e21152042c0132396176c02b800f0536020444180b9010a056404e8cc108aa3c0a042c08118c200da009c013013602bc0d940138026025472e40139ff2007404280b5011a3f947e390072396176c7628057002602bc07a8ea71e0a406c0a58f3722461f147d180dd1db502d604281571fca015c782406780ce02d472680891ca902d604e80911fe9019e8048e5f011a3fea02cc05900ce405c05a8fe6818701c409b406f81663ff2036c06f00da405a043c08f1fd5018e2ec80870e79000e03180028047008c00140098012000a034c069000501860308002808f011c001403d807a000a00ac0150005030622080028177110c00140b9864e000a05bc2e5000502c62358002815f0b2c0014007800e000a055d1b5000502968218002813f15bc00140998a2a000a041c571000502062a7800280f7066c0014079893a000a03bc495000501c62ca800280bb1544001404f813a4052022c5f7009d00e624c800280674aac2de815d07f100be21e802f25f63832017c15902a63baa013c5090005007e2cb8002803702940198142802f145c0014011833a000e0018190801b220c00791ca800b3994809808d1ffd000e02280030036007a001c00303120042001c16d271200c498d8077001a00bc00f80030cfa009c7ad8017000a032402e402782da01dc006802f092245148798f4700e23a6c3668497004d000e0b68077001a00bc0de80030072005c7ad400382da00bc00f86cb0c6600fc0018145012a37fa00fc16d005e0402008c16d0d3e00441579389003d01de0408044803f01dc00f80fe80e3067404193890175013e02780b6806700cc055406780d600047f5405980b2397a031c2f70a2e066c37e84c300f60e5405c8719069211ac31a4039893a064424b8039271212740c8849b007e01c403c8063263611e404c80b10ada019a04cc0c5034a0ca409c407980e212740c4809900f204c204cc49d013101e624e819101ae062498d849b012a11e403c809f019615ac1348191007e30fc6f7819f08a6065a03cc49d0322126c23c856d016101c624e8189033e099c19c93bb06724d0424e931b02ce06440c4849b05d2037c0d98003231e1ed43d18078803f4e240cc82f700c601c405d80e90322007c04182f126ee389a03ac43b096d017602e809f035e039200fc01f00e9029605280af055102e628b8742816300fc2c84029805242ba056c457203902ae15480af00f902a60548fe300d63fa2054c0b500024052053d0031fe64dc47994097a02e0194804407f80fe3f9c80480a31cbd01fe03f8fe1013a391203fc04b0002395203dc2f50dfa4ea200fc115003d01e604d803f02c901d6022811b277a01c6020816c80d3014c03480910126405a034ce4d1fea3ff42cb806b1ff501863a182bb00ae01fa02cce6301663912029ce5f1cc6023c726404981360122022c0450321011e2b788768047011c1d185a70045013e85f80c08083010422581908083112c017c2690072469c07180bb005e020c02081990aba0ce403b80d700c6079c07482f1035e0cbc02780a7030e0dd40c9811f1086384a027c0fd0efe4aba020c11b015a01c201cc26900a600e40319389017603a4178804e8073066c02c849d00b209a4020805300720334752846b015d01660cf8053808209a40cc819d005e018c029801701ae01649c480610f6e1e7405d808305e203f405880f080c30d440318f5d231e06cc0a080bb05e2039202cc19d00c609a40cc8053002e06b41338041005e0dd40308069042a4b8498d8de70106030c067809f04120cbc7ae80590f6602ec14282830abe462432290c280d3035c1a8816b00c639cc646886b02923abc6f8814b0106062c06180cf061e1eca030c02f01ae09a413380b10186020c98d805d0ada) (ReplayFast.packedGroup 4 0x1b440b14015803a011a007c0b10003025400b8001001b019c03f800d001e0054806809d1cc50056035805f1ca9003e033807f001a025c72f400d816e02ac006400798ca01ac6e54001801e01640168001005e131402880150136054c003805318ca027c061910c802b016403c8e5f202e024c01f8ffb00fa30c401b86a10159003e0078e5f003a00fc023400f801e027c019872d2219003e04d80070e6600ca000c00f1e6a01dc0078f350072003c79a804f00023cec0078f3519d633b4059808f00d63cbc79880231c1900060078f350002102c0418027001e007c79a4001801e3cd400f800f1e6a00e47068ceb19da3ce400080911e5e3cc40068081017d003e02b800f1e5e33ac6768025002a3cc4044801b1e7100560158025001e3cbc6758ced1a6a383404e8014805700940078f2f1e7601940458e0d220a3cc2012c0990155003e007804b002b005c79c400f80ae0174214800f071211e46758ced00de383401a806d07ea3cc40228f3d0c02020c06c841f002a175c8c6802b004a1b547a08f3f0bf6174475c91190179011602d80570852003c2fb80451d7203ec4018f251cf2412416285211e3901be02b800f081a02aa007c4790162003a036cf390162012a02bc4790162015c70680650146023479d8f2f1e6202dc00640578162)) (q (ReplayFast.packedGroup 3 0x1814057400380f6000c00580170022001c019400b802e0082001c003002e02c4014838a8007004402a83870082000a003c083018202549af840b0085001601e80128003001400380170002025400c4001802e0014003800b007601cc000400b802e0014003847900d1001e17b800700f605140004007812a005c0068005002e025402c802d0002093c05380071b7d001600a8013000a0254399872d002e02ac005803f274200b40008e5f18ca026c018808108aa02ba00ac095002e0032009c017012a01e40064005812a1ccc396801700020034891807900fa01340098143001600540028e251cd2192c32381a30bfa) (ReplayFast.packedGroup 1 0x301620002001c00f0106030401c8017015601ec04080030022012487f84a700c2002437e939e8007005c001871b0e82018c00280b10c6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28017 : (runProg 6 (evenMask 217) (s28017,get4 s28017 0) p28017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h62 h64 h72 h76 h80 h84 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7797,(R u1 Z3 1)⟩,⟨(R Z1011 u24 24),(R (R Z4789 u72 72) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1858,Z5775,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6768,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3866,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1307,(R Z5113 u62 62),Z1307,Z1307⟩,⟨Z2044,Z6084,Z2044,Z2044⟩,⟨Z2796,Z6949,Z2796,Z2796⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4203,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),Z5306,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,Z6392,Z2247,Z2247⟩,⟨(R u106 Z2991 106),Z7267,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z696,Z4476,Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5504 u62 62),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R (R Z6565 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3341,Z7548,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,Z7834,(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),(R (R Z4824 u62 62) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),Z5859,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,Z6812,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z226 65),(R Z3996 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,Z5182,Z1350,Z1350⟩,⟨Z2073,Z6180,Z2073,Z2073⟩,⟨Z2841,Z7010,Z2841,Z2841⟩⟩,⟨⟨(R u106 Z504 106),Z4251,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1493 93),(R Z5353 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z6440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3044,(R Z7332 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4588,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1758 106),Z5546,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2500 49),Z6608,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3399,(R (R Z7611 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z4871 u72 72),Z1167,Z1167⟩,⟨Z1963,Z5986,Z1963,Z1963⟩,⟨(R u113 Z2720 113),Z6841,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z291,(R Z4048 u72 72),Z291,Z291⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨(R u106 Z2179 106),Z6226,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2885,Z7091,Z2885,Z2885⟩⟩,⟨⟨(R Z559 u76 76),(R Z4312 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5406 u62 62) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),(R Z6484 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7397 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4691,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1821,Z5592,Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3491,(R (R Z7704 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,(R Z5076 u84 84),Z1200,Z1200⟩,⟨(R u103 Z2015 103),Z6022,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2773,Z6869,Z2773,Z2773⟩⟩,⟨⟨(R Z325 u39 39),Z4168,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1409,Z5252,Z1409,Z1409⟩,⟨Z2217,Z6272,Z2217,Z2217⟩,⟨Z2946,Z7174,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4414 u62 62),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5445,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,(R (R Z6530 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3237,Z7515,Z3237,Z3237⟩⟩,⟨⟨(R Z983 u84 84),(R Z4753 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6713,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,(R (R Z7747 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R (R Z7802 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1862,(R Z5784 u62 62),Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6772,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1322,Z5129,Z1322,Z1322⟩,⟨Z2048,Z6120,Z2048,Z2048⟩,⟨(R u103 Z2816 103),Z6955,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4216,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),(R Z5326 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u106 Z2269 106),(R Z6404 u24 24),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3023 u60 60),Z7278,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨(R (R Z2459 u16 16) u64 64),Z6569,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3366,Z7554,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R Z4834 u72 72),Z1132,Z1132⟩,⟨Z1924,(R Z5868 u62 62),Z1924,Z1924⟩,⟨(R u124 Z2659 124),(R Z6821 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z250,(R Z4012 u72 72),Z250,Z250⟩,⟨Z1356,Z5189,Z1356,Z1356⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6190,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4260 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1497 93),(R (R Z5361 u62 62) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),(R Z6450 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3082 124),Z7346,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4605,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),Z5555,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R (R Z7622 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1173 u24 24),(R Z4890 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,Z5994,Z1974,Z1974⟩,⟨Z2744,Z6849,Z2744,Z2744⟩⟩,⟨⟨(R Z295 u72 72),(R Z4126 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1391,Z5221,Z1391,Z1391⟩,⟨(R u106 Z2184 106),Z6244,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2890 u128 128),(R Z7095 u24 24),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4352,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,(R (R Z5413 u62 62) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6496,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7492,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z934,(R Z4704 u62 62),Z934,Z934⟩,⟨Z1825,Z5613,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R (R Z7717 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1242 96),(R (R Z5086 u62 62) u84 84),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u103 Z2022 103),Z6032,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2777,(R (R Z6882 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z342 103),Z4176,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1413,Z5268,Z1413,Z1413⟩,⟨Z2225,Z6286,Z2225,Z2225⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),Z7181,(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4422,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1595 93),Z5453,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),Z6536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3261 u128 128),Z7524,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z988,(R Z4763 u72 72),Z988,Z988⟩,⟨Z1846,Z5671,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,Z7754,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7809,(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R Z4809 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z5806,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z6794 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3885,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1330,(R Z5155 u62 62),Z1330,Z1330⟩,⟨(R Z2053 u39 39),Z6144,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2827 103),(R Z6959 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,Z4231,Z455,Z455⟩,⟨(R u93 Z1485 93),(R Z5335 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2274 124),Z6416,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3030 124),Z7310,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4512,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1736 u42 42),(R Z5519 u62 62),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u80 Z2470 80),Z6578,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3382,(R Z7570 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,(R Z4843 u72 72),Z1140,Z1140⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨(R u124 Z2668 124),Z6829,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z263,(R Z4028 u72 72),Z263,Z263⟩,⟨Z1368,(R Z5198 u84 84),Z1368,Z1368⟩,⟨(R u106 Z2164 106),Z6204,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2869,Z7054,Z2869,Z2869⟩⟩,⟨⟨Z531,(R Z4274 u84 84),Z531,Z531⟩,⟨(R u29 Z1506 29),(R Z5377 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R Z6460 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),(R (R Z7369 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z900,(R Z4616 u62 62),Z900,Z900⟩,⟨(R u103 Z1797 103),(R Z5575 u62 62),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2511 113),Z6632,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,(R Z7660 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,(R Z4900 u72 72),Z1184,Z1184⟩,⟨(R u103 Z2006 103),Z6002,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2762,Z6857,Z2762,Z2762⟩⟩,⟨⟨(R Z299 u72 72),Z4142,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1400,(R Z5233 u62 62),Z1400,Z1400⟩,⟨(R u106 Z2188 106),Z6252,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u49 Z2895 49),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z573 12),Z4370,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1567 29),Z5422,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6508,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),(R Z7501 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z943,(R Z4715 u62 62),Z943,Z943⟩,⟨Z1829,(R Z5623 u62 62),Z1829,Z1829⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3512,(R (R Z7729 u64 64) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1260 29),Z5097,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2026 103),(R Z6056 u24 24),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2781,(R Z6889 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z346 103),Z4188,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u12 Z1427 12),Z5280,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2235,(R Z6356 u24 24),Z2235,Z2235⟩,⟨(R u106 Z2978 106),Z7208,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4446,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5477,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6544,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3319,(R (R Z7530 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z997,(R (R Z4768 u72 72) u84 84),Z997,Z997⟩,⟨Z1850,(R Z5696 u62 62),Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z6737,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,Z7770,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R (R Z7826 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1114,(R Z4814 u72 72),Z1114,Z1114⟩,⟨Z1870,Z5813,Z1870,Z1870⟩,⟨Z2638,Z6801,Z2638,Z2638⟩⟩,⟨⟨Z194,(R Z3983 u72 72),Z194,Z194⟩,⟨Z1341,(R Z5163 u62 62),Z1341,Z1341⟩,⟨(R u103 Z2061 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2832 103),(R Z6975 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u106 Z492 106),Z4240,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1489 93),(R Z5343 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6426,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3034 124),Z7315,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4576,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u106 Z1753 106),Z5527,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2482 u128 128),(R (R Z6598 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3392,Z7582,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R Z4862 u72 72),Z1145,Z1145⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6833,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,(R (R Z4042 u62 62) u72 72),Z281,Z281⟩,⟨Z1381,(R (R Z5206 u62 62) u84 84),Z1381,Z1381⟩,⟨(R u106 Z2175 106),Z6212,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2876,Z7085,Z2876,Z2876⟩⟩,⟨⟨Z555,(R Z4294 u84 84),Z555,Z555⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5385 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2321 109),(R Z6470 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7382 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨Z1815,(R Z5582 u62 62),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6644,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,Z5064,Z1196,Z1196⟩,⟨(R u103 Z2010 103),Z6012,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2769,Z6864,Z2769,Z2769⟩⟩,⟨⟨Z314,Z4152,Z314,Z314⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨Z2199,Z6264,Z2199,Z2199⟩,⟨(R u113 Z2933 113),Z7147,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4400,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5434,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6518,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3211,(R Z7506 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z962,(R Z4730 u62 62),Z962,Z962⟩,⟨Z1833,(R Z5648 u62 62),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3533,Z7741,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3853,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),Z5103,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z6072,Z2030,Z2030⟩,⟨Z2785,(R (R Z6931 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5298,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2239,Z6364,Z2239,Z2239⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z7227 u24 24),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4463 u62 62),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5497 u62 62),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,(R (R Z7538 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z1004,(R Z4780 u72 72),Z1004,Z1004⟩,⟨Z1854,(R Z5707 u62 62),Z1854,Z1854⟩,⟨(R u49 Z2588 49),Z6753,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3635,Z7780,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7798,(R u1 Z4 1)⟩,⟨(R Z1014 u24 24),(R (R Z4790 u72 72) u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1859,(R Z5777 u62 62),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6769,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z158 12),Z3868,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨Z2045,Z6096,Z2045,Z2045⟩,⟨Z2802,Z6950,Z2802,Z2802⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4206,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R Z5308 u62 62),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),(R (R Z6398 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z7270,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z708 80),Z4480,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5505,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z6566 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3351,Z7550,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R (R Z7836 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),(R Z4826 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5862 u62 62),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2652 u60 60),Z6813,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3998 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,(R Z5185 u62 62),Z1353,Z1353⟩,⟨(R Z2082 u72 72),Z6182,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2843,Z7011,Z2843,Z2843⟩⟩,⟨⟨(R u106 Z505 106),Z4252,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1494 93),(R Z5357 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),Z6444,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,(R Z7335 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R Z5549 u62 62),Z1761,Z1761⟩,⟨(R u49 Z2502 49),Z6612,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3434,Z7616,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1169 u24 24),(R Z4872 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨Z2731,Z6843,Z2731,Z2731⟩⟩,⟨⟨Z292,Z4122,Z292,Z292⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨(R u106 Z2180 106),(R (R Z6232 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2887 u128 128),Z7092,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4320,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),(R Z5407 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R Z6488 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7489 u24 24),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4701 u62 62),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨Z2522,Z6656,Z2522,Z2522⟩,⟨Z3493,Z7705,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1229 96),(R Z5078 u84 84),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u103 Z2016 103),Z6024,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,(R (R Z6873 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z326 u39 39),Z4171,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1410,Z5253,Z1410,Z1410⟩,⟨Z2220,Z6276,Z2220,Z2220⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),(R Z7176 u24 24),(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4415 u62 62),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1592 93),Z5448,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),Z7516,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4754 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1838,Z5667,Z1838,Z1838⟩,⟨(R u113 Z2555 113),Z6717,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z7749,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7803,(R u1 Z14 1)⟩,⟨(R u93 Z1070 93),(R Z4800 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,Z5785,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6773,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z164,Z3882,Z164,Z164⟩,⟨Z1323,Z5133,Z1323,Z1323⟩,⟨Z2049,(R Z6122 u24 24),Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z6956,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4219,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5328 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2270 106),Z6406,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 Z3026 124),(R (R Z7289 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4506 u62 62),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1733 u42 42),Z5515,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6572,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3373,(R (R Z7556 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R (R Z4836 u62 62) u72 72),Z1133,Z1133⟩,⟨Z1927,(R Z5871 u62 62),Z1927,Z1927⟩,⟨Z2660,(R Z6822 u24 24),Z2660,Z2660⟩⟩,⟨⟨Z259,(R Z4015 u72 72),Z259,Z259⟩,⟨Z1357,(R Z5192 u62 62),Z1357,Z1357⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6192,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4264 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),(R Z5362 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),(R Z6452 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3086 124),(R (R Z7352 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4606,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5557 u62 62),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,(R Z7635 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1175,(R (R Z4892 u62 62) u72 72),Z1175,Z1175⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨Z2746,Z6850,Z2746,Z2746⟩⟩,⟨⟨(R Z296 u72 72),Z4135,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1394,Z5226,Z1394,Z1394⟩,⟨(R u106 Z2185 106),(R Z6246 u24 24),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2891 u128 128),Z7096,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4362 u62 62),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),(R Z5414 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2333 45),Z6500,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7495,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z936,Z4705,Z936,Z936⟩,⟨Z1826,(R Z5615 u62 62),Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,Z7718,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5087 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2023 103),Z6036,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2778,(R (R Z6883 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z343,(R Z4183 u62 62),Z343,Z343⟩,⟨Z1415,Z5271,Z1415,Z1415⟩,⟨Z2229,(R (R Z6290 u64 64) u128 128),Z2229,Z2229⟩,⟨(R u124 Z2973 124),(R (R Z7187 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4430,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5468,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u45 Z2395 45),Z6538,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩,⟨⟨Z991,(R Z4764 u72 72),Z991,Z991⟩,⟨Z1847,(R Z5678 u62 62),Z1847,Z1847⟩,⟨Z2574,Z6732,Z2574,Z2574⟩,⟨Z3591,(R (R Z7758 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7811 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z4811 u62 62) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R Z5809 u62 62),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6795,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3958,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1332,Z5156,Z1332,Z1332⟩,⟨(R u103 Z2057 103),Z6148,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2829 103),Z6963,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,Z4235,Z459,Z459⟩,⟨(R u93 Z1486 93),(R (R Z5338 u62 62) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2276 124),Z6420,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3031 124),Z7311,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4556,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u106 Z1749 106),Z5520,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u80 Z2474 80),Z6580,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3384,(R Z7572 u24 24),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R Z4845 u72 72),Z1142,Z1142⟩,⟨Z1943,Z5964,Z1943,Z1943⟩,⟨(R u124 Z2671 124),Z6830,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z267,(R Z4031 u72 72),Z267,Z267⟩,⟨Z1369,(R Z5202 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2166 106),Z6206,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2870,Z7082,Z2870,Z2870⟩⟩,⟨⟨Z550,(R Z4276 u84 84),Z550,Z550⟩,⟨(R u29 Z1508 29),(R Z5378 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R Z6464 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z7372,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z901,Z4619,Z901,Z901⟩,⟨Z1799,Z5577,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6636,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z4903 u62 62) u72 72),Z1193,Z1193⟩,⟨(R u103 Z2007 103),Z6004,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2763,Z6858,Z2763,Z2763⟩⟩,⟨⟨Z300,Z4143,Z300,Z300⟩,⟨Z1401,Z5237,Z1401,Z1401⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7118,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4374,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1568 29),Z5425,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2358 109),Z6510,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R Z7502 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z957,(R Z4716 u62 62),Z957,Z957⟩,⟨Z1830,(R Z5641 u62 62),Z1830,Z1830⟩,⟨(R u49 Z2531 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3527,(R (R Z7731 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),(R Z5100 u62 62),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2027 103),Z6060,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2782,Z6890,Z2782,Z2782⟩⟩,⟨⟨(R Z347 u72 72),(R Z4190 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u96 Z1440 96),Z5281,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,Z6358,Z2236,Z2236⟩,⟨(R u124 Z2983 124),Z7209,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5479 u62 62),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u109 Z2411 109),Z6546,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩,⟨⟨Z998,(R Z4770 u72 72),Z998,Z998⟩,⟨Z1851,(R Z5700 u62 62),Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,Z7771,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7828,(R u65 Z25 65)⟩,⟨(R Z1116 u24 24),(R Z4817 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,(R Z5816 u62 62),Z1871,Z1871⟩,⟨Z2647,(R (R Z6805 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),(R Z3984 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z5164,Z1344,Z1344⟩,⟨(R u103 Z2062 103),(R (R Z6168 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2833 103),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4246 u62 62),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1490 93),(R Z5347 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2285 124),Z6428,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3035 124),Z7316,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4583 u62 62),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u106 Z1755 106),(R Z5530 u62 62),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2490 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3393,Z7583,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R Z4864 u72 72),Z1146,Z1146⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6834,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,(R (R Z4043 u62 62) u72 72),Z282,Z282⟩,⟨Z1382,(R Z5207 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2176 106),Z6216,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2878,Z7086,Z2878,Z2878⟩⟩,⟨⟨Z556,(R Z4296 u84 84),Z556,Z556⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5386 u84 84),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2322 109),(R Z6472 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7387 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z927,Z4680,Z927,Z927⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6646,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1197,(R Z5071 u62 62),Z1197,Z1197⟩,⟨(R u103 Z2011 103),Z6014,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2770,Z6866,Z2770,Z2770⟩⟩,⟨⟨(R Z322 u39 39),Z4155,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1406,(R Z5245 u62 62),Z1406,Z1406⟩,⟨Z2209,Z6266,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z7156,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z581 12),Z4403,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5438,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2363 109),Z6520,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z979,(R Z4731 u62 62),Z979,Z979⟩,⟨Z1834,Z5649,Z1834,Z1834⟩,⟨(R u113 Z2551 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3536,Z7742,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z5106,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6074,Z2041,Z2041⟩,⟨Z2786,Z6946,Z2786,Z2786⟩⟩,⟨⟨Z366,Z4198,Z366,Z366⟩,⟨(R u29 Z1468 29),(R Z5301 u62 62),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,Z6374,Z2240,Z2240⟩,⟨(R u124 Z2987 124),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4464 u62 62),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5499,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6560,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3333,(R (R Z7545 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z1005,(R (R Z4782 u62 62) u72 72),Z1005,Z1005⟩,⟨Z1855,Z5757,Z1855,Z1855⟩,⟨(R u49 Z2589 49),Z6756,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3637,(R (R Z7781 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7800,(R u1 Z8 1)⟩,⟨(R Z1015 u24 24),(R (R Z4795 u72 72) u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1860,(R Z5781 u62 62),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6770,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3875,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1316,(R Z5125 u62 62),Z1316,Z1316⟩,⟨Z2046,(R (R Z6098 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2809,Z6952,Z2809,Z2809⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4208,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z5312 u62 62),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),(R (R Z6400 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3011,Z7276,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z712 80),Z4490,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5508 u62 62),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6567 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R (R Z7551 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R (R Z7848 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1122,(R Z4828 u72 72),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5864 u62 62),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2653 u60 60),(R (R Z6817 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z244,(R Z4003 u72 72),Z244,Z244⟩,⟨Z1354,Z5186,Z1354,Z1354⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨Z2846,(R (R Z7015 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z506 u76 76),(R Z4254 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5358 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3080 124),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4601,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5553,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6616,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R (R Z7617 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),(R (R Z4874 u62 62) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨Z2734,(R (R Z6847 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z293,Z4123,Z293,Z293⟩,⟨Z1389,Z5218,Z1389,Z1389⟩,⟨(R u106 Z2182 106),Z6238,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2888 u128 128),Z7093,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4332,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5410 u62 62) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7490,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4702 u62 62),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1823,(R Z5596 u62 62),Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z6660,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,(R (R Z7711 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1231,(R Z5079 u84 84),Z1231,Z1231⟩,⟨(R u103 Z2019 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R (R Z6877 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z340,Z4172,Z340,Z340⟩,⟨Z1411,(R Z5256 u62 62),Z1411,Z1411⟩,⟨Z2223,Z6278,Z2223,Z2223⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),Z7177,(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4416 u62 62),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5449,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6533,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3259 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4756 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1840,Z5668,Z1840,Z1840⟩,⟨(R u113 Z2556 113),(R Z6719 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,Z7752,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R (R Z7807 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z4803 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R Z5788 u62 62),Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3883,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1327,(R Z5136 u62 62),Z1327,Z1327⟩,⟨Z2050,Z6127,Z2050,Z2050⟩,⟨(R u103 Z2821 103),Z6957,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),(R Z5330 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6408,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3028 124),(R Z7308 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4507 u62 62),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1734 u42 42),Z5516,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6574,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3375,(R (R Z7560 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z1134,(R Z4837 u72 72),Z1134,Z1134⟩,⟨Z1936,Z5956,Z1936,Z1936⟩,⟨(R u124 Z2662 124),(R Z6823 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z261,(R Z4016 u72 72),Z261,Z261⟩,⟨Z1359,(R Z5193 u84 84),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6196,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7039,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4268 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),(R Z5373 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z6456 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z7360,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z883,Z4608,Z883,Z883⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨(R u113 Z2509 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,(R Z7637 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1180,(R (R Z4896 u62 62) u72 72),Z1180,Z1180⟩,⟨Z1976,Z5998,Z1976,Z1976⟩,⟨Z2750,(R (R Z6855 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z297 u72 72),Z4139,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1395,Z5229,Z1395,Z1395⟩,⟨(R u106 Z2186 106),(R Z6248 u24 24),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2892 u128 128),(R Z7110 u24 24),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4364 u62 62),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1565 29),(R (R Z5417 u62 62) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2338 45),Z6504,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7496,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z941,Z4707,Z941,Z941⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨(R u49 Z2527 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,(R (R Z7722 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5092,Z1254,Z1254⟩,⟨(R u103 Z2024 103),Z6052,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2779,Z6884,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z344 103),(R Z4184 u62 62),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u12 Z1416 12),(R Z5275 u62 62),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2230,(R (R Z6292 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7204,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4432,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5471 u62 62),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u45 Z2398 45),Z6540,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,Z7527,Z3317,Z3317⟩⟩,⟨⟨Z992,(R (R Z4766 u62 62) u72 72),Z992,Z992⟩,⟨Z1848,Z5679,Z1848,Z1848⟩,⟨Z2575,Z6734,Z2575,Z2575⟩,⟨Z3593,(R (R Z7762 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,Z7818,(R u65 Z22 65)⟩,⟨Z1091,(R Z4812 u72 72),Z1091,Z1091⟩,⟨Z1868,Z5810,Z1868,Z1868⟩,⟨Z2626,Z6799,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z3979 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1335,Z5160,Z1335,Z1335⟩,⟨(R u103 Z2058 103),Z6152,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2830 103),(R Z6971 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4236,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),(R Z5339 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2279 106),Z6422,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u124 Z3032 124),Z7313,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4567,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u80 Z2476 80),Z6584,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3385,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R (R Z4847 u62 62) u72 72),Z1143,Z1143⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨(R Z2677 u84 84),Z6831,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z269,(R Z4032 u72 72),Z269,Z269⟩,⟨Z1370,(R Z5203 u84 84),Z1370,Z1370⟩,⟨(R u106 Z2170 106),Z6208,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2872,(R Z7083 u24 24),Z2872,Z2872⟩⟩,⟨⟨Z551,(R Z4278 u84 84),Z551,Z551⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5380 u62 62) u84 84),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2319 109),(R Z6466 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3094 124),(R (R Z7376 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z906,Z4620,Z906,Z906⟩,⟨(R u103 Z1808 103),(R Z5579 u62 62),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1194,Z5058,Z1194,Z1194⟩,⟨(R u103 Z2008 103),Z6006,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2764,(R (R Z6862 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z303,Z4144,Z303,Z303⟩,⟨Z1402,Z5238,Z1402,Z1402⟩,⟨Z2197,Z6260,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z7122,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z575 12),Z4384,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1569 29),Z5426,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6512,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3208 u128 128),(R Z7503 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z959,Z4719,Z959,Z959⟩,⟨Z1831,(R Z5645 u62 62),Z1831,Z1831⟩,⟨(R u49 Z2532 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,Z7733,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),Z5101,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2028 103),Z6064,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2783,Z6903,Z2783,Z2783⟩⟩,⟨⟨Z354,(R Z4191 u84 84),Z354,Z354⟩,⟨(R u124 Z1443 124),(R Z5283 u62 62),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2237,Z6360,Z2237,Z2237⟩,⟨(R u124 (R u106 Z2984 106) 124),(R (R Z7214 u64 64) u128 128),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5480,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6548,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3325,Z7533,Z3325,Z3325⟩⟩,⟨⟨Z999,(R Z4772 u72 72),Z999,Z999⟩,⟨Z1852,Z5701,Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6748,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3632,(R (R Z7775 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R (R Z7829 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1117 u24 24),(R Z4820 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1880 45),(R Z5855 u62 62),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2649 u60 60),(R Z6806 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z218,(R (R Z3986 u72 72) u84 84),Z218,Z218⟩,⟨Z1347,Z5179,Z1347,Z1347⟩,⟨(R u103 Z2064 103),Z6170,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2835,(R (R Z6991 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z502,(R Z4247 u62 62),Z502,Z502⟩,⟨(R u93 Z1491 93),(R (R Z5350 u62 62) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),Z6432,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,(R (R Z7319 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R Z4584 u62 62),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u106 Z1756 106),Z5531,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2491 49),Z6604,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3395,(R (R Z7587 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z4866 u62 62) u72 72),Z1147,Z1147⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,(R (R Z4044 u62 62) u72 72),Z283,Z283⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨(R u106 Z2177 106),Z6220,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2879,Z7088,Z2879,Z2879⟩⟩,⟨⟨Z557,(R (R Z4306 u62 62) u84 84),Z557,Z557⟩,⟨(R u93 Z1531 93),(R (R Z5388 u62 62) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),(R Z6476 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7394 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z928,(R Z4687 u62 62),Z928,Z928⟩,⟨Z1819,(R Z5586 u62 62),Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6648,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7692,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1198,Z5072,Z1198,Z1198⟩,⟨(R u103 Z2012 103),Z6016,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2771,Z6867,Z2771,Z2771⟩⟩,⟨⟨(R Z323 u39 39),Z4156,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1407,Z5248,Z1407,Z1407⟩,⟨Z2211,Z6268,Z2211,Z2211⟩,⟨(R u113 Z2939 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z585 12),Z4404,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5441 u62 62),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2364 109),Z6524,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3234 u64 64),Z7512,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z980,(R Z4732 u62 62),Z980,Z980⟩,⟨Z1835,(R Z5652 u62 62),Z1835,Z1835⟩,⟨(R u113 Z2552 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,Z7743,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3855,Z139,Z139⟩,⟨(R u93 Z1293 93),Z5109,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z6076,Z2042,Z2042⟩,⟨Z2787,(R Z6947 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4200,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z5302,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6378,Z2241,Z2241⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7240,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4467,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5501 u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6562,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3335,Z7546,Z3335,Z3335⟩⟩,⟨⟨Z1009,(R Z4783 u72 72),Z1009,Z1009⟩,⟨Z1856,(R Z5759 u62 62),Z1856,Z1856⟩,⟨(R u49 Z2590 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,(R (R Z7786 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3647,Z7801,(R u1 Z10 1)⟩,⟨Z1042,(R (R (R Z4797 u62 62) u72 72) u84 84),Z1042,Z1042⟩,⟨Z1861,Z5782,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6771,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z160,Z3880,Z160,Z160⟩,⟨Z1321,Z5128,Z1321,Z1321⟩,⟨Z2047,(R (R Z6100 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2810 u39 39),Z6953,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z406,Z4215,Z406,Z406⟩,⟨(R u29 Z1475 29),(R Z5322 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2260 12),(R Z6402 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3018,(R (R Z7277 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z722,Z4495,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6568 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z4829 u72 72),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5865,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2654 u60 60),(R Z6818 u24 24),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z247,(R Z4004 u72 72),Z247,Z247⟩,⟨Z1355,(R Z5188 u62 62),Z1355,Z1355⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6188 u24 24),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2852,Z7020,Z2852,Z2852⟩⟩,⟨⟨Z512,(R Z4258 u84 84),Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5359 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3081 124),Z7345,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u39 39),Z5554,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z7618,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1172 u24 24),(R Z4875 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨Z2737,Z6848,Z2737,Z2737⟩⟩,⟨⟨(R Z294 u72 72),Z4124,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1390,(R Z5220 u62 62),Z1390,Z1390⟩,⟨(R u106 Z2183 106),Z6242,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2889,(R (R Z7094 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z562 u76 76),Z4336,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5411 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7491,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4703 u62 62),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,Z7716,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1236 96),(R Z5083 u84 84),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u103 Z2021 103),(R (R Z6028 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2776,(R (R Z6880 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u103 Z341 103),Z4175,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨(R (R Z2970 u42 42) u60 60),Z7180,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4419,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1594 93),(R Z5452 u62 62),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z6534,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3260 u128 128),Z7522,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4759 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1845,(R Z5670 u62 62),Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z6720,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,(R (R Z7753 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z7808,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z4804 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,(R Z5805 u62 62),Z1865,Z1865⟩,⟨(R u113 Z2615 113),Z6793,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3884,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨(R Z2052 u39 39),Z6132,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z6958 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R Z5331 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z6412,Z2273,Z2273⟩,⟨(R u124 Z3029 124),Z7309,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4508 u62 62),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,Z5517,Z1735,Z1735⟩,⟨(R u80 Z2468 80),Z6576,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3380,(R Z7567 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,(R Z4839 u72 72),Z1137,Z1137⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨(R u124 Z2665 124),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z262,(R Z4027 u72 72),Z262,Z262⟩,⟨Z1360,(R Z5196 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6200,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7042,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),(R Z4273 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1505 29),(R Z5376 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R Z6458 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3088 124),(R (R Z7361 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z894,(R Z4615 u62 62),Z894,Z894⟩,⟨(R u103 Z1796 103),Z5573,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2510 113),Z6630,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,(R (R Z4899 u62 62) u72 72),Z1181,Z1181⟩,⟨(R u103 Z2004 103),Z6000,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2757,Z6856,Z2757,Z2757⟩⟩,⟨⟨Z298,Z4140,Z298,Z298⟩,⟨Z1396,Z5230,Z1396,Z1396⟩,⟨(R u106 Z2187 106),Z6250,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2893,(R Z7111 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z569 12),Z4368,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1566 29),Z5418,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6506,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3205 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z942,Z4708,Z942,Z942⟩,⟨Z1828,Z5620,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R (R Z7726 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z5093,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2025 103),(R Z6055 u24 24),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2780,Z6887,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z345 103),Z4187,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1421 12),Z5276,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R u124 Z2976 124),Z7205,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4436,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u96 Z1643 96),Z5476,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u109 Z2409 109),Z6542,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,Z7529,Z3318,Z3318⟩⟩,⟨⟨Z993,(R Z4767 u72 72),Z993,Z993⟩,⟨Z1849,Z5693,Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z6736 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,Z7769,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R (R Z7822 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1095,(R Z4813 u72 72),Z1095,Z1095⟩,⟨Z1869,(R Z5812 u62 62),Z1869,Z1869⟩,⟨Z2628,Z6800,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z3980 u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1337,Z5161,Z1337,Z1337⟩,⟨(R u103 Z2059 103),Z6160,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2831,(R Z6974 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z491,Z4239,Z491,Z491⟩,⟨(R u93 Z1488 93),(R Z5342 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6424,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 Z3033 124),Z7314,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨(R u106 Z1752 106),Z5526,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u80 Z2479 80),Z6592,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3390,Z7580,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,(R Z4859 u72 72),Z1144,Z1144⟩,⟨Z1946,Z5968,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6832,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,(R Z4036 u72 72),Z270,Z270⟩,⟨Z1380,(R Z5204 u84 84),Z1380,Z1380⟩,⟨(R u106 Z2171 106),Z6210,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2873,Z7084,Z2873,Z2873⟩⟩,⟨⟨Z554,(R Z4292 u84 84),Z554,Z554⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5381 u84 84),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2320 109),(R Z6468 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3098 124),Z7381,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z907,Z4675,Z907,Z907⟩,⟨(R u103 Z1809 103),Z5580,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2514 113),Z6640,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1195,Z5059,Z1195,Z1195⟩,⟨(R u103 Z2009 103),Z6008,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2768,Z6863,Z2768,Z2768⟩⟩,⟨⟨Z308,Z4151,Z308,Z308⟩,⟨Z1403,Z5241,Z1403,Z1403⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4388,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5429 u62 62),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6516,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3209,(R Z7505 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z960,Z4720,Z960,Z960⟩,⟨Z1832,Z5646,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6696,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,(R (R Z7740 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),Z5102,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z6068,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2784,Z6918,Z2784,Z2784⟩⟩,⟨⟨Z357,(R Z4192 u84 84),Z357,Z357⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5284,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨(R u124 Z2985 124),(R Z7215 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z671,(R Z4462 u62 62),Z671,Z671⟩,⟨(R (R u96 Z1654 96) u128 128),Z5494,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u109 Z2420 109),Z6552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3326,Z7535,Z3326,Z3326⟩⟩,⟨⟨Z1003,(R Z4774 u72 72),Z1003,Z1003⟩,⟨Z1853,(R Z5703 u62 62),Z1853,Z1853⟩,⟨(R u49 Z2587 49),(R Z6752 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3633,Z7776,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7833,(R u65 Z27 65)⟩,⟨(R Z1118 u24 24),(R Z4821 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5858 u62 62),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2650 u60 60),Z6807,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3988 u72 72) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R Z5181 u62 62),Z1348,Z1348⟩,⟨Z2068,Z6178,Z2068,Z2068⟩,⟨Z2840,(R (R Z7000 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u106 Z503 106),(R Z4248 u62 62),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1492 93),(R Z5351 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,(R (R Z7331 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4587,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1757,Z5542,Z1757,Z1757⟩,⟨(R u49 Z2492 49),Z6606,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3397,Z7607,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z4867 u72 72),Z1148,Z1148⟩,⟨Z1962,(R Z5984 u24 24),Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6840,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z290,(R Z4047 u72 72),Z290,Z290⟩,⟨Z1384,Z5212,Z1384,Z1384⟩,⟨(R u106 Z2178 106),Z6224,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2882,Z7089,Z2882,Z2882⟩⟩,⟨⟨Z558,(R (R Z4308 u62 62) u84 84),Z558,Z558⟩,⟨(R u93 Z1532 93),(R Z5389 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),(R Z6480 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3102 124),(R (R Z7396 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z929,(R Z4688 u62 62),Z929,Z929⟩,⟨Z1820,Z5589,Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R (R Z7696 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,(R Z5075 u84 84),Z1199,Z1199⟩,⟨(R u103 Z2013 103),Z6020,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2772,(R (R Z6868 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z324 u39 39),Z4167,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1408,Z5249,Z1408,Z1408⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,⟨Z2942,Z7158,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4408,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1590 93),Z5444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z6528,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3235 u64 64),Z7513,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z982,(R (R Z4752 u72 72) u84 84),Z982,Z982⟩,⟨Z1836,Z5663,Z1836,Z1836⟩,⟨(R u113 Z2553 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3542,Z7746,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1304,Z5110,Z1304,Z1304⟩,⟨Z2043,Z6080,Z2043,Z2043⟩,⟨Z2792,Z6948,Z2792,Z2792⟩⟩,⟨⟨(R Z375 u16 16),Z4202,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5305 u62 62),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨(R u106 Z2989 106),(R (R Z7247 u64 64) u128 128),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z695 u16 16),Z4474,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5502,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),Z6564,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3337,Z7547,Z3337,Z3337⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4785 u72 72) u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1857,Z5760,Z1857,Z1857⟩,⟨(R u49 Z2591 49),(R Z6767 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,(R (R Z7790 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28017 ok28017)
