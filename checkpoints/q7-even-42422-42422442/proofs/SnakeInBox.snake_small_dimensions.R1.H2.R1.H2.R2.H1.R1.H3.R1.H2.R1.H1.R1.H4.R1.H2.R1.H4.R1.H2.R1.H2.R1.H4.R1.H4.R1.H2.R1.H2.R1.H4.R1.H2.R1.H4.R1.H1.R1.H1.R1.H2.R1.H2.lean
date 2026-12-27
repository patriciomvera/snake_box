import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 7896125284738862252062) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344237589254090412032012) (lf 138551887888456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958123) (lf 8559928838321111941132) (lf 1958123) (lf 1958123))) (node (node (lf 13490266249) (lf 1008905279020490804) (lf 13490266249) (lf 13490266249)) (node (lf 105015105872015) (lf 8265060171711282511912) (lf 105015105872015) (lf 105015105872015)) (node (lf 14967038103) (lf 1044920335097200652) (lf 14967038103) (lf 14967038103)) (node (lf 135805995245751) (lf 1098959680724205588) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 7895918118056491204636) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 9371900847131911159852) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114587351) (lf 137999850012710) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 1107993268392067128) (lf 3211529) (lf 3211529))) (node (node (lf 10537312397) (lf 112160655638556) (lf 10537312397) (lf 10537312397)) (node (lf 42336097181701) (lf 9371864822732938641460) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719)) (lf 3244369))) (node (node (node (lf 1335435) (lf 1134996726765027356) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 139648580960286) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663119) (lf 138552693194836) (lf 1663119) (lf 1663119)) (node (lf 17248936173) (lf 882782498684698636) (lf 17248936173) (lf 17248936173))) (node (node (lf 3020136461) (lf 963875879145463872) (lf 3020136461) (lf 3020136461)) (node (lf 1466419) (lf 6715398563727063498796) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 1062934733740933134) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 747687703466000420) (lf 2056427) (lf 2056427))) (node (node (lf 14295408773) (lf 6641602571436743295004) (lf 14295408773) (lf 14295408773)) (node (lf 1466523) (lf 7379517380278345973806) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 138004547862584) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 1098986069003206724) (lf 3490077) (lf 3490077))) (node (node (lf 1843359) (lf 7084306415907579953182) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 7896107283534492270646) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282128667113555558440) (lf 5460875831733246869512) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 1134996726899245086) (lf 10000343173) (lf 10000343173)) (node (lf 127554691563656) (lf 7379481348182792060968) (lf 127554691563656) (lf 127554691563656)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 9076842996352382992396) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828892453707908) (lf 963882476215304259) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321749) (lf 137998776074262) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 1071946878650286116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546515) (lf 95667980976156) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 7822338317239982850094) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1071964473856475204) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 17180590160) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 94568603549726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 7231871349203642138632) (lf 15906726059) (lf 15906726059)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 963864884029186092) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 100066832859176) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269653364932) (lf 140747891343368) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 882783597659455502) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5435940877) (lf 15033172035) (lf 5435940877) (lf 5435940877)) (node (lf 65424633159703) (lf 105564659515436) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 90168208523300) (lf 14832803997) (lf 14832803997)) (node (lf 17248821441) (lf 882796791798988838) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659209) (lf 9371765730346996776988) (lf 10134659209) (lf 10134659209)) (node (lf 12819292319) (lf 7527091336166825705524) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 127553751547992) (lf 15906709733) (lf 15906709733)) (node (lf 3440961) (lf 9003074085033454960744) (lf 3440961) (lf 3440961))) (node (node (lf 30239724216359) (lf 8264961087021922041886) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 8265105220901695832128) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1153029265873731592) (lf 16980484325) (lf 16980484325)) (lf 3162487)))) (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 31338833174565) (lf 9371864810638310735902) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 116561923440716) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 675616913677795340) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 1135006073083625524) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 7896161319033439420456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348809) (lf 1071941932861472780) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805189939383) (lf 1153055654958497812) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10182981046450943836164) (lf 9371657643955939688476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937314856) (lf 123156845821996) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 17114587295) (lf 1130533259983028262) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 135247849717816) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 9298113862040845713436) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904130) (lf 123157382692916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1908967) (lf 140754334679156) (lf 1908967) (lf 1908967)) (lf 3408215))) (node (node (node (lf 872488965) (lf 810734798842003486) (lf 872488965) (lf 872488965)) (node (lf 7046897705) (lf 6715389554328785485864) (lf 7046897705) (lf 7046897705)) (node (lf 130856783528078) (lf 138552827412566) (lf 130856783528078) (lf 130856783528078)) (node (lf 140753462198504) (lf 76971720179724) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 95118293049483) (lf 12886237248) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 7822203208151649861676) (lf 16308936883) (lf 16308936883)) (node (lf 1810587) (lf 85222083723284) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 1153012775078117412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 117110136348821) (lf 7527046286976412385308) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 9371765740242601426990) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 138005219033144) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 1062957271447437380) (lf 3490079) (lf 3490079))) (node (node (lf 123158188507292) (lf 8264898036627138740254) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026932878649892996) (lf 112162400469046) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257865) (lf 639585919782993928) (lf 15638257865) (lf 15638257865)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 774711505823563816) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8264925063722461151272) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 85221278613512) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 666610815545278478) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3154370575) (lf 1135019264605519939) (lf 3154370575) (lf 3154370575)) (node (lf 134702322458773) (lf 7379517379178834346028) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 1130531059885998102) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 1044925280483475492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282224791) (lf 7379508363183486566428) (lf 12282224791) (lf 12282224791)) (node (lf 8523358271) (lf 9371864819434403758126) (lf 8523358271) (lf 8523358271)) (node (lf 1089999768121016482) (lf 10402594896) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3424567) (lf 1099008059235991632) (lf 3424567) (lf 3424567))) (node (node (lf 125905692598437) (lf 7895990176750040891422) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745221) (lf 9371846814931498893376) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 9002758780282980319240) (lf 1941613) (lf 1941613)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 11543273516) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 8265006128515753967656) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1098956382189256718) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 106505) (lf 16912769148) (lf 106505) (lf 106505)) (node (lf 135801968418983) (lf 7822320301741961707564) (lf 135801968418983) (lf 135801968418983)) (node (lf 9298167940976408625308) (lf 1130531060825522212) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195139) (lf 1044926379995037734) (lf 3195139) (lf 3195139))) (node (node (lf 237595) (lf 7896071240443822080028) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 7379562419573154644020) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 138005084799064) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 9076870070726705397868) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120682653817520134) (lf 7527136360068471586846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679563) (lf 9298167925027583557696) (lf 1679563) (lf 1679563)) (node (lf 16980484269) (lf 1107960283043332104) (lf 16980484269) (lf 16980484269)) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 774708756574732316) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 9371900839435329765406) (lf 2751782921) (lf 2751782921)) (node (lf 130305886822541) (lf 123158993305676) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 1153011673955860492) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 8265105207707556298792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549291054346977352) (lf 747682759824424974) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1112522164304265398) (lf 1044917583902015510) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14295408787) (lf 7379454319987958022172) (lf 14295408787) (lf 14295408787)) (node (lf 516123) (lf 139649520484396) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 140754334040102) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227927) (lf 135247849783352) (lf 3227927) (lf 3227927))) (node (node (lf 10551960982613777399822) (lf 9371954881531346681884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 9372080995515052818484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 630578718380752904) (lf 16040911015) (lf 16040911015)) (lf 3277145))) (node (node (node (lf 1409392645) (lf 918823944785068062) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 7822194198753371848744) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223433) (lf 9372081019704308629600) (lf 6510223433) (lf 6510223433)) (node (lf 17181802728) (lf 1107962482066587660) (lf 17181802728) (lf 17181802728))) (node (node (lf 112710479093893) (lf 1144019869408149568) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 9297942734051098345516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826971) (lf 137998642053140) (lf 1826971) (lf 1826971)) (node (lf 141304224719069) (lf 1062939679261130788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 30238650327059) (lf 9297933718055750565916) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575901) (lf 8265006131814288850990) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 107758045659163) (lf 942147) (lf 942147)) (node (lf 3227941) (lf 9003056050843736145988) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 6420241643651337650206) (lf 417827) (lf 417827)) (node (lf 1892553) (lf 9298113876334496874550) (lf 1892553) (lf 1892553)) (node (lf 15638012073) (lf 666607517010395144) (lf 15638012073) (lf 15638012073)) (lf 3195235))) (node (node (node (lf 13221798021) (lf 1144006675268616232) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 7379508369780556333096) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632900) (lf 1044920334828765192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724904574675183108148) (lf 9076545759876487626766) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11745222795) (lf 1008922871206674499) (lf 11745222795) (lf 11745222795)) (node (lf 1098977826827436180) (lf 100067101294636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241755165) (lf 1130538756467507222) (lf 6241755165) (lf 6241755165)) (node (lf 9408965512754617893054) (lf 9003056033251550101540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429905047) (lf 9297969746852769595420) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 117659421818926) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 129752774836304) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 140753863868496) (lf 3277113) (lf 3277113))) (node (node (lf 99517413499013) (lf 6715425577628246376478) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 112163071557696) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792233005) (lf 74772696727560) (lf 68726792233005) (lf 68726792233005)) (lf 3244399))) (node (node (node (lf 1368199) (lf 954858784151683107) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 7527172394363048755240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254295) (lf 85221546852364) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162455) (lf 9076861011850404134926) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1204243) (lf 1144052852273938499) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 7822338316140471222316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338079) (lf 1130534359360454692) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 1098969576328855590) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 9371810766343270563868) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 17181925464) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 100616656707719) (lf 105563719991326) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663115) (lf 9372081002112122585152) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 140746615881736) (lf 130307497500845) (lf 130307497500845)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 1008895937198424092) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 139651667968076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773452463) (lf 76971719983116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7453250302387237781643) (lf 918839882200645667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532527) (lf 9298167911833444024360) (lf 532527) (lf 532527)) (node (lf 778323) (lf 85221681266702) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 1107967979624792086) (lf 1040507) (lf 1040507))) (node (node (lf 10537312389) (lf 92369446043676) (lf 10537312389) (lf 10537312389)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 16845045816) (lf 17248821471) (lf 17248821471)) (node (lf 3375389) (lf 140753863868472) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140077751713934) (lf 6346436652957855711262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 1008895937332641822) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580068) (lf 9297933724652820332584) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430150867) (lf 698136016694919176) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1098955282677694476) (lf 16443662547) (lf 16443662547))) (node (node (lf 918820095354028164) (lf 1135017065582231619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 1130533258775068692) (lf 2056395) (lf 2056395)) (node (lf 1153060609606975708) (lf 8560172045895129923620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 47832447049751) (lf 7379481341585722294300) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 7527172397661583638574) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 127550328864848) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 7379472335485979164702) (lf 1466531) (lf 1466531)) (node (lf 1892567) (lf 9371954895824997842998) (lf 1892567) (lf 1892567)) (node (lf 7315742763) (lf 8560027915313891016712) (lf 7315742763) (lf 7315742763)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 864785690951942188) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 7379517376979811090472) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 1071941932593037320) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 78071231610894) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745353871) (lf 1135023662652096579) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 91264834273318) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782210711) (lf 7822239228152575868956) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 9371954891426951331886) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 138005084799056) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 1099008059235991640) (lf 3506491) (lf 3506491))) (node (node (lf 8412490009117514285188) (lf 9297969747952281223198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101460473106039078920) (lf 8265096213702441074752) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726061) (lf 882780299124572168) (lf 15906726061) (lf 15906726061)) (lf 3342703))) (node (node (node (lf 13490004103) (lf 11677491246) (lf 13490004103) (lf 13490004103)) (node (lf 3154436111) (lf 9298059825442386935848) (lf 3154436111) (lf 3154436111)) (node (lf 103367511432038939215151126) (lf 85221547048972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798700558169410289718) (lf 81369766690836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161191059) (lf 6715326497336932417564) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 9298077842039919706156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321431) (lf 91269867438118) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1153049059096592422) (lf 3514795) (lf 3514795))) (node (node (lf 10478164980977407000588) (lf 9371846795140289593372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 7822320306140008218676) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167)) (lf 3293515)) (node (node (lf 127005338427527) (lf 8265042151815214858270) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 9371864833728054919240) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 639588116658765836) (lf 69826438324271) (lf 69826438324271)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 8265060166213724373022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827885064449117683724) (lf 139651399532616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 1152999579327774732) (lf 16040943791) (lf 16040943791))) (node (node (lf 900812293645844612) (lf 12080021539) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131404458746023) (lf 112161460944936) (lf 131404458746023) (lf 131404458746023)) (node (lf 16577650839) (lf 1130531059214909452) (lf 16577650839) (lf 16577650839)) (node (lf 140204310323415) (lf 1107966880113164308) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801122323) (lf 8264852999531353325596) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953542185) (lf 8265105209906579554348) (lf 35737953542185) (lf 35737953542185)) (node (lf 14967038111) (lf 137999850078246) (lf 14967038111) (lf 14967038111)) (node (lf 3260681) (lf 5906235448) (lf 3260681) (lf 3260681))) (node (node (lf 14832345229) (lf 9298077833243826683932) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 116560312827956) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 1108015261108060268) (lf 7986798631) (lf 7986798631)) (lf 3391829))) (node (node (node (lf 1335443) (lf 1134992876326379548) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 9372080983420424912926) (lf 57728185999397) (lf 57728185999397)) (node (lf 1958111) (lf 139652204838996) (lf 1958111) (lf 1958111)) (node (lf 17248936169) (lf 8560172032700990390284) (lf 17248936169) (lf 17248936169))) (node (node (lf 5167620109) (lf 1008911880586788928) (lf 5167620109) (lf 5167620109)) (node (lf 3691421747) (lf 7084333445201925619756) (lf 3691421747) (lf 3691421747)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 747687704002871332) (lf 2072701) (lf 2072701))) (node (node (lf 14295670933) (lf 6715389547731715719196) (lf 14295670933) (lf 14295670933)) (node (lf 2056371) (lf 7527091332868290822190) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 130852286480440) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 1107993268392165444) (lf 3522845) (lf 3522845))) (node (node (lf 1581213) (lf 7527028273677414498334) (lf 1581213) (lf 1581213)) (node (lf 125908377182341) (lf 109963377180726) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282128667113555558440) (lf 639585917635510280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 1134993975838007326) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 7527055300772736909352) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 137997836550152) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 9076861010750892507148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 1008918473160097859) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 9297969755648862617644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321741) (lf 1130511268676403222) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 1098968476817162276) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282159251) (lf 9297942725255005323292) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 7896125293534955274286) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 1062977062656868432) (lf 3195179) (lf 3195179))) (node (node (lf 88255274414894044026257412) (lf 9297933719155262193694) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 7822320312737077985344) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 747672310303211528) (lf 16040943819) (lf 16040943819)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 1008900880973979692) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 9371765736944066543656) (lf 59926403915789) (lf 59926403915789)) (node (lf 990909030104334484) (lf 140754333794312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980596) (lf 9076680867865308987406) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 122889) (lf 1135030262339436640) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855654) (lf 9298023798844391161900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 137999715794980) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 882796792335859750) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1237129) (lf 7379562406379015110684) (lf 1237129) (lf 1237129)) (node (lf 17114325175) (lf 8264961099116549947444) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 138004279394392) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 9076861061328427384936) (lf 3506497) (lf 3506497))) (node (node (lf 88858040197222780681601030) (lf 100066161770526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839309448) (lf 117660629778496) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676941) (lf 74772696924168) (lf 15906676941) (lf 15906676941)) (lf 3211639)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 8265096195010743402526) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 9298113888429124780108) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089199) (lf 9076473701182937939980) (lf 2089199) (lf 2089199))) (node (node (lf 5033287691) (lf 1135006070465912884) (lf 5033287691) (lf 5033287691)) (node (lf 1071952929991475342) (lf 116559507521576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287332425) (lf 1130534357749841932) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 738672807629848598) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10182981059645083369476) (lf 6346436651858344083484) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 9298167914032467279916) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 17180524600) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850382935736334) (lf 9371900838335818137628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926090784102505085681668) (lf 9298167918430513791028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 140754334695542) (lf 15638257831) (lf 15638257831)) (lf 3539287))) (node (node (node (lf 1409359877) (lf 864780749256523806) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 7084324435803647606824) (lf 7046766601) (lf 7046766601)) (node (lf 53331750395977) (lf 139652339056726) (lf 53331750395977) (lf 53331750395977)) (node (lf 15973843176) (lf 1044912086343876620) (lf 15973843176) (lf 15973843176))) (node (node (lf 112710479093899) (lf 12885450816) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 137998641856532) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 90165322645540) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 117110136283269) (lf 7822194192156302082076) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372394033306) (lf 7527136368864564609070) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 843843) (lf 17181925432) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 1071964470836396100) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 92369580261406) (lf 303139) (lf 303139)) (node (lf 1026937276696404100) (lf 9298077847537477845046) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257833) (lf 8559928836122088685576) (lf 15638257833) (lf 15638257833)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1008898686447255592) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 95668786282536) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 137997836746760) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329300565) (lf 9076464695083194810382) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 25840603750407) (lf 1144026466477916236) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517749035156) (lf 7527091331768779194412) (lf 99517749035156) (lf 99517749035156)) (node (lf 8389369941) (lf 1130533258909286422) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099734106302) (lf 1062939679261392932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429708439) (lf 7527082315773431414812) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 116559910174766) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 16845045840) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 1108015258624950352) (lf 3178809) (lf 3178809))) (node (node (lf 99517145063557) (lf 95668115193886) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 7822338327135587500096) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478797) (lf 1153012773199069192) (lf 68726792478797) (lf 68726792478797)) (lf 3342701))) (node (node (node (lf 1171591) (lf 1135001672419401772) (lf 1171591) (lf 1171591)) (node (lf 95119165653132) (lf 105564391079976) (lf 95119165653132) (lf 95119165653132)) (node (lf 1098999269653250196) (lf 738675560435449868) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135041811574325428) (lf 140747018469390) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5435924489) (lf 16912449603) (lf 5435924489) (lf 5435924489)) (node (lf 105015642742935) (lf 109962706092076) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1062939682415673380) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1107976775717748774) (lf 3219847) (lf 3219847))) (node (node (lf 253979) (lf 8265006121918684200988) (lf 253979) (lf 253979)) (node (lf 9371810785588483047582) (lf 7527136372163099492404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 135250333057112) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 100617059377319) (lf 7822284265248361283614) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 9371954901322555981888) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 140746615816200) (lf 15906480301) (lf 15906480301)) (lf 3309943)))) (node (node (node (node (lf 1138821) (lf 864776894858919964) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 117658348077086) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097464516) (lf 9298167931624653324364) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773485231) (lf 9076545758776975998988) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (node (lf 4362461229) (lf 117659019165736) (lf 4362461229) (lf 4362461229)) (node (lf 1549291054346960968) (lf 137998239203342) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1144050110474928310) (lf 1107967979624726550) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99516339626131) (lf 7527028272577902870556) (lf 99516339626131) (lf 99516339626131)) (node (lf 1007679) (lf 9372080991117006307372) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 107762541953080) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277079) (lf 1108013059601662008) (lf 3277079) (lf 3277079))) (node (node (lf 10671546511) (lf 138548935098396) (lf 10671546511) (lf 10671546511)) (node (lf 117111747322053) (lf 7379562420672666271798) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023655) (lf 7231754255613330292744) (lf 2023655) (lf 2023655)) (lf 3293529))) (node (node (node (lf 2483134469) (lf 918821190502998046) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7895981175048344272936) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513262256791060552) (lf 139654889193596) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1990771) (lf 140746884251660) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 1144019866924638272) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 85222083985428) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 140748494667812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 47830836371475) (lf 9371720694350722990108) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389140541) (lf 105564793733166) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 107762542116932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 9076861041537218084932) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 6641602572536254922782) (lf 1351843) (lf 1351843)) (node (lf 1646727) (lf 9371900852629469298742) (lf 1646727) (lf 1646727)) (node (lf 1049465172316979368) (lf 738665109437841416) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 783720904101576748) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 7822230227550390878248) (lf 15771984011) (lf 15771984011)) (node (lf 102762089264516544363790356) (lf 1130531058946473992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 1153012773601722382) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96217938911367) (lf 14227767331) (lf 96217938911367) (lf 96217938911367)) (node (lf 134152566636692) (lf 9297978762848117375020) (lf 134152566636692) (lf 134152566636692)) (node (lf 8389369885) (lf 140754333909014) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 1153049058962374692) (lf 17249067261) (lf 17249067261))) (node (node (lf 100615985488019) (lf 9371756723147742019612) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 138004547862608) (lf 7047258149) (lf 7047258149)) (node (lf 3309881) (lf 1062977062656868440) (lf 3309881) (lf 3309881))) (node (node (lf 125906229502117) (lf 7084360459103108497438) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 9298077853035035983936) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 1044909887320424456) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3260783))) (node (node (node (lf 1122313) (lf 1008901984982138926) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 7822320299542938452008) (lf 129753983254668) (lf 129753983254668)) (node (lf 65426781003799) (lf 137998104985612) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 738671708118220820) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 6198817663272125448220) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 7896125292435443646508) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523604055) (lf 1130537657895387172) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1107976775717814310) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 7527172387765978988572) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 105565196386356) (lf 17248559295) (lf 17248559295)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (lf 3457353)) (node (node (lf 127005875314855) (lf 9298023791147809767454) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772246155) (lf 7896125307828606435400) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 9003056017858387312648) (lf 139104127393965) (lf 139104127393965)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 9298167906335885885470) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 9372081008709192351820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 1098955282677432332) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 918839888039215168) (lf 1155085) (lf 1155085)) (node (lf 368681) (lf 9371954888128416448552) (lf 368681) (lf 368681)) (node (lf 778315) (lf 137998239399950) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 9076843001849941131286) (lf 2072827) (lf 2072827))) (node (node (lf 12147990677) (lf 9297915703657241051164) (lf 12147990677) (lf 12147990677)) (node (lf 1564827) (lf 9297969756748374245422) (lf 1564827) (lf 1564827)) (node (lf 17248821469) (lf 127553751547960) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 107758045757508) (lf 3391773) (lf 3391773))) (node (node (lf 1302685) (lf 6420223629252828135454) (lf 1302685) (lf 1302685)) (node (lf 117111478853765) (lf 105565330604086) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 9002641686692668473352) (lf 57731139051561) (lf 57731139051561)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 1008893184392585246) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 9371720700947792756776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309199059) (lf 698139315229851656) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 1107962482066653196) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 1144024264971190339) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 1153060609606910172) (lf 90165859713060) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10256632915856606773254) (lf 7527055294175667142684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094009373) (lf 7822320302841473335342) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 1130531062973005892) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 129749620555856) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 7527046288075924013086) (lf 29140078370853) (lf 29140078370853)) (node (lf 1761415) (lf 138550679928886) (lf 1761415) (lf 1761415)) (node (lf 7449960523) (lf 8707601867903835865096) (lf 7449960523) (lf 7449960523)) (lf 3211625))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 1543626759) (lf 1543626759)) (node (lf 7315234859) (lf 7822239234749645635624) (lf 7315234859) (lf 7315234859)) (node (lf 134705007206597) (lf 1130534357481406472) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 1062927584633225230) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 783713206178758790) (lf 1144030862041055299) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 7822284272944942678060) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304989) (lf 1130511269615927332) (lf 15101304989) (lf 15101304989)) (node (lf 17249067201) (lf 1044926379994841126) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782145159) (lf 8264961085922410414108) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575583) (lf 138550143057966) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 138005219033168) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1108015258624950360) (lf 3350935) (lf 3350935))) (node (node (lf 8412526037914533249156) (lf 9371756724247253647390) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 116561118134336) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639757) (lf 882780299661443080) (lf 139104127639757) (lf 139104127639757)) (lf 3482023))) (node (node (node (lf 11342520453) (lf 1135002774548742190) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 9371846801737359360040) (lf 7449468967) (lf 7449468967)) (node (lf 16577650899) (lf 137998105182220) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086115580952630) (lf 1044916484390387732) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161207443) (lf 7084261378811794538524) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9371864818334892130348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 137999849816102) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 9076861025044543668262) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606868) (lf 7822338307344378200092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 109963242962996) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (lf 3391821)) (node (node (lf 6715398561535624495238) (lf 109961766567966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318318) (lf 7231763265011608305676) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 112160789856286) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 9372081006510169096264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 666609714423037964) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 9298077839840896450600) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 1062934733606715404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323383) (lf 140747421188116) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004465157) (lf 86871887822876) (lf 29139004465157) (lf 29139004465157)) (node (lf 1405154423445291048) (lf 117659287601196) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2089183) (lf 1044926383417786406) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 127550328799288) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 9371864809538799108124) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412128261) (lf 9298113875234985246772) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 1130538762238869612) (lf 16040927463) (lf 16040927463)) (lf 3424597))) (node (node (node (lf 729663413244969092) (lf 1144000075715338268) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57727112224777) (lf 6420241649148895789096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1826959) (lf 9372081013107238862932) (lf 1826959) (lf 1826959)) (node (lf 17248919785) (lf 9076680866765797359628) (lf 17248919785) (lf 17248919785))) (node (node (lf 5167751181) (lf 1008911876090257472) (lf 5167751181) (lf 5167751181)) (node (lf 12282405043) (lf 7379481350381815316524) (lf 12282405043) (lf 12282405043)) (node (lf 1810635) (lf 1130537656418992142) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 8560036937906308562980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99516339626117) (lf 7084324429206577840156) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 100067235512366) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 138004682096696) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 140750642348100) (lf 3359007) (lf 3359007))) (node (node (lf 1843357) (lf 7822176178857304195102) (lf 1843357) (lf 1843357)) (node (lf 1026937276964864197) (lf 7822338321638029361206) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1621353597059530792) (lf 7231763262812585050120) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 1144003926154002462) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 7822203205952626606120) (lf 3154485291) (lf 3154485291)) (node (lf 1089988771796639890) (lf 882790748243132424) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2007157) (lf 1153055654421626892) (lf 2007157) (lf 2007157))) (node (node (lf 2080497675) (lf 13691543628) (lf 2080497675) (lf 2080497675)) (node (lf 99517816152213) (lf 9371756731943835041836) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 137998776270870) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 1107975676206120996) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642899) (lf 9371729701549977747484) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 112161863598126) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 1099005860212703312) (lf 3326251) (lf 3326251))) (node (node (lf 99517413531813) (lf 9371720695450234617886) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 109964048269376) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 747672310840082440) (lf 16040943787) (lf 16040943787)) (lf 3195245))) (node (node (node (lf 1122439) (lf 11543085091) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 7527136365566029725736) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364884) (lf 698136016963354636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513849524) (lf 78071231807502) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5435940873) (lf 1135030259721961539) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407855638) (lf 9371810775139363586092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 137999715860516) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 8560172046994641551398) (lf 3162371) (lf 3162371))) (node (node (lf 1220745) (lf 7527136358968959959068) (lf 1220745) (lf 1220745)) (node (lf 12819226783) (lf 100067638165556) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 138004547862616) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 9076897090125446414440) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120685952419553314) (lf 9297978755151535980574) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 9371909865326282195008) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1044909887320621064) (lf 15906676909) (lf 15906676909)) (lf 3228023)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 9371900864724097204300) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 738667310071709708) (lf 17114718383) (lf 17114718383))) (node (node (lf 5033517067) (lf 900819991971561526) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 9298113868637915480104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549291054346977364) (lf 1130537656284774412) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1144050111280365750) (lf 882787995705966614) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10537312403) (lf 6641584557038233780252) (lf 10537312403) (lf 10537312403)) (node (lf 499739) (lf 9371954890327439704108) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 1130537658029604902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162391) (lf 127550328864824) (lf 3162391) (lf 3162391))) (node (node (lf 10551960965571011592206) (lf 117658213859356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 138550545711156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 5239505895649074839560) (lf 16577847527) (lf 16577847527)) (lf 3178841))) (node (node (node (lf 2483101701) (lf 864777994370547742) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 7379472340983537303592) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436448841) (lf 138553498501216) (lf 5436448841) (lf 5436448841)) (node (lf 17181819116) (lf 1062926485121794060) (lf 17181819116) (lf 17181819116))) (node (node (lf 112711552835723) (lf 1135012670153392192) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 1827019) (lf 1130511268542185492) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 90165859516452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7822230220957683957892) (lf 7895981168451274506268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575925) (lf 7822284274044454305838) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 107762542051396) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 1098986069003272260) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 9297915704756752678942) (lf 319523) (lf 319523)) (node (lf 1026937276964839556) (lf 9371864823832450269238) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241481) (lf 9076437670186895654920) (lf 15638241481) (lf 15638241481)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 11274616867) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 9297942731852075089960) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610133) (lf 85221278679048) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300533) (lf 738668409583337486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 96217938911371) (lf 1144026463994478659) (lf 96217938911371) (lf 96217938911371)) (node (lf 134152566751396) (lf 7822239236948668891180) (lf 134152566751396) (lf 134152566751396)) (node (lf 6241820701) (lf 1130534358420930582) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099733975230) (lf 1098968476817227812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282159239) (lf 7822230220953321111580) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 9298113871936450363438) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 127553751547984) (lf 7315726437) (lf 7315726437)) (node (lf 3211577) (lf 140753326932048) (lf 3211577) (lf 3211577))) (node (node (lf 125906229469349) (lf 9297942726354516951070) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 7896125303430559924288) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 882780298319167496) (lf 68726792478765) (lf 68726792478765)) (lf 3162479))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303844) (lf 9298023796645367906344) (lf 129753983303844) (lf 129753983303844)) (node (lf 1761367) (lf 1130493675819008012) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1107963581578280974) (lf 2023543) (lf 2023543))) (node (node (lf 663565) (lf 17046683715) (lf 663565) (lf 663565)) (node (lf 135802505322663) (lf 9298059827641410191404) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 1130533259848810532) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 140748629082150) (lf 3260675) (lf 3260675))) (node (node (lf 1286299) (lf 105563585773596) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 138005219033176) (lf 15906676901) (lf 15906676901)) (lf 3260741)) (node (node (lf 96218610196615) (lf 7896071241543333707806) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 138551351017536) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1044909887320686600) (lf 139104127590605) (lf 139104127590605)) (lf 3342711)))) (node (node (node (node (lf 1204357) (lf 900805692213452828) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 9298122870339612098590) (lf 31338833174537) (lf 31338833174537)) (node (lf 990904631520952460) (lf 9371954907919625748556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 882782497342423052) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1135007169977540662) (lf 11476787339) (lf 11476787339)) (node (lf 385069) (lf 9371909852132142661672) (lf 385069) (lf 385069)) (node (lf 778333) (lf 882790748645785614) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 140747555340310) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108525670547) (lf 7822176177757792567324) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558540946620442) (lf 7379508373079091216430) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457315920) (lf 138001863180344) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 140753058463800) (lf 3293463) (lf 3293463))) (node (node (lf 12819095695) (lf 139648446742556) (lf 12819095695) (lf 12819095695)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 630578719991365640) (lf 16577781927) (lf 16577781927)) (lf 3342681))) (node (node (node (lf 4630618117) (lf 954849988058832926) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 8264916056523206393896) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 698134917183275016) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1044912086343942156) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552966797) (lf 954873077803057219) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 6715425585324827770924) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056403) (lf 137998642118676) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 882795692287361060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30238650327047) (lf 6641611578635998052380) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074925) (lf 9298023799943902789678) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 107760394633284) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1153051260133146692) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 6715389548831227346974) (lf 1368227) (lf 1368227)) (node (lf 15503909065) (lf 117659958689846) (lf 15503909065) (lf 15503909065)) (node (lf 1925227) (lf 7231862342004387381256) (lf 1925227) (lf 1925227)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 8264952085320225423400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632852) (lf 1062934733338279944) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 882783596854050830) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480967) (lf 14228414548) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002337) (lf 9076861023945032040484) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118209782145171) (lf 7084369465202851627036) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 130852286480464) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 1099005860212703320) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436549) (lf 7527082316872943042590) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 9371864829330008408128) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 1062924286098341896) (lf 16980484331) (lf 16980484331)) (lf 3285391))) (node (node (node (lf 9740205152082650513412) (lf 11677319203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 7896107275837910876200) (lf 1433647) (lf 1433647)) (node (lf 12618104422856315822162) (lf 882790748511567884) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13798732086116386390070) (lf 81369229623316) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10134659219) (lf 6346391615862070296604) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 8265060173910305767468) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376054815) (lf 140748495478820) (lf 6376054815) (lf 6376054815)) (node (lf 3391749) (lf 9003056034351061729318) (lf 3391749) (lf 3391749))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 17181450430) (lf 9298023803242437673012) (lf 17181450430) (lf 17181450430)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195211)) (node (node (lf 100617059360903) (lf 9371810767442782191646) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 1153049057083326472) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 9371954882630858309662) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097415308) (lf 117661971955796) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718383) (lf 1107962482066391052) (lf 17114718383) (lf 17114718383))) (node (node (lf 1946263563) (lf 918839882200670272) (lf 1946263563) (lf 1946263563)) (node (lf 532525) (lf 138549740404776) (lf 532525) (lf 532525)) (node (lf 680011) (lf 137998239465486) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 9076861016248450646038) (lf 2089211) (lf 2089211))) (node (node (lf 14295474325) (lf 9371702679952213475356) (lf 14295474325) (lf 14295474325)) (node (lf 2056383) (lf 9371756733043346669614) (lf 2056383) (lf 2056383)) (node (lf 140752589668572) (lf 138004279394360) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 1044942872669454404) (lf 3440925) (lf 3440925))) (node (node (lf 15100797085) (lf 6641584558137745408030) (lf 15100797085) (lf 15100797085)) (node (lf 125908377247941) (lf 9298023804341949300790) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 9076428662987640897544) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473755))) (node (node (node (lf 78582687194285503361908741) (lf 10940039198) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1044928033423917192) (lf 6715398561528040243240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916691) (lf 738675560167014408) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 140746884317196) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828892453707914) (lf 954875276826345507) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864341) (lf 7822230229749414133804) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956932425629850) (lf 140754333892628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 1044925280483409956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10256777044238822162438) (lf 7822203199355556839452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 109962840309806) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1062957274601717828) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 134148203937872) (lf 3260711) (lf 3260711))) (node (node (lf 55528894275589) (lf 7822194193255813709854) (lf 55528894275589) (lf 55528894275589)) (node (lf 1892487) (lf 139650191573046) (lf 1892487) (lf 1892487)) (node (lf 16040960235) (lf 9002749773083725561864) (lf 16040960235) (lf 16040960235)) (lf 3228009))) (node (node (node (lf 2617368583) (lf 918828887084392492) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 7896026211044618059816) (lf 3020201997) (lf 3020201997)) (node (lf 121510330671253) (lf 1130537656016338952) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1098956382189060110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1006739465) (lf 14362001475) (lf 1006739465) (lf 1006739465)) (node (lf 65424767508503) (lf 7896071249239915102252) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804045) (lf 90165322481691) (lf 14832804045) (lf 14832804045)) (node (lf 17249050849) (lf 1107976775717552166) (lf 17249050849) (lf 17249050849))) (node (node (lf 7896026205551422750854) (lf 100066027552796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114341567) (lf 139649654702126) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 17181139024) (lf 7852564517) (lf 7852564517)) (node (lf 3375425) (lf 1108019656671527000) (lf 3375425) (lf 3375425))) (node (node (lf 8412526040113556504708) (lf 7084369466302363254814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 9298113881832055013440) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639725) (lf 8560172030501967134728) (lf 139104127639725) (lf 139104127639725)) (lf 3195253))) (node (node (node (lf 13490004101) (lf 1135002771931029550) (lf 13490004101) (lf 13490004101)) (node (lf 7449468943) (lf 7822338313941447966760) (lf 7449468943) (lf 7449468943)) (node (lf 14430134423) (lf 85221547114508) (lf 14430134423) (lf 14430134423)) (node (lf 140204310421719) (lf 1098959680724140052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14161436819) (lf 7526983236581629083676) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 116559775957036) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114603743) (lf 1130511269750145062) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 107757508788280) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038606860) (lf 7896125283639350624284) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1071986464089030764) (lf 7047274535) (lf 7047274535)) (lf 3440973)) (node (node (lf 8486322024707362447522) (lf 9371846796239801221150) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 117661166649416) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648386740300103726) (lf 639588118269378572) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3473789))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 9298077834343338311710) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 7896161338824648720460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958119) (lf 666609716033650700) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 12080144436) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 9371864816135868874792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 1130533258238197772) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 9076861015148939018260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801187861) (lf 9297870667660967264284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405158271937331240) (lf 9371909854331165917228) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1826975) (lf 1130531060959739942) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 134148203872312) (lf 3326217) (lf 3326217))) (node (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505150469) (lf 117659824472116) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577798375) (lf 140754334613612) (lf 16577798375) (lf 16577798375)) (lf 3359063))) (node (node (node (lf 1089541) (lf 774706001822973982) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 6641602578033813061672) (lf 3825541129) (lf 3825541129)) (node (lf 1958031) (lf 123159664394326) (lf 1958031) (lf 1958031)) (node (lf 140753462198504) (lf 1153029266142167052) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 42334217805837) (lf 12885426211) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 7527055302971760164908) (lf 12148170899) (lf 12148170899)) (node (lf 2056413) (lf 1130493676355878932) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 9002758795676143108132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 117108525670533) (lf 7379472334386467536924) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 9297978763947629002798) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 138005084799032) (lf 827427) (lf 827427)) (node (lf 3408159) (lf 1044942872669519940) (lf 3408159) (lf 3408159))) (node (node (lf 1843393) (lf 7895963155152276619294) (lf 1843393) (lf 1843393)) (node (lf 954875284611965060) (lf 8265060179407863906358) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621353596925313064) (lf 639585919246123016) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 1144001175226966046) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 7895990182247599030312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 1130511267736879112) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 666610813934665742) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080497671) (lf 13690830915) (lf 2080497671) (lf 2080497671)) (node (lf 134702322573477) (lf 7084369473998944649260) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321693) (lf 137998776336406) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953199) (lf 140748494864420) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546503) (lf 7084360458003596869660) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 9298077843139431333934) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 1108013059601662032) (lf 3424565) (lf 3424565))) (node (node (lf 95119098552453) (lf 7084333437505344225310) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 9298059838636526469184) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 8560036922513145774088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244397))) (node (node (node (lf 10134610055) (lf 11544059948) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125925) (lf 7822284270745919422504) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098995421161226388) (lf 698139315498287116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 1044913185855504398) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 663567) (lf 1144037461594194016) (lf 663567) (lf 663567)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 1044925283906158628) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 91265371340838) (lf 3187075) (lf 3187075))) (node (node (lf 10067542152) (lf 7822284264148849655836) (lf 10067542152) (lf 10067542152)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 138004682096728) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1153055660595642472) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 9371765731446508404766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328511995280900106) (lf 123158187999296) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16980484301) (lf 1098953083654373384) (lf 16980484301) (lf 16980484301)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 711654507528044572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 9298113863140357341214) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 117661435084876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 738667310608580620) (lf 1958063) (lf 1958063))) (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 9371900844932887904296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549287205854937160) (lf 1130485979371716622) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280234678) (lf 82469278318614) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12147925139) (lf 7084306414808068325404) (lf 12147925139) (lf 12147925139)) (node (lf 1007677) (lf 138550008840236) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1130538757541249062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211543) (lf 134148203937848) (lf 3211543) (lf 3211543))) (node (node (lf 10551960982613777399830) (lf 123155772080156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 139650057355316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 6124949611188743929864) (lf 1958119) (lf 1958119)) (lf 3211609))) (node (node (node (lf 4630585349) (lf 900806791725080606) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 7527046293573482151976) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 139653010145376) (lf 6510223437) (lf 6510223437)) (node (lf 17181819112) (lf 1098955282677628940) (lf 17181819112) (lf 17181819112))) (node (node (lf 95118293049477) (lf 1135012667535679552) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308920467) (lf 95669054717996) (lf 16308920467) (lf 16308920467)) (node (lf 2056415) (lf 85222083919892) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 1044925280483213348) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 7896071250339426730030) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 138001863278660) (lf 876611) (lf 876611)) (node (lf 3195173) (lf 140750642413636) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 9371702681051725103134) (lf 352291) (lf 352291)) (node (lf 1761481) (lf 116560447045686) (lf 1761481) (lf 1761481)) (node (lf 15638241449) (lf 1152999579059339272) (lf 15638241449) (lf 15638241449)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 1134999476013858856) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 9371729708147047514152) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 137997836812296) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 747675607227482126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671480971) (lf 963886874261880899) (lf 10671480971) (lf 10671480971)) (node (lf 134152566751380) (lf 7896026213243641315372) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389369933) (lf 1130537656955863062) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 1107975676206186532) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14429642887) (lf 98966515908636) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 9371900848231422787630) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 138004279394384) (lf 7852597349) (lf 7852597349)) (node (lf 3227961) (lf 1108019656671526992) (lf 3227961) (lf 3227961))) (node (node (lf 125905424130181) (lf 9371729702649489375262) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333810761) (lf 8265060184905422045248) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792429645) (lf 74772159856648) (lf 68726792429645) (lf 68726792429645)) (lf 3211631))) (node (node (node (lf 1237127) (lf 918829986596020270) (lf 1237127) (lf 1237127)) (node (lf 129753983303820) (lf 9371810772940340330536) (lf 129753983303820) (lf 129753983303820)) (node (lf 65426915254355) (lf 747682759690207244) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975260759) (lf 140747018534926) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 663561) (lf 1144052854756982908) (lf 663561) (lf 663561)) (node (lf 135801968320663) (lf 9371846803936382615596) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 1071946881670430756) (lf 8523620447) (lf 8523620447)) (node (lf 3285391) (lf 1044926379995103270) (lf 3285391) (lf 3285391))) (node (node (lf 1302683) (lf 9298023790048298139676) (lf 1302683) (lf 1302683)) (node (lf 4362592313) (lf 7896071253637961613364) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 17180876888) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 127005338443943) (lf 8265006123018195828766) (lf 127005338443943) (lf 127005338443943)) (node (lf 1925323) (lf 139650862661696) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 1098953083654438920) (lf 139104127590573) (lf 139104127590573)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 954848888547205148) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 9371909846634584522782) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062962225558880396) (lf 138552156323916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 76971183112204) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 900825483422752832) (lf 13624270987) (lf 13624270987)) (node (lf 385065) (lf 123156577386536) (lf 385065) (lf 385065)) (node (lf 761931) (lf 1130511268139532302) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1098960780235833366) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 8264898035527627112476) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 7527082325669036064814) (lf 1564851) (lf 1564851)) (node (lf 1585320401323098192) (lf 16844980280) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326231) (lf 1108015258624950328) (lf 3326231) (lf 3326231))) (node (node (lf 14966579343) (lf 9372080982320913285148) (lf 14966579343) (lf 14966579343)) (node (lf 112713432342661) (lf 7822284278442500816950) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892519) (lf 630578720528236552) (lf 1892519) (lf 1892519)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 963857187447791646) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 94569274638376) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839167571) (lf 1130480481410842632) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1062926485121859596) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907278172292) (lf 13422362691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286613) (lf 7084360466799689891884) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728667) (lf 1130531059751780372) (lf 1728667) (lf 1728667)) (node (lf 1153060609606975724) (lf 882795692824231972) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 47830836371463) (lf 7084333436405832597532) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074909) (lf 9371810776238875213870) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 138001863344196) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 1153055658179723332) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 7084324430306089467934) (lf 1400995) (lf 1400995)) (node (lf 14430052487) (lf 123157516910646) (lf 14430052487) (lf 14430052487)) (node (lf 7449976939) (lf 738665111048454152) (lf 7449976939) (lf 7449976939)) (lf 3342691))) (node (node (node (lf 1543577607) (lf 864785697394393132) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 98967321215016) (lf 1417261) (lf 1417261)) (node (lf 134704470319301) (lf 1130533257969762312) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 78070694739982) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222791) (lf 14227767363) (lf 11745222791) (lf 11745222791)) (node (lf 65425170178103) (lf 7379562415175108132908) (lf 65425170178103) (lf 65425170178103)) (node (lf 15101305037) (lf 137999715598372) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002305) (lf 1153055656032239652) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 100615985488007) (lf 7527091322972686172188) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 9298167915131978907694) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 138004682096720) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 1108013059601662040) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113757855906) (lf 98966650126366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532535098593321028) (lf 7896161332227578953792) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15906726093) (lf 140746615619592) (lf 15906726093) (lf 15906726093)) (lf 3309935))) (node (node (node (lf 11342520455) (lf 11678277678) (lf 11342520455) (lf 11342520455)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (node (lf 12617996333166656897046) (lf 1130511268005314572) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13798732086116386258998) (lf 1107966880112902164) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12013707411) (lf 6641539521041959993372) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 112161729380396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523603999) (lf 140754334023716) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 9076843010646034153510) (lf 3416479) (lf 3416479))) (node (node (lf 10478020865789331144716) (lf 9298059818845317169180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 9371810779537410097204) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 127005875364007) (lf 7527172388865490616350) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 9298077857433082495048) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 138549069316126) (lf 7046766629) (lf 7046766629)) (node (lf 1958091) (lf 123159530176596) (lf 1958091) (lf 1958091)) (node (lf 16040960233) (lf 882782498147827724) (lf 16040960233) (lf 16040960233))) (node (node (lf 5167489029) (lf 954868679756505152) (lf 5167489029) (lf 5167489029)) (node (lf 532521) (lf 139649252048936) (lf 532521) (lf 532521)) (node (lf 104576584825608356753915930) (lf 1130531059349127182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 747687701855387684) (lf 2056435) (lf 2056435))) (node (node (lf 12147925125) (lf 6420241642551826022428) (lf 12147925125) (lf 12147925125)) (node (lf 1466539) (lf 7084369475098456277038) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 129752774836280) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 1062957271447371844) (lf 3473693) (lf 3473693))) (node (node (lf 1581215) (lf 6715371534432717832222) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 9371810780636921724982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353597059760168) (lf 1152998479547695112) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 7084333443002902364200) (lf 127554691580040) (lf 127554691580040)) (node (lf 16309215443) (lf 1130493675550572552) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 9003056020057410568204) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046286980775231620) (lf 954875276826345539) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1062939679261327396) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044239291965446) (lf 7895990175650529263644) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 9371846805035894243374) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1130533261996294212) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 135247849783376) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 7895981169550786134046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200129670) (lf 9372080996614564446262) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906726091) (lf 747672308692598792) (lf 15906726091) (lf 15906726091)) (lf 3260777))) (node (node (node (lf 2617434119) (lf 954857684640227372) (lf 2617434119) (lf 2617434119)) (node (lf 7315234853) (lf 8264961092519480180776) (lf 7315234853) (lf 7315234853)) (node (lf 134704470204565) (lf 1130538755527983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 1107963581578018830) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 122893) (lf 1135024762163740739) (lf 122893) (lf 122893)) (node (lf 65424633258007) (lf 8265006130714777223212) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353237) (lf 90170356006948) (lf 16980353237) (lf 16980353237)) (node (lf 17249050817) (lf 140748628885542) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237141) (lf 9297978754052024352796) (lf 1237141) (lf 1237141)) (node (lf 12819292335) (lf 9372080992216517935150) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 17181925456) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 140753863868504) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 7527091324072197799966) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 9371900858127027437632) (lf 15638012041) (lf 15638012041)) (node (lf 130307900154029) (lf 9002893888271801679880) (lf 130307900154029) (lf 130307900154029)) (lf 3277173))) (node (node (node (lf 110512261111941) (lf 864790095440904244) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218744414351) (lf 7896125290236420390952) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577716439) (lf 137998105247756) (lf 16577716439) (lf 16577716439)) (node (lf 140204310421687) (lf 1107966880113098772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7748434236364146507923) (lf 7822131141761518780444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 9298113870836938735660) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 91269867634726) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 107758045659192) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 8265060165114212745244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 112162266251316) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231)) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 7822338308443889827870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 123158724870216) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 639588118806249484) (lf 17114718443) (lf 17114718443)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p32969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180425e862d08b61ac2876c7f30f6214ca875c1b5040143a63f887e0a1cf16241ed90e58aca16ca871c2271d55438676084271c9941862c19060a1bf18dc3578660a1bb189476350db8e0a1e8c39f8059035a3b1c3118ec10b02431286cc4831d15435e0d681e90b02188c76050d59f261c9a82ac251065519ee82a876a8cef19ec2948676a1a700bc86046b18d621982868c7f90f4e143a867c27903cd42ae8558740a1430b6415e90372141432e2be82d92142414486550cd8fe21bfc03a50cb8a9a168a864c7d90bf5431e015815f1ce5431613d81e6a187150c33050c186ee156c224838ea17f13ec0d450bb82a236dc6718cdf08fa120485d8ebd07aa0ebc5d150bd87ba411a85dcbaf07b640745d183e9091612f426b8bb6a16f0acc333502589de0d2481147dd887212123c6cebb00ca02042cb83bf08da06d41028599216e123c3c787910f1a1fcc3ea87f10fba1efc386901b1d82109c30a8e4d02ca39cc8128e8b00b603cc09e82dd1d8a42e4761854f057a194429485a2a17318dc2b78548a16f020403d8447075615bc761844d216b059473950b188960e3a001c00307aa3aea001c7e10e1a15ec85886790a46168c3e087a30e0a015c09e800300e942ce0178074a16311c475d50af808e42b60c0906aa1571d6c3e1859e805300b40148e0ca1531e8c38250a78b260be603283be85ef0bdc18b82f8a14b00fc83a503b835640ea851c66105521992850c1ad2135427e0d682db042e07a482885a4a13b079c82cd05900e9426e2be805f03d142660d680f305b207a409e873d212f1f543895095839604ac1694fbf80e23efa849c14b0a061212848c11d09c21192847c5050c161b227e6c3671f994236199832d065e2b0a335c4a709420d8c36646658cd614e4332508b8ae60772844c4590979421e04780b6a10b18dc33150838c6e15bc331508186c20d94101507f8ae607740898129004a02ac1d6507d86be0bc283dc547004906fe0d5803304c606fa83cc129059d41de04780daa0eb023c05d46938d3a1a6c371468f8d1e14fc3495073836a41c62ca8202a0df0d647e8480989aa135c1d642e585ca20243a4c7ef0e9141b61368273049602e2835c08f017141a60b9816d0171419e21d8642a0cb1fcc3ee5063836e092c012506185b607a282fc04f08c91f7e39987d50fbd4176152832aa0b706d42c88548a0b31d9437f505780c240d26cec0ed01de3672397c72f20ab1fcc38050538b42079c828c7650f71413e3f886fea09b0924143504b9a4e0ae465d504988a21fec3c2c7ef0f09411e02283aa8fef152434f863d09791bde3fb86f7208b1e9c288504386ee0e32820c1ab037d1a9e34b86a68d4b1a5c352503d8d3e40f281fc3770aa20f141c6503d8c7212f281dc2b90aa600dc0e050398aa20f242d15037860a1ce43f8874aa06b092404a80daa067197435c50318296140c0cc40c18a120da436740bd817a004c060502f89ba0e4c20a502d8cb2194c2a44497867a174435544078f561eb43b144038806125c203502b86ba1b3a814c1690a2211340bd46bb89c61aea813c69b0d721aec31b85690a911bae02783a68dd3003c37586e8a04b058c12050238a261b0c810c8030f493ec600480011f61407e1b39002a03b15941d2501b8af2169280cc553037d405e1b186caa02b115c22d84bca027142c0d450118b160802377c09504fe036a373c74b0ea21b9c37787e10f7e19e429185a2a01f0ab4195500d89ba1062805c2a505e540267f5874c830f05b40c350079ee22604802c0a5125d400e34e86d0a0031f543a84fff836601440124ffd887212f27fdc2c706553fe62b5840d07593fde1d483ab1feb137425e4ff19fe2168a7f9c7f30e113fc67f587ba9fdf15cc02883a89fdb1e8c3b74fb58896001c0008fb49fd71fcc39747378c6e1a4207bc0f706551bce3798736813305cc04c4fb5891e3ed43c787f301461c240844fb1891e3ec41c74fe98faa1e427dcc2bd17051c967dc87249fcf163c2cb82889fcb135c7f1c3e908293f860e380249faf3f5c3924fdf8bee0a3237ec7250dfa1e942894fdd8d3a080c2c885950da13f6e0da82029fb303641464fd7900a1e927eac111024200927e9c0d91fa309241464fcf89ba118a7e6c69d0a0a18743674fcb836a165c1014fc9887211a27e3c7d50e151f1e3f387c69f8b18dc3304fc38d361aea7e0c7f30ed53efe2cb82008f0f20143c34fbd9f261e9a7ddcf7d0f4d3ee640287f49f5f3ebc4fa81a312113ebe0cf8fae9f6f1dbc3d187349f6b0024000838b1f67123c7d8c76b0fe61e3a7d7c19b12e11b2e34e86ca9f5b1dac3f987ba9f571d1c3f787fa9f5309241444fa78a6a1a327d2c6f90ffd3e8e04d8fa18b923e6a7cfc31f05213e760db81b906553e6e124826e9f331a6c2f986bc9f0f1a5c7c34f979f120dc27cac75f1f271fe438d4f91838a09aa23cc43708f13e3e1528f8d84920caa7c5c16909a605ea7c4cf7d0ebd3e1e26986a89f0b15bc1d547658fe21ce237dc6fb0ec93e0e07a80249f0310e42324f7f839608f27bec7f90fed3dee3ae8f79900a1c927bbc80b0e531eb43944803900a200a7bac09b04dd3dce40188050eb91be637c87209ee302840518af69edf05a4263833102f53db60b584f1068e063a28bc3eb0825145628b84950a293dae2e383250979) (ReplayFast.packedGroup 6 0x65e26e846482133af42c481090782065c31985b2832f080c7628eab032e3a8475e858902120f0433b8065077e0b8423685830a5a3b0c31a86790fd21f5439e81ad040a07a40f2805d04f64382101c52d1d7a19dc10186b08c6719dc2968ebd04071594101452d9d56065c7508ebd0b1204241e0867700ca0efc170846d035a158c2d982050ed63b142c1863300ba39342138ec104f607943a0875b0fb21fb42fd852d0cf118ce75e858902120f0433b8065077e3aac0cb8ea105c213fc2b185b3040a1dac76286d10e721fc43a5846d0b061d043ad87ed0cf218cc0b18485087242dc182476b9d7a158c358cec7032e3a8475e858902120f0433b8065077e120c745805f0b66081475582e121ae188c7d8876a8cef065c6db8ebd02123aec1e58eb5046e439a290c677204a0c1a16bc4ef2045065e08483c11d7a16240cb8521046616cc2b1820382ca33720cbcebd0b1204241e08071077e06d46718db71d760f2c75a8565032e180420f860f20b6080c21f82d50d020ab43588642832f36dc0848ebb07963ad475581971d7a16240da807105aa080c6db90ff1d7a04241e0858900e20efc27f81b519c6337c21080d122060b5a3f0c45d02cd065e7608ebd1b6e042475d83cb1d6a439c102856500e20f042c483bf09fe11b46718cdf032e3b142bf8fb90d623b0c31a86790fc21fc43a58305057a39cc02783ab08ba3ff27dccdb7084243fa358cebb1d7a36dc08483cb1d6a0f042c483bf09fe338c66f86b1090a12f422d90ba8d63159425184390c7219841d5901d0096179c20c41979d7a042475d83cb1d6a15941e0858900e20efc27f8ce319be11ec3588197085212941f483a920be40720cbcebd02120f2c75a8565078201c40cb90e68d6315940da86b1217216fc2eb84bd08b64072005c57f00153ec631186251f611f163f987c48fc70fa425e47d1842a0b6c81b86d08eab1f9c3e84717a13242d2389c8050eaa0c52005c5b70cf21f8c3f687f30eb61ec438b8533001604f2381c7130faa1c0a0cbcce319be03a40cb8e0c821304240358e4d00ca038c6db4fb581e6112c01c810a9f633b042db8ebe8e1306b410890ce88d713ec28e42ed8c6e1a2a084cebd021236dc0b1858907be0efc2368e8b1d761c24755808308d60114020803f1d6a39cc70683771f6a0bb2384ce8b1d7616241ef83bf00f605941198ea100be3aac170820509fe11b41ef8ce319be39cc3848fb12132158c762851f0a56160423d818b1d823ad420f8ff69f6308141198ea100be160c84c4cdd9d763ad4739844b1d563b0c16984671f7111ae16a82d908d50bb6176818a8e1339cc75587091d851e3e0da8fbe8ed71d04760875b0b0209ec864470985a61c22235cea1036a4042233c467094611aa291c44b0072123c3c787930fe61e8c3b587eb071e148c33c4709857a2dea380c5630b6514862c5823307c243920c5c039089603cc1c7813d0ed21fc438641099d7a3aac11382d70316338c66f810900b201547508e4d036a023c2128421220643ba1c6c3af02b904260c581091d160e3428f852100ea1c1c3ad87d901c639340c99077084e09d42fd8ec08213062c75d838d0a46147c02b80750e021c1c38287f30eb61e8c3b587090fda1cfc2938ea102123b14238876f85ba19e2293c5270a3e0e2e16c81e88213038c726838d0b12062c2a5852519c6337c0da90f31d6a155c2ad8ebf1d8618dc2a4876f1ce6112c079838b0212042c1fa8175056602f42ee86628edf038c7268047030242b42ef90868e37012c87e470b87d210a2368c1ad20c10e36882802885c30b6c16c90d91d890b5e0748e0c856f16dc2e9420181e604f20c5d0e319c6337c66e82011d8a0b8402c805700aa03a47508e8b1c9a38340da808f1d563aec0c9907705020a1421084250da2440c75a838d0ede1dac3b687a30fe61f543a9878f0e16062c73980471f05062e003800108963ec4084810b092605d415b850b098e06a40be836d0e360c1c3fc82d70ce61c9c0c58a2085c3080476290f51d420b8401490590b0606b40f482db1d550b8687f910504023b1487a8ea10b0606b41708e8b032641dc13a909c85c344142c181ad05c241640f450f581d2383487a91058b12338c66f8027005e00ac75a8e730aca0f6c1d483ab081e102c1df84590bf943d687f80e91c1a06d46718cdf011e108421291031d6a01d438087f321ea3aea881c56500960f6c1d483ab081e0094880c43d097943fe0718e4ca1fb10441d450fb80ae01d2879d0f321cd43e60748e0d005e00ac75a8e7321bb10448564201a1ba080287bc40f081612f2100c58719c6337c07180e91c9a3834100802f00563ad473983db215a0efc207840b084a436e23d84bc84030804750805921b601d22fec4ff0979080675f8587036a3aec2fe820121ce0bbc75a8e8b005e015c03a87010fe643d63b5838c8bfb3aec0da858719c6337c07180e91c9a38348798eb5005e0e343b7876b0f461fcc3eb870100ea015c74582ef0906080c213868f04ea3b0435f85b70bf90e36017837701d238341c6838f07ea112c8568e72a1e715941ed8196a15b011c07190ad1c9943c60c080470171065e04781b500960ea41d58025081e102c21e84bd09fe065c83b850503d61a3a877ceb505db155c86e8ebe85d30ba4176832a8d6318dc0da90b907de)) (q (ReplayFast.packedGroup 6 0x6d40fe41dd836607720edc1b303b5075e0d981d683b306cc0ec41fb836a07ea2e3c6a10b8d1ae634d86b88d6f1a6c35b46b58d361ad2158c1b9056106660b781988c671a6c35e45a3867e3e1a2a7c5050f6114862c9863281831a74060430780e23f2a0f4c4e31f31062e2be80f0826b0c7c18c82f28213050401240f187921fb2000c00302c60002003c57d035a1e0c0f440019d76000474580f100b6393418385970006018c29084271d820efc27f8eab021215e41148cdf0006338c0038eb508b63b0c2a7859f0f7e1f543a88305057a42d2003c10907923372000c1091d563a2c07883070b2e000c0318521077e0b747628ebb08f6016c72684271d8215e427f8229000e000466f8ce3026a062c1e48e731d6a116c2d18ec30b3e113415e87bb1fe6042a09ace8b01e20c1c00180630a42016c72682d51f96036409a89fa8a433a2c078805b1c9a109c760800307ba3ad475d83c119ba3aaa100c4a5085103c675d8003216a338c0018cdf01e20f04183859700c60efc27f810907923ad422d8ec30a420114755846d1d16080415e87150f461d4c38b82050609116e022856f217a0ea422d84570fc51c5e00186e780c6020a290c0030a4242d22dac60f0c551486183800300c6042416a8fcb0a4215e43b545218202148474580f107820c1c2cb800300c60efc27f810907923ad475582dd1d8a11ec2d182d50f1e3f2c13a8205008a06d42cf87b90fe21f343b585f70bf610a42da84a507d242e423283a68b47000c0228cdf19c6152c2d187e307511486183800305aa1e3c2cb806301e20f041df8eab1d160b74762847b1f9609d4102810907923ad402284ff036a337c67182850842034476084bd004a15e407f863f0b46167c3dc87f10f9a17ec2da85b70a4215222d1c0030212152c2a790bd08b63b0a183c0031d163a8402f81090afa3aac078821707823aec38b8307000503c675d8e8b0006042475580f11d4206b42be821705b2426c3a0875b0f2a1f0c81c85a31d6a152c1ee90bd088e123c183c46d08e2429c762418b82ca000a078ceab0316165c0018065077e11b408482291d1629dc0788ec50af60b743738ba3060e1c360f5852385322cf2078c1091d76000c1148a7700f6165c03283bf08da3a2c2cc8ce319be03c47e5878d1d6a183c760901b0f7e18bc31587d50f223af2078ca7705aa07ac59e8299052a0c1c575874b0fe20ba4386906301e204f20c5ceab1d76000c04083dd1d6a337476081b500063ad41bb8fbf05aa042475d8e8b03163b142bd84710a4642d266ec1090452000c2bc87ed2169062e0848ebb1d1606d47df82d51d6a15447638377000605947398cdd031618dc23682e09d7f183c317470580721c1275ec48f088e112402a8ec299c3084c670471b8ad61c6a706c35f1f1d1c8639083150f5a1d62175c21705d536de1f4841885c316341704ce1835a09ec82947ed807240e47d687048fb3085c8504783a0a2168a39fc4510e731e9c383c7f90f051c161bb855121611c0e81e84bd01f6111237fc01f02591b4607c84bc8a4315ac75f438f88ba42221c5c377071d0bbe0d681e885d706b42be838a85c31b1c345413f80da06d4177907080ab15a486f40039b6e3aec001846d02120f54115859919c23aac12080551d16120c76282eb0f1e3a8402c82e10da21d043ad813e85d73aac02a81511d1504fe2bd86e70f2a1f0c3f6848f0922406c260852080ab04241ea822b00ae015475081ad0afa0b8486581e91d7e1ce487c90cc80ab015c236810907aa08ac0da8fbf05aa0154739813f00ea3af40178eb4827f0b5402b810908da0f541158ce10e0e1c1437f875b0f461fc43ca87c30fda1d4c386848f0922406c183813f09820dbc278852120463b143438a9e80ab015c0148703040100a60158074800704246db8ebb07aa1664755824120220f8c175804f00063a2c03780f50052016402a8ea11c9a06d42cb81ff0e130344012402981ea01bc08480291d8a15ec384909f1d411c2602781b50b2e07fc01280d121fd00a6084822b1ffa3a8401490c700e900a6084822b0e0e1c143ad87a30f861cfc80d870921c1000e08483d50456015c7068ea1036a3efc03887d905aa3b14014904f0005383608483d50456432c75f80e921ba38323ecc593021208ac0da807103fe00a4383875b0f86406c3b54029809e0424115807501c600a4726808f084a009407c87d885d704242cc8ebb1b6e09041ea8ce319be39cc0b3806f20be016402a8ea11c9a06d47df859703fe09fc173c2eb05ce0caa82fc06f0056042411580750e0e1c143ad87a30f861cfc80d8ec10b1e109c72687091d4241660da860f03fd404675d8db70212166412083d5045629d482c8e8b00de057c1df8e730b2e00ac7508059202141662388ec50b260efc03590fea06f06b48625011821208ac03a87070e0a1d6c3d187c30e7e406c8088ec1204b163c1df5011821201c40358ea10e1239327fec1b505de3efa384c57d0e113fde04984bc9f7315442bc85a09f63114c86887829d7b013c0da8ce319be038c0748e4d1c1a01a404790ad004a103c20580f90bf91f666718cdf01d2383487b90ac8f6f15ec2d047b18c3a407a3b5c60f1d8111fe23f90da8d631d04299875b0f6d19de21284bc8c6701bc24183be8a5b17ec29987cf0fe61ec2101c05f2131) (ReplayFast.packedGroup 6 0x1192160c33905821aa287ec4d921f9440e2b783a883fb16440fe510190061b0a87fc43d01fd43f636e90daa1f315b40ed50f5867e134c2e486aaa1e7046c16750ef838a4394357826ca1cb071416650e387721522870c645059d437e0348024a1bb01dc12050db8bd23f0a86cc7ff0eb6143286bc3550d8243467bb81909f5740f433342c19f560b02867c2d1219b0c7c13650cb863209b2864c7591015431e3c28450a18b19cc360471f8e3e10020bfc10702fd1c7e3bf871e8ffb15c40eb44058ffa1dfc20250bb88ca118402787d4a16f04bc85ac66d05e942c60f582868067157c0194fb3889600e47d9838aa15b010c0ec480587be20127b4d03905763da27dbc03b20723edc8604185808e04b40b68185097940fe034903e9d43113c7504ffb802602547fd81daa06701a481947e780560f2c3f350a1809207627a5c5731e95427e11881daa13b0cac31d82b0a10315cc0289080a13701342b882c903b5426602583a6a11f15cc02883ac9fe31f0428f4f638aa615e47f880329e9701441d54df79ec60702175c2eb1bee03bc7a54cdd809e3372844c2312111422e2b28f5a8cef108433b50378b0240da82fc181210d40e615d855d0381402609182ce87d70fac2e34f69a0120c127b1d05f02153d6e1ed83a89e67165c0ff4f1787f6105c51740338066097482042ef80be0b641774efb8ae2076a76ac2a506be0bd274ec4a109093a1e0918f809ce3051407f4e438ace07626c2c4390bf9360e26e8db68ee300ec2af87e705721dc437981c08fcf112c1c542eb82c60bac73880e71e950bae8458e43007e018417580831b063bec1e083dd07be3ccc7b182130fcd360e030908b1c8600fc175808f036a165c3c7802503fe0d7c3f7c2ab05e90bae0408f5b2116390c78b803f1d3a0bac76a82051b061d343a590011fd61d943df8e871b0a3d8c1198efb00be078c13d87ee9b0b361476a4e8780c20b5416c8efb0dce40fc7b18f690aa615e42cf4d839daa08146c182d51d0e0b647b182331df53a1e76a820500c216642a98239207e3da42bc859f0f763fac6c2c7171d0d360e18282b91d0d0bae102808f00c236146c1822f046a3c5c77d8f6300be15f417587650f7240e479985731ffe0f7485e8421084a3fbc26e9100a11703b47a550898b16159c840d0eb03fe076c70681d8a0ff15cc0ed50718ae60762833c03906ee03cc3da8fb4a0c313fc3854e8782ca3a1a82fcfc70e65416602283e10105414e17b82d914b9414601d85530b421eec7e08feb208641041fa825721491fbe2138f688fcf15f43f387bb0f723f043b28f5b0e0a3a1c0b08f171d763a7220ec57d0fdd105e20b84a50839413e2f5862aa07f0a1481dc5911fb540ce14287c28fe31fc43ed5031888618fc07f502b8f4a1442814c35706e9408e288901b8eae1e9a80cc2a5059540462ca81fe9fe706041694fdd855a1daa7e5c8070d853efe12885489f5b0a3418f824f004a03fc7ccc4ab096610a27c7c78d1d8d3e1e13e85fa9ed7117c1d64ec78a0e06622e2c5c501220952762c14300493b0e1fc903e9d830fa42094ebd86c60caa75dc05f05d53ad63ba87189d5b135423147ef8fde0172170c63705c13aae7e08ea58f76147a003c551000d3a8e307862c8fb700d43ed4ea18ab60e2a74fc50706c20662745c0451ce715941d44e4d88520fa404980b88dcf08cc3734ce3836a00923e6c7cd1d5e084c74f45a788c612cc20a45a58b22416228fc5a70a3e1692670c56b1b6d337e7568ec9042e3a8a66ec45f1f09201603287aa8ff314240cc47f387da026217dc31f05f51fc67d687e68fdf41443f347ed8fce154401c87bb1f820e2a3f4c3f10851017602e82790afa079a3f3c5510b411f6e1fd903e8fab15ac1d447d187e200923e6c229041e3a923e1c59103fd1ed67e3800e8f671d542fd47ad8b2e0efa3d5c589077d1e8e263902888b70f7422d47a1836641fa3cfc57d19c11e7602c87d08f37085c8654799836a3f723cbc6a11ed5149e02f8526835706ac80c44978d2e125a3b3c69b206505ee0b4817a832305ac0c846ad8d2e1ab20e1c1ab038507060d581c082fb05a40be417f82d205fa0bbc16902ed05e60b4817887130ddc1c4439186ee0e420c7c16b031d06360b5818c83c706b40f141e7835a079a0f2c1ad03c91b1634c86c48d831a6436046a98d2e1aa2355c6970d551b0e34c86c28e0b0f24382472b8ece1caa391c7670e451d663d687588eb71eb43d546ed8eb61bb23a1c7a30e851bc63d186f08f271e8c3c947158f461c523bfc7db0efd1dce3ed87728e8f1fbc3a347578ff21d5a37ac7f90de900f63fc803c8ef71fe43bd4775900a1dd23cac7d50fd10f9e3f383e68f031f9c3c047458fe61d12123c7f3048d1b963f886e48a671ed429947918f6614ca24fc7a1093d1de63cd849e8eef1e7424f47758f2e127a3acc79f093d1d5e3cc849e87cf1ddc1f347458eea0f9a3a1c77907cd0c563ac83148deb1d5c18a42478e86091a376c745048d00f637a803c801f1bb400746e58dca003a378c6f1001d1e360da90808f0706cc845476b8d3e419a0dfc559037d1d4634e908e8e8305bc81846bb8d361aea38bc22320751bbe34e902a8d9f01a437740ff82e203fa321c69f0c8509560db82548d931a7436446cd8d3a1b3235ec69d0d9d07fe0da81fe83fb))) (q (q (ReplayFast.packedGroup 6 0x1fe030807e98eb153410c85a098e3134c19f86aa98d73dec1b84c6780e23cca632c4bb096210a23dac36d0351042e3da810a8fdb32cc03280328b4b14ec0124033996631940da817102e600cc03d8024806731942d28cb318ca06d469e817102da35743f68205045e00cc63c8c6b1902322463a8c710076154c1e28fb90f763f047f5838b03821c5c22382b318ce01040964c79996631940da8d3d1aba1fb4102822f01da00ce63c8d2d1aaa353400080330af2154461a47ed9aba12ec2548cb318ca06d469e8415064a05c40b6817319b21fb463c8d4d004a010c1358001043e242c673c0a3145d1fb66598c65036a05c40b987ed008600923f6ccb318ca35740da8d3d19ce01040768c8118ea0f143f64ce782e205cc0124cd999ce33646a04ce78086465266cc1b51a7a33646be83c5190209746734d7d836a34f466c817102e6009402080ed0fdb31ac6408c8918ce087c2bc87ed089631f26aeccb318ca01fc2b082330b1632626a0cc7904ba000266cccd918e932661ef85b298cb0c9418d817302de319464c828901b532668cb8c65993203b46324d3d82e205cc022802498cb32640738c649a47183c1444cd984ba336264ccc791a3e037c64c4d1f864a0c6c0b9816f01b6344e213828899eb18946ae4cef89ee435a675c15102cd338e3128cf498c318946304cb39afa4632657c2271a3532a60269176986b3fac3dd859e90b70f3442d48498a8617d2408cfeb1d491f262de905a896f05c40b9907a838714f42fa407f80fe204425b8c55008633ac192826f038634f464287c91092354403d8f168f93086c68f44b780fe03a464241c3990a01148c4407f90220c9413784bb0952070c6be87c91952011420d84b700fe338c13083ff145e0a5c3078aa6896f12dc25480450082118c25d841b00861f241308cef07fe2b9c5788c3519660f0c6574c3582da24a41908c3499df0114671c0ed1a5932a6192826f102235f48c587c8986b041c1658aba8f9312ec2548c35008a010c020841b109246446338c75095212dc63e846308962bc2379c4270723038c64c41c399c6070c1138c7101d2070e8c68811008a338c67781c3230a086c68941c3864a20440218849095212ec022841b0082338c013826f038631ac07680008387086c0e183ff18e1070e2ab85b702da24a42e987c90f963fb437983910386041c6544cef99de086c6914ce39022009c6be8ce3230a097c2ac90410e621f1c8c38c59008a35028c3d1850ab2097c2db85d3231a01148c84ce3864a09bc25d84a906fa106c6719187231b30d48c5c0ed1891461e25484bb06fa106c0218849230e31aa677cc59008633ba671c557004e097c82087310f8e338c6448c59230f0ffc03d8a2e99c7155c1be85b719c546168c28051008a30f28c2cc45008633626bec0ef01d231e2699c4f122b5338e8c885d298df162c315485b87aa34ca408d19510220c941378171063605cc8c7885b19c60a2242dc84902e605bc8c38c6f10b635f413e80db1941216e8c3885b02e205cc1fe8d5504f6338c67f4c6fa30e05c40b98c8904f6338c637484990924614642484984ba09846754811a32a0c6c192826f2316465c143881102e205cc8c68849004946366378c6518d609e412f918690932044130832504de20448c59199109214ec25d84a90832216c8c69190a333462c25d84a9233610648cc519582e205cc8ca519b840a31bc103821318d6390c640519982e205cc130885b23220ff47ff8cff040e00028cbc17302de183c06d5195836600928c9c34706e1216e0b8817310b600928c8d19107fa0fe463a519198f20ffc6964811864a09bc0b88173004a32140d98ceb04ba05b4408918f0146216a8c7c4bb095210628c6c4bb0952463420c83a8a31b0f741ed823aa31705c40b98ce2a31303a462a518782e205cc4298024a30b097c635518383e208fa3b3c4df0ecd42062cb80712101029e053817ca30307ac11f517f8246059a8bec5d70bc615223b0c56b0ad211823a4c7490ec1170e35085c3097945ee0db81b5050d0e5e1cb83e2a2f313bc34c8169098e1d5a8bbc2c9229145d6127828ca2e717842ea8548a2e3195432d8548a2df13b42778be4a2db14fc29a8666a2d707ac83e823f063e188c1445169898e455a8afc3e922be104a8b3c4c722ae45967de8510a2c7131c8ab91619f7a144a8afc56f19ba0eac8aec0b1030d12b625984ad0909456e0c891599fae14428abc33b014205f28aac4ef09e227d28a9c1eb051545460f882f6a29f14d429e85f50c5545362738fc2a297046c16951498ae20772147c1ed046d0a2e14783190515451e0f582f6a28b40f422251438db244ee306913aa2631a1c898514196f60bf45d1513f823a118a89ec1eb026b04d4144513b86ce1af289cc10d226f110407f51358082020a899c4a30909448e03481fa8ff7448c3fd513182a20bd2897c35509ee1b0a896c3f1013144ae2b681d8a1c304048704fdf81863f7a0ebc56d03ad44a60eb91278ae215b43194497899e125a160c64f058144960808452a2471e1422a512183ea41f288fc5e50bb2152288ec3490d81446e19c864f0d51445e30e9116a233092488bc367051944560e282caa227071411b5111854a0b3a887c4ad08313e267c486a8a21b15ac1d5510b83e20bc2884c465220f12cc20c51058246) (ReplayFast.packedGroup 6 0x1a741248f8d1f5212c400187ed036a407c2e48ca1235a47548f2523b863e0b141355239819e00923ccc13f0f3201a43fc503fa07e1e640368198a46f026c6965235863e0c947df5233863e0b32918c0cd004948be0e68081048148b61548642a4570b34167804d03b148a626784d312fd3f4e1b38fd2a44f0fbc2e3522584923ea41468f9b04da06d40478069194207447c69223854e0092910c50902be06628e4c4dd072647242304cf5867a134c67a91c4a43f0a6c534521d89ca061a8f2c68523c9486e1278024a4330a24905828ca42f164c34852158d3a407c25e85930c7a11ec3484c81849e0a4225dc4a90976320420c521380960f8a908c11b05a13efe7ce8fbf0655483e1a3834313c12ab614c829d155948360249086a41701a48755209853e0a7451a5207a0e20b42902cb31052e29a2901c3ad07c5480681a90771f2147fe154832aa3fb03240c851fb8a7214d434851f985520b428fbd1bb05a147d61958f9d049a15228f9c04b075947c614f8299149147be1c98412a3db025412a51eb8a120da480151e98252061a8f3c6190a91479633f8548a3c707ac040823ea3c302041f151df849a0faa7cbc3431f2d477637d8370a3b716c431551d989ea06428ebc0b504dd475630983eaa3a702d47cd51d186c20caa8e7c1c51aba0b2a8e6c24d0b8d46ce2d891b2a39704e427a818ea39312cc20951c7839a09028e2c4d322ad470e152814905e9470614f8299053a2a6c5ac8b0d038a46aa8dfc39308cd46f60e68548a3770c7c13851b983020b2a8dbc601236b181c2a451b3810246c60e28240a35f13fc21451ad83a646ae124826ca353180c30485489ff705cc7fd42d78d320b5a63ac57d18e91fc61e287f0883b0f1420e40078792001a3d0c04f0f4133861f48ce088f313b423c467b98aa19ea898c3632261469e21c913e9ec7087c7b146ed835e1bb2123c1af048d0f9e1bc83e68e8b0de43a2474386f21d0a053c33b014d466627b9198a18b0d3c86251a589f61c2a8d1c4fb021534b619f8d2ca237135c6db50d38996446a750c3cb21a500e601c8ea0a13f159c84f405d842601728c5c507231510362b6840c8de715bc379507180a241c28d0c4e70d713a2e1f08e8a8f5b01c43d6478380a21e0a8cfc3551ef2200c27b9199031e19b40978484814f1344053519d9fde1c6c135519b824e061a8ccc3550d81438619f84d31f263df40bd90e10b45465e091865d059d46560f5907ca18b13cc8625191899a455a8c7c4f71ef2200c8c6c18f05ba1b02648c4d11921462e1b280d90331462625e91878b2611ec1df518589de1442670cce1082945de124826b04da02bc054802503da08e411b861f00c20a2a86fd0cd0a921a7c1548f8ca1af0a9c6a850cd83de18247d450b182360b4c165863b054e15243048d50a0f70b2c3128d5c9ef713b4263851098fb31fc63e84bc9d3f056474f410b89ae1472043c429094a1472018c0870062042a7b5c0c303213d6e2888f33a0421b0223cc48708f13c5e1af90b09bef05241b082f09afb182c0604d5d863e35560e2826c9aa30a24146808f21bd350686682cc9a73071486690e49a5b134c0be4d1f8632346e2f5826e99ff05f467ac72310021aaa671cc3d08513366027838f221932be2f986ba992b1bf40c84c91814605f262cc60b188b1c2c61ec06b20ed1b2e1b3860d0d9530ee1658c398226418a42dc6931abd1fe61b487f8881b012413481dc8813102420684bc8f9315a43e446f3809e3daa33dc56507b63d6c03883ab0f56157e26e83e91b09001e10b8006817f292c14c8a6a80ff05c40b98072804f019c0ae400380061bcc624802701ce30e2013c06b1a3e02fc379800318b231343f6867b00fe312462a80270096011c0248c45187630f41e1844b0abe0e2c7e087bb1f72216a379c7ed19b21bca630c1630909216e6308c508de71bcc03f479f8076157c82046f382da05cc05b83918bd602e20d5c06b1a3d02fe0b9816f050a01a406d4003800601fc0778cf4800701fc3f6800307821c6c42d80030fda01fc1e0871b1a720f2c6b04073836601240124003800603bc6a640038fda01cc03f816d02e603bc0d58027005e00b467180bf04d2000a0d5c0ef0de61fb407781ab072231540258d2c872303bc0d5839102e205cc6488fff0002355467f85530f3d324668f80e3192906ae07781ab072301ac1c841ab81de1bcc0d5855101de347c0718c911aaa1e7e02c879e835703bc3f686f318aa012433d807f02da346c3dd8fc11fd632bc05e82570356000268dcfb91aa932be1fa8caf19c710446964caf8aa2410a33dc07f195e338c33d82050fda3144682821f187932be671822b195d338e1028ce30fda34160248d0499c719ec630821d19c534162b6826903b119ee33d820519b20f7c67cc065010519ee33d8cd9802200fc019467b99b2346c33d820f1a09336633d8229042633e233dc17102e606d403180248b4b05c40b985a480ff01fc6a840298cf600a2659c55d057e37da650c32502da05cc05c80bd009209b2642c03f010531560b88173036a01c4012407f98aa01fc6428325191309b4640c4bb02da12a40b980bd016e012c2094c5580fe321425d8171095205cc0248c8100ca01ac62a80e5194132067ff841320d101fe03f80eb18a901fe0708ca1013601fa63cc4f70321)) (q (ReplayFast.packedGroup 6 0x41dc13752cd96aa0a5c54b52cb863e09aa94dc1c5008200fc94d52c983a6158c16652c78b0e1a32962c0610106004c06d52c38abe0572960c44509794afe2268030a57b13d41aa90c5027248a295dc2c506551f462839239033210a40a387d0a5731be469652b783a2049416552a5815e4a9295ac03f04d54ace706925b02e6000c3f680250b9202cc65052b180ce40d27bbc249050e3ea406185f71eee31e2957d219255b162c14452ab851a0a1c2c892a980c643aa953c16505954a960c080a924460b2a951c3590c1e3f42839c2410472018c839503b80c640ea950c36d01113dde7bb912ea217055c885529f84922e9a8d6c5e523592e9e1b28ba6a53b02bc135529b9f224a6618f82caa3d313848f4528d89fe0d8c34380c0a513133c1fe86aaa50b02d42728db6a213137488440f5854e03d4165527f863e0b428ddc3330d51437634390028183182c8014089853a03040448b0902360a7c54b81c51fb346ec1654b0d83de16ac586828a818303049244ba78c1e3f62060c089018217a414f869b0692437494291f1122e2a041248f9b06623244136804920d23e4c706875f174e0dc286ec5e903d249fc0e291bb155a09b416580b3015a06dc126810f22e200942d590dca50317dc94051c182be462a8ddc5e91ab945de09182d28d8b19b42fb86c4961746ec1654aad838a09ca044c08918590306060808916162ab2852c633252e45c2585cb0b251a45342f48fcd21bd2c36852823e96170a7c14e8b0b0da647042f48b0c96174a2461888e315322c2c1b381c524b645da94bc251244d2d5e1f786110b8d2ab60608089155a2d5c2f4914d0da6470294ac54f24321654144529383960b2a948c1cb05a540fe1b38619051216548f547998f3240fc8f54271863209c2947d0e7082d4a2634e869b1861499e305926696af0a645ab52878da63f32060c0c101124a1c94490df0d4e06a2946cfcd18614a267e6928918614a1e0449286a517141438552898bd24702943cc2f0da630b2942c1c50bd241b46ae9283823e0b2a35dc5e70d752d662f5826c81830304556487386623242060c089250606a414c8b5910e62d5c06085e90d6e17fc3029170a507022414c8b590da62d5a940c0c30e1549fe14f8a96a4fb14143058ce2a4f748940d4527982c6460293ad1dd1019497e216837f0805435e18b831f21ad492e306924aa47b4664914cf77031d42de8cc90b7031d42c6283860f2161463625184b30835437e14e8b0c8113022492450b181b21c2a7efc1630ff206a2548c2cb015202bc473c1b924451a9e30680c08113239c8c4829f011205b408d86a7054a0d7c70690f305961a7c3508571036615248d481f71f511a9e08d82490d4e256e0e28f91229609b416580af0ad217640dc831721611a9e08d926b0666297c54084cf033626a442586a90d4e191418b90f290970d2492f46a7823649ac54084cf10961aac35485c90c8a46b4879832305521a9a044c34906660224152895b038a07ac8ca82cb02c208da4adc35f0492245c7d188070e4e49144d48819a25e3f7c63c4089869209241998089038a3e44136809b0b9217ac2ec85e5000648a435587f50ffe200437c86fb1a5a256c1b88819231e437c1b2890281130d2413a8333122e297c0448fa306e2201c39390c5152248944d484f7231948960a5918a8d4f1a9c8d485c92449483e92281a8a21f026c67f4fa39efa3e4c2698d2d1f461aaa7e9c4a1221d305630e8fd291cf0acc91e9189182a05b408d920f11ce0a7c8e08a9b0bb217940e290df062e0b2a907c11b24d605b4199869d06ce183493d92251f3a17242ec85e50336483c14f86a710021bec1b890df174d1a9e35586a7099e2a0260ac2b3247a0ccc93a899109a647042e485eb0d5630543ff86f9192149d68c4824906661a741b3860d2232496c7d481b5053e49ec93a92790ffe0d0c90786f914be256c78580b31f2149ee30683671f520a9489887aca4f318341b38fa9036a0924199927510021bec1b88ba724ef071413685c90bb2179400190dea4eb18341b38fa9223209242a78595243207143538f9104da047c2f5906aa4e7046c93552718d42093419551fd89ee47f2937c5f70c55497e3fa88010b73463c8ee4109828e0422044c4d304ae1d7c92f8f931efa34b464885a30d5602242aa85b8a4db018404146a7838a1a9a935c0b5243949a615482caa4cf141435e5265828243fa91cc0d524711a9e16582d31aba19142e486a6a4c7071411c5261887242428c4c29916a91f2e38583e901aa4622376c4d30d5516e62dc86ed0f96174a92fc75f0eba1a5c0b490e105421c4a92ec35103211c2606b8708a4b705c41538f8ca4b3439416586450202046c4b5923189a60cfc927817a9e17034c9184eed83a2047c1694e959dda3a5416c8f0aa4af04948ae525581920d448ec4b31852e2cc2927cfa50b4548f691e8aad247a493c5c44ba7952e0c045db495b92b632445d35253a0ee004483a5251871e0b3a8dcc2652371493e8d991f0a49b1984167524782260494012523d971230bc91e854f06ce1834923524b82da14141f484e52429492614e8b08a48f0a7458482491f5216548d99218a47b30bc5c4923d23c64822922c149231547be26e91eea3c716c48f152438726105a920c5ad0c5548fe169907108cd48f6152860d06ce) (q (ReplayFast.packedGroup 6 0x137420d84b308d14cc650d804305950a463c78290a633183c38552078252481c2344c818b1a32040124dcb842e372a975c50901b20fa430e8428a5c3093c05587f2a4d3159c2b182d296630364598521b8bee030c14551758f1e0a2a29ec5430a7a1a428b5c3931f9d442e2e88cf483ab075416950d18b2a1a427c4cf8906e1022604492b2a0ab093c8964c31836e06d41444be98e1245aa044c1a301112f66897835509ee434250dc2cb265e07624c8c5ab0c55240e0f7828a91c71a8482a435ba526421a121c80317b21a641a6816b1ef2200c63c82df01861c4c121828c82a74d0403682868113054c0d4808912d60d6c0448adf17d2471439188012636125c8588bce82a749a4152931b06b20dd436d93190536240c4718a99186207ac8ca92eb14362644885819302a60b3c1668f17009a486a481d31b06b2240c1ba516b851645d40fa80249323191499d81eb232a4b84179815905c1240e36d82a526360d640cf89030c8a0b3c0af816522d62a5a481d31b249e4cec4c8890303d64baa970d1950326454a16fc34f09ee466416f818ea4d34c6c307931905364cc498d835906ea1b6c93487ed26862a5c616833d131e33d48e285c904b6174438c9347131e05a434b835905124b841509344a5c307bc0da91ff059a0cac0e692e0a68f0c7c919827f059e072c0e68165024608fc2d883ab082e30429a2c713185e0d3c5db534386b245ec146828b22ea0c7c167811f021e2a5c0f68024a6634c643229346a4d30d6c98d835906ea49a49499087016e4d0c8bd8173049e45d48ff9330a61f4c3c89753318c4646a40e692df05a547fe34f91fea527011c02482d2a4d34c6c1ad934525264d249345293863e093c05b8047252549a605e835906ea4cc412082370c4a16ac2d78623036a0a341f59087008e49a42a4533186b206cc16385710396421c05b828d02e64cc48d4534986b200fc84380b70c1e45d29a3c98f249e30b299dd33b15314d161ad8b0905362a5a9a0d34105194d0e84380b70032093c8ba9341850e1644875525789ca495a3e5d1eb0a121a743e5533f8b6218ba99ecf9322ad4cee9278916a673110425e4125824a4a4a99bc2cf265e4cd681e8660a66706cc0dc82cca1c710a41f790e2a1434cbc85082caa16f13dc1aa90b6a6631a7c19550b79ef2200c85b532f859615c41674c598a0a3162996d12d00494ca63bd870708021274228530987d210a43009308a2170d8488551d1854a47428ded32923f941e6094907905a60aa48de532b87d24c1a994c72906294c9e166856d24554c9611c824100c63f6a991c4e30bce18ca948c11f25214c8604085b1047d360e2e48d82a63f36dc209931d8096421a98dcb55052a4c661ad8b08a62f182c29091eaa62b137420953138a0e1c2a988c5930d194c3e37c880aa49f493c8e2510f8e46443a981c35d26054c368f6832aa61715a42b18626a61310a4303854922fa4c1e2b78412a60b12d42538462a6071b6c93340eb81d6368a980c71906a63de48fe52ff838a452a97ec5e923554b462c292d09fb3071408d8fd89f2b3e541b8461ba0ee004483541f9a25a186c01281f905214bee1dc92e6a2430534890435b86b64aca966c31f058e09b2902c2730592061a8f8d1f124090d6e1ad92cd038a4be636f85e92197432c1ba529d83a24a72966c35b259a4bde1ac92f58dbe0dd2979c1d125694bc60e9826ca5df1b5c1ba52ed8cb617bc35b52eb89ee0d5415282f325a648f6336812f24794a86051817891470cfc648435b86b64a84451835917cd4966113822b04223b6a5ecc5f7225d2cc6307828a86b7228c18b8b31038a439416586452542228c1ad835d063230b4091811b25d62f644b5872309960cfc40086ad0b9209b2598d2a111460d6c1ae8a692542228c1ad835d16610d6e950835b11460c5c61692ed038a4962976d2a106b64812975c101023625ac971c33f1f150d6e451835725c60c6418b835b038a3e4413682cb0bd643c400c8fdb02ca162c12052e391460c5c971835aa5d317ac31652e7a23e4b96913854886b7228c1ad8341062e30b4972829716a94b9652489a9153647f439390e10346245a971c1c5254e08da96ad2730351228e45192b3a5422f9a93bc35509ee48a6914912e91474b5445192b3036a49da96fc165048149de1249276a5674b5445192df03ee07d40da91ad25661a7c970c6a10a914b7e96a88a30346067c1248c2d25ba183c83780c3185e28641aa8c790e4e3e8c4c752dd8c3a153c2ca9218a5ab228c3078fa89eef0d547bb4fa3867e3e8a969c2a505e14ae604d92b8a53740d41954cff867e134c67f510f90021ab21c8c39104d530ee40190c491474a8496988a3253648140e292dd054a07c40f982cb1876443c0d44c3b824a30ea887c2a502de49c487281c52542228c887814904824b5417a52dd860e4a6e95092d311464b740e282372536443c0d480771877071461d510f838a4a84616816503360b2c887896aa5bb4a849699204a5b748e476352d386ea4b4c96d81c5060e0a940f890e5054a0b2c0af811f0246043c17a906300aa09b261dd2a51f220c7c61d52db98ce4b4a96ccc430452314a96bc66105994b4e1ba92cd038a08dc9698238a5ab18dc2b18548a21f134c19f831f1aba3e442e4910ea5a707140b2907aa5a3161c80152cfa06a) (ReplayFast.packedGroup 6 0x141438593fd1d8a066c36d8b1f13424fac0648b32947f038c0738de2938f26dc14a89c6944b289451f82972801508608d85050c160d2c38586d3283b10a425283f1030e505c05d53e3944a4f8aa0bd34d2526428c2b4935d8ac618aa93ec53f0a6a198262cc1b3037231621a5c34b24fa4b5e2f59284a4fb0d2c762816d0da61a7493e836726ba3e348d681c52146452a58fc9a1163e34ca93ed41706964b5c18c8341062e066c36d86d327fa030c762842100d649f49678f910b92268427881910e4e3de47be87a50a2650749fa941f875e5042a0ed3fd21e619143528299085e2d1aa0dca13090e2832a0bc0c30da64ff496b83411a660d2c18c819b0db6108493e8f9113412c7e8ad8351069a2c7a96bc5050c1605b41a5819b25ae400a96ec06700c2059a4d0c9a105320a7c4cd49a1938e0a5c4d052d7a776164c0359035259e47fc88f4c598a8e14ec96b434ba5ba0d9c1a083171d8a066c36986db0c16046c62c93fd018601ac06d8013249a14e42a185f5282e0d2ca089413282a4f7e14c93e8869734cca0c93df0696271aa0cc29d053226c2a0bc62b0b62286aa0ac4f1068e3252a09c29d1381502ea0589a0a8232f6c2458bc4a81f28144e08497143d503618089e2a8170a6c4db5409885e268a9ffc3511a654b7634e816d1f3a3b140cd811b27fe0c7c15382a925ba1c24a03d3e30532501614e8aae86970d2c6998295136d500e14989c0a8030a5451553e9886210bc59c521d875e485a551c42f14e128fe51f829b1545316662c921ca5bb182c28290030026004406d828925ba16540e5807b27d209029ffc11b0c16141480186d327e14ff626284c30982302a9fdc29f146d4fe627884ed14254fde14e8a36a7eb27c42788b9b069a06447bc87a50a26481c9f6c42f1799481e2438bda9d8b066c0b6860b0a0a1a74152836306563e74801867f0d0a4fd48f48ec5240e49c49f652078a0a182c214816d0a0a1a742708363054a0cac8f480910c16400c7ce84b307de479412a865f22a6481a762c2a5065602447ce872f05e24d340338ec4a7eb182c282836320061b4c152811b27e1456e278834722b54fce72c80e31ba14fc6167863724994fbe0c99239054e43fa926d32f24994fb609491e904ca0b4432f8548944b0a7414c829f14494fae14f80bea7d31b4c30585af0c4a152433083ef24fe171a9f3c431085e2fd29f2c4ed08e94f8e36d93e195c20a5459953df963e0a5456353dda1aa472a9dbc01b002204b250ec349068e2872376c33f1f263df469686ed01364eda9edc11d030d4f661d48466a08313848d3472f8d9e0ba203ac0750e5e41029ebd3bb0a91060e0c1841320e94f562b681dc96c71e0c0ee856d0825009e9e9802694d32d8c52f8a5505fa29a29e9c01f0036036a9e8c30317cd4f3e158832aa79b072c03d8236899b18fc158417f866e13340bf537982864de2172c13905c9466e27080af23351bfe37f90f0a7970d4c8fe536f86be4dba0ebc7fd03ae1ada9e4c4ff233d4f1e238818e8d6306b435881e4a78b0ccc35553c3809641d29b0c43f09791fde2c987f6a47b07ac59851d78bd6475a356c3390d591d261af81eb06aa13dc8ca923d05e50b8e151834326c21d2417153b1838e4ec29e0c5f727454efe0e48272a77b072411c53bb8042007406d46c78d8e477c8f253b98c3a4e8a9dbc5c904e54ed631d8662a7671a1c3ee53b1816609aa9d7c64108820ac29d6c2fd26c14eae2f9935503d14ea62f493550d6d4db61ac936ca7132f9c9c48bb6a74f0ab417953a583d60d7c7bb4201894208029d1c1eb06be3ea29d0c4430c85367e9ce80ed01de367a9cfce6b01c637aa9cece3301d237aa9cdc01f002a02e240ccf79100620629ccc0df18f14e5e9b18fa521a54e560a48ec6901b0cfc4065393838e01ec12053918c9243b2406c807101a47767c591dca71f06cc0da8238a71b071c0598272a71700fc05c538985fa2e225dcc34306922ee21a7c239069e08fa9c3c6370d1943761b190dca70b16242a4538389c6179c6db531f89c6179c1f4931ea7031b4c6be537f8c6e45b4346537d86be07ac9be872910164664897866d0bee04d29bec35509ee31e40c780c3025e4dee78b831f232949e693c91949f170cfc7c54d838136360a9bcc2ab232945260618f16869f010c8a442e5869e19cc17290c4a6ef07d414353758ace076a9b9cf7918f14dc686a8c78a6df3de440190b7063e20629b6c2491f46201c3938818a6d7159c1395369a2d612cc817536789fe1f729b2c56508cd4d8e19b84cd020e05ea160c4d3020e0b029b0c34306e120661aa8818a6bb09249ae51cb869a472a9afc5350cc54d7696e861d1f514d6e7c9817aa0ff014483f4f8b9f263df47c582bd0b454d662b1866296c74d645b1830317314d6617f830116e1443e051910ea6af0d641ba510f89a60cfc8878d2ca6ab09bc13680491df54d4e010801701714d3e3e6934f26a3087c10e8dd2a69f086c3e6534d8092011c16546a78da61a9a959cbb7185e19cc6134e579c2e373c06e8e56a3cf184c8f350d7a352435a044c08925654d2e1529344a6930b3c02682cca68f060468282d2a68b0604850528383964a0a8c7c34f231e1c629a1c4f706aa063a99dc65d09be18ca98dc355231d4bd60b2933098f30d5463c4089a6360d6497a808888d3))))) (q (q (q (ReplayFast.packedGroup 6 0x26665148a3b14664af44cc51cda4424cda7fcc4ef1eb5371e00a91cc8227044c1d783b1084a10842858dc724061b7c62c92c124b218947fc83e2830707640c14ff98ad63fe41d692212669496696086df075e01ac21284210c5616b48739258a58331540d5525986e6067c92c84a709d2105c047908720ee239c7c6525998b2488499b810f244600949678095245647fc33052039b8e044c07a850b0dc6496431585e10bce480a92cc50b01ea1b8c349806b08421894873944720d600cc6e9c1a9032b06546ae8f9d1a71371e08983af076201ac21284210a16047ca2486df282e00cc960862b288a0b2c02883e29b7f49646e38213045236fa6e3d2591b8e083c6e952c18c4a16b496054498226047c2858d5d0351511e2718412a4430a9c91048498a722122a22c017002a0aa4910917d09d1510e2f085e707594cd6827917d207a4c9a960c015282e4a3c2749221266e013499a522186460aa49604113875e0ec4212842101ea142c08d806b0346044c315922107c615ac7fc83ad0822061aa15c4e70bd2179c83a8186a443066c08d801507c6059c8e6c05120320572089c62521ce0d6c00a8112a28b239c16782cd0366491a429c4e50825060e50d90a305a5044e371835b09ce18cc0118113030e45c48e6818286b705b4371835b09ce4514319435b82da1b8c34984e7097903d607a85050c16214c1ad86db0a1610a425984a503520da48f5922128561fe2a20c1b3036a08eaa11c6250b5616bc94b927ea7df06cca11521d814623d28fac4f10dfa0632429d21d06b603d436d885280a7072c029486d8c4a16bc913927e90af0ea400b854890a71a7428581a9032605bc1b480d9024645fc03d93ef0372151c29d854123ea214c436829510ad214e14e829910a550fe26284c71235151629d85450be942b62b690ac9ce30a9c73841c38a6a070aa1ecf93284950ee22b8676a43b03d436d850b243a06a2a1ccffd051550de139826d20da0c7c9a654358cbe0b32a19c4c5098e130c4c1476b8cae1daaa18c3e307260e642fa542f8026004406d542d84e6289290ec60b23d60da41ad8505243a10a491087f909661294a15c5930906052423286570d2148761ad921d28563af4936812b007e036436d82cb063e09ac512542ba84e0d6a5e0c42f178150a63558a851922246a90ed21d06b550760918462a43b182c06a80d9283a47ac1b481930246509c03e93ef25a6151c90e542782463572947d28f0c554cd699a82cc9313131426384c1131150965e88ae1014e25b2a11c1b5046d50861f1908f04815076282830720220d8c80154198de60b32a07c53b0ada15a49ae8025021e0b4aa06c56b074903e607c80fb02cd47ce2b591f2a80f0c5c16853fb93e250344d553e386c619fc9d3535d823e014a920c29d27f547de9c590f102cd47860d480d914490cbe198832f066624c288cc0650086020a7ebcfd7031d0d6e305835b0a1603d436986db223206a28acc4f122b2063a88cc36923d648843fc85930292120c34882a927e13b1605280a111f93af6021926c9bef1a741528ebc9abb064c0b34d39823e043c91c49c78096013c8fb435b8db603d41ad90128f3350644e346378c1614149468363077e1a14801435b8c163b1436991eb0b260d6c1d7867d0c6e413c2f586c70cc234e42d946c783a6158c6a0463781ea0da4282860b1d8a47ac1ad80d9251a1e6433e83af0b26033c31b93cd016e18f4315938f22f918f631285af0756105a31bc0d927c50d6e30585051d8a47ac2c9836902de01ac34e83bf1bee0d6c2f58f9d26ba1b1c05986911aba48e4154863704ca043c168435b8c163b14282806b23d6164c1df80d902de03d436986db0d3a0d6c348863d2232189420491e11449446688c862aa40f481c5f1435b9bee47ac2c9867f06b537de2f1924086b70a94330835b26ba45f40da8df6a6bb18ac20b85b121cd3b1636d80f51d8a404a93fc54918624f5a911c10f023e1c22762c50b01ea1b4c274860b0d3a05bc8f592171d89469e836827304da011c93f4ec586d21a740b78f9d0a0a3b1430591eb0a1603d436984e9234d485e23d8676a34f14f48fd91a6a42b05949f851a788421fda88cc5b114493b1636d80f51d8a404a033c06700d24b4a848c29d13313b16305850506c6400c342867f054a03d40b78ec5017a41ac9a99271008e074488f91e526ba0b42762c16f0c1614141b190030d0a19fc152869d1d8a49c47ce911f23ca4dac3154ec581b2501a1a5c4c50986281a07ad21506963b140cd80f4a0f713148dd445b852a2cba07ac5050c161c2c8f48129085212cc1f891a70176446418380f524c6071483d40f58a0a182c8d3869d09c247a4094816d2122118c32f90e708b60ea43158167075e0ecc13480f502b9469e27091e902da012c9a691a7062e0c7c6ae521582da0d2c27091e91d8a066c305921497a713142618bd2a42b1414210921519c5357680191ff242d2fde2188bf6963f3e74911832a8697046c1a586d30c16141458f8d5d281d4fd63ad8512963f0d2c305941d163e1b4c282870b1d8a066c36d93f4a7d74faca0853f5a2324ff49f5920728220ebc9fa89f101922cbaa0ec60b06963b148ba93e2a81f1c2ca0e5401a81e13c42894b1f82361b4ca108b1f1abb07148a582cb1aba17948514b1f8696182ca1091190da6) (ReplayFast.packedGroup 6 0x130c542486d9fde119a013d427022603d4285886d004e31bc0d486df06e6048c06880d70c561724001816723ea0fa426e85e30bae49e493f82a7161949fe167865724fe165c1dc823f277751640ae5279854a49e416590a1258741c420a51f58b92000c0e191f528e209040e588e6a3eb238c99785f498df18ac8f494230cba179c63740278a1603d4089886d284e50ac0d486df06e6009a891c4c5098e264a013c123277650bc9e9862b0b92000c0b392dd01b602548ff802722fa2c3450d8597047d2c3619182a52585009e09192dd01b602540b3812f0c5617240018027285e030c0e194330faa4c1423383bf065605441638b0d22464d3c55191f51355009e091816728620ebc35085c120ba009aa15d42f0c5604a4a15942383461b8a436c50b01ea044c312933b0dc621b41f484dd1b6e4c541cf81a3210d4ab62188295148121b628580f50226189499d86e306e6509c43680d7252e51cc95680bd006651d409194770d9e47fca11547785120c7c1678657284551d6091926928014ab6618812923d249a463790750cae4d342a4831f255951ce2d485ad23b651c4915865724fd51c618f82a5243121b628580f50226189499d86e306e6509ca17812324d251c42d883a90b56048c23392dd0cae036c04a886ca8e3044ca13812324d21894a178a1b063e0aa4913858927ad51b619f8ae2a8d30c1c11f5465885e10c44b95459802a0a9c08b8a1aa84f509c08952fb836606dc13552d98c7a4b260cf86e2a44701ac1d8903523fe49fa3b5c2a90ed548061e68f1a963f0f8ca18839b0d42170458f51d182de474231ec5e92675065696c822704563472089c63d0226065490085eb209e1b7c1b992230d8e49341248fa904da162c947c1c50b6549362f59466a447413c06c80cf01aa064c91181c50b5e08dca328306a447413c2c485eb251e16cca0b88e7259148060ca81a30c7a1b7c62c83732402035c0688249281609ac01981d123fe488c473924ca4030654a2c863d0dbe31641b993fd0226030c07a920128d218ac2e485e500064fe403592faa8d31894a33c06b259d4fe6a0d93f914764f9ca30c6fd18f14806a2c863d0226480297dd03523fe4bea900d46b00d64b3c900862528bb3c345518f391bc63c6c1e68a76a8b3067c0ca540ba82e02e2877c0d104923e6c13680490171065631e850b032a06a408d80f50dc6139c0c381130bd218cc966865b237243bc31594018b1216ca99ac1d11dda4b3416541958a161a4c0b78194a55f0cc40be52a1836e09b2929c4c309822f2a848c4c309822d02738d40b053e4242721c56d0be931be9499074961b08fc31581c31fb518f608980f50a1631bc58694670dc6067ca33837303465184738863d1c8618ac2e480029ce3072c941929126ba15bc8514e43a7de18f4315823f0d9e47fca384dd3888239c2586ce430d361b7c2858c6f161a06a40b78dd2a14b0a645534937926e249414c891e926f0a7414a8936961b046c0cd84e7030e41d49298b0d002e4a4435790a49c8731bc28580f50dc651740cf93fd0226030c1b981a30fda390c31293e7047e09048f086cf039a4cd42fa91f50d4204bc19582c502cd390e28586e30346067c9fe946b1c864f9c71691e122d227048fa812f02ce04049508af6a3c34ff4a004e2d930224bc0528d951c5a387c2e883cb12ed390e28586e3033e4ff4a358e430a2a1e943d38f791f263df48f0916915ee028c4518e1f15da0dfc57f51e18a161b8c0d1819f28b2260424b89929c8710c421789f71c862fe2637c50b01ea044c63794670dc6067c0d1898928c24a3c2e4862528da4abc62c946923c236faa38c59722f951b6076891101de36641148d90922310c453c891119ea28b2a00cf930e461e9c4009400a8d3030c14d89c123ea04bc9118166a8b323d463c8932a69728dc48c8295149a442c52151e180d251a2721c3551a6531be72186df0a16478408d819b09ce061c850934b20ea494c18b831f25260a2490c86af18dd4c9e26184c1053e29f2905c25f000144ae0a892d29c87142c07a86e306e6067c0d18e430c5617240e190c3264e0c7c152920b243250bc895934f255f28dc54e8cf51231390e28580f50dc6044c0cf837328ba1894a2c831f054a4abca178e4327ce0004a368a3728df097c12e8e2c830749a40c1546d843608746e74aa388622a8aa34c1ff0a7e51a2a35cfef074a1bac2b782d29e1b3c3411382291bd93c366e8822b1e1951a603481ff224614d415286612455519e271931f2646179c8af5465854a4b4c17a82311f8a0b32a31d40d0c555186a0b9086a8bf16ac7ed50c38ad2430c2fa545da82e41d2a2ad45528b7378c0748e28a8b3515c2d9922b0a7e1982a2bc5630ace0b32a2ac0ef01da365aa29c21104563bbaa28c625082609fe2b283aa8227044c2d891b104fd513e26284c117b9513602782d2a89719cc5f1544992e2028c5ea5421920a10968b389c084ff044c2d8862b0b92000c1d8842527de08fca1085d722fa1acc8ff827f23d91ace1ab8359060d109628580f5022616c43158421084a0ebc2e480030dc61acc357922127de43cc1678d390351511626384c3098225ea4e3c051138d4cde4ae92bd13194cd65028a1f11462412960cd9101da373a92cc069259d480e153815c947730ac2438c229467005c514d1710c65)) (q (ReplayFast.packedGroup 6 0x9561c983db073602f431585c10066007c58f418380de0efa011c35b0c0e183c31085f7030604fc07a850b004606a436f837318b2262412a8a33097624441dd89990b8a47fc8db91c703fe36fc54f8fe309de1c64401912f0d860d4c4cd4999882e3d2c12081ff1b7e28dc54f8295255a0b5c1aa899a9223188425d86070c1e04fc01380f5122217148ff868b1c5a46dc8e381ff1b7e402c5448999255a47e2716c019002202da488c7ad122128ce4c4946b017a28cc86181670202469c9f38e2d23c2401c0bc50c3829e05447ed8dbf047e4d2a519c0bd131247d48d342559312316430786210bee04fc01380f50a160f8c1d783b30846107c51984bb072a46dc8ff85c528aa506c51d835504aa0b5a7f9d41b147613c41aa92289467423c05e84e90066473491094188047180430386210346046c37184e70c6628cc0c3865b0caa008c7f980bb004246da011c3af0846107c0114fe3946e455c48c4fd79fae144a6e3c167059e01b41529202922336fc11f8a8914550d6e1ad8183027e009c07a850b2186172491581a90dbe371c05e83e9235e1eb46df823f151224448fc4dc784024b641f48fe3235e4434008804f1b8e059a96cd46b25b246bc1dd83ef07e2503c2fa52d98f5a36fc11f8a8928b948ae7cc82010346046c0b381870a421b8c2f085d50d5e4d1c999922d047e47ce2cb8548a187060c315435b830604fc01380f50a160ec41f183af1f320d6c0d486df06e631644c4862b1b8a430c385839722fa13ac15491f3245a5154a0d8a3b06aa49e491582410592059c0978f71831e3de47b8522b9436057c17a878f1b7e26648ab9336a3e72624336868f28aa506c51d90b719de1e948f950c38ad6423c1d690c328990d6e013820107c6046c0c38dc50c55060e09f802701ea142c31186250402060c1ad81a90dbe48ac1f48db7282e5142915c98928d602f4a2a93e723c238b48038d2d22ae05e470f844b15fd47d69fc93e701be038c6ca435b8c46080431281a302361b8c0b3818700de47d427f87aa8307188c01385890402189409f80f50a160ebc2d683db0b62319461c835b03521b7c1b9922b1f8a19842a191ff1d82511405e91a7283628ec278835524f2060c8ba90b71ee31e94289825581da039c0778d8c8307511463382552016004c0c18101266e3dc40bc527989e21c647c98f790f4e49460c891f381ce144a8d3c0bd28a90d6e08d835a987306e461c45c1a86215142e0932ca19f1194231865f1ff7012c1d44ff387d213948af84131b6e3d2c7f94a2b945636a40748dfe9e1b46bc1df4dc5882247ca6a0c3f1235d30e618f82a925c9094e12985c6938f31bc6a082cf03a63c320abc9c7211e469c1368c39219d04fe09f80f50a164b646e28623004e183c303813f2362055c6df8ffb0c4231bc0cf9250947f28fc8fc80ef1b51494630086070c1e18842fb80f50a161b8c2c59279288a2a8c54f8a4b14d60d1416b4ffb9b8a04fc3108c6f0c46141c0b783e3083e3fec1cc91b70d3e0aa432b92509ff73714311850b01ea04fc31086070c020f8c0cf8c6f0dc628a48b884e31ff52a265448a73090e29d2544c48b09122a22964c9c7074d4a962a4824d25cd371609f80f50a164b640cf8dc4a3f328fc7324dc5804e141c09f850b01ea1b8c95291f923623b1c3c7828b27d60a2c6e252a58bd216242148c6f094a0fbc5144dc5817e514c6f682131b8947e601385070e1604fc07a850b076210a425283ef07e2067c37185e9145228cc97d819b0171441629a83be9457037c0718d96827f04fc01380f50a1628aa7c7c4b3094a1192515c19f0a0e1b8c99d865d09be188421484b3220904fe0cf850b01ea009c09f91f90c42141c21484b30dc61abc51581b50b2e01c47c791730a4248b2515c027027e47e4312823f145547e6310850708520fbc385862507620f8c2b585f50d5e510c8478017009e47e48b952a1a7ea202a799cf330a25440688087a4a51f0a54572527f89de4472911c299053a2aca763c361272907f618b82cc82af07f40ff836102ae3b1a786c2a9236d28ae01380f5033628941b2874114564904a084a2b9e1a4fdc8b78a2b22ce243a1add345030d04fe01380f50a160d6c9f792230c46183c3038601047e471c0cf86e322e228a4251807120b63e3c09f922ca4470d6c9f78507004e03d428584290c5612941f7858914524b221adc19f2446183c51240238b16008c1ad52238a0e009c214862b094a0fbc0cf858901ea142c91186e2a4f3180430383e909c64c8ca23932b14660eaa911c63322e206dc5d38a24a3eb1c2c21483ef07e2162451980ba9ff7423c6a04c6f83664a822c5c58b0dc530f62738632804f109c013458b89ce28a2089c34905ad009e08980270c7a03d428586e3187a09248d68359051231bc1f485eb209e4c54136858b07264a3a637c113284e142c013863d01ea1b8c61e80d706b231bc0918249051246b487786250bb246c47fd82cb054a1e3a7fdc5c90006048c0e892230752119c98282c71f1931be6188249051246b40b691e923fe31bc13492a498df18ac2c592e6987b009c28581130c7a03d43718c6f0c4a172400185e50bb217aca138373187a186c09191b1285e059c96e92232562036c1d4826b08ce4c147fd4c3d8226509c61e91e898df009c0899427259e048c96e4a85898a) (q (ReplayFast.packedGroup 6 0xbbe2a6859e840719cc6948d0f05b2334202fc05f04060bbc2c98b210b03160469b83c51a950bbe117832302c6080c02f83c1008612bc25a81b300ca1214812802702ca03fc012808f05de0f3c0768c7e8b030f241e78d2e85df0c9c18e828906460bcc6ad8d011a2e355c16d827b1649080e11a822f1a0e017c102816305de341c68e8cc907821a542138d750b0205946b18cb7040611b423890a71af11a566838d1d19920b64191831d05e20c9c14380270d421a7c25381b30b1e2c842a48d4f1a7615b47608d7307f22c8a177c27b0d29017e11a822f05de081435887651a3a341c02f81631991017e02f82d9206e078c34acff51ae90bbe3588765040a147c3dd8fc102c61a542be805d0ed2017c17790371926109c69247699982323c663876919a21a8425c8329095e129c0d985930fee2c842b685711986332c667873d19891da616d81e504f6109c666469582c608bc65f8cfb06460c7417882050d62147c3df8fe921d212bc25a86950b26343c681848508e20b740408ba08d2b383c350869f03662c842a48cfd0ae2343434a8d0f05ba18d433c84711a051a5634f869d0ed21a52707c6a10d3e1a740d985770af62c842a48d0f19fa15c434a8d0d0ed311b46818449091d1ac63dc8769040a147c3584b218d421a7c0d985730a911cf62aa844907f20e22358c235045e1a8425c8329095e129c0d98e0f1a761ac46bc87f70a9615b42b88d631ae635dc224838907f2353a358c235045e383c69d83771a0e347410286a10d3e0c7419181b30cda160c16d82f3164215242a5856d0ae235cc6bb86350d6235d439e8ff584f2109c64f473d9a0e0b6c2c18065040a079439e87950cf211b404090248d6309ec2db86b09643341c16d8327063a163c1448d7504f602045904e0f9a0e3474350832709721a7c19484af063a129c19181b30ae60f743fb85491af20bcc2c782db051235d413d8b20993b340c02e8c9c8e9b097c707474b80c6010c11780828ca315bc6f645918b0a164411d455b8892156c328452987d23fd203ac25f043a01d2293c2d9060a1d2c29487650a4d14a63a6874b20ca1d942944ff3809e3f8e02281669d130ae415d8e889f5b11345294f959c66037c73545298ca214a417747df8fbe0702783c0011e0e0afc73a4f81a4ea44727bac4ef25424472758c4b3094a11826eac4ab0a3932167168c849b7736ec113821d1d6136ee6dd821b1ba93cce2778f329ee3137423041ff80c607fa7adc31906e937b626a8f809bb70a948044dd38552435a6e3c4890a29176e36f86ba87d7176c1f545ed8bda196431947fba1a6193c3fd4d8d866e05ea6a8c4e1227d1076109841c8b8b0cc42e24c658222499258fc25123a92c36068905495230abc9d046158c2a4a5a544c325000617241374a4da2f63eb2519cc311aa128ae272915e938f04bc82945438662150a4cdc21f040e3ba24ccc4ef220214421a2c349068a0d0c59449119bb60f146f64857859a3374165467b867a1aa22e2c33b28d917064ee90c513e9162e0e882ca8a873e540be44b7821e374a1d9c4ef09e213b450b43978ade0eb21adc0c927fd09568708d2d063e3dd2100c4f106aa3d6a0c1c0c924b9055e9f785b2827f038c06f80e71b29009e25784b90851008e12a82010dbe0dcc1ad81570346008c3108c6f0c1e17dc8d8813f004e03d46338dbf287e28fc54f83970306047c091810f15120eec8318025015a09ba0c1cc6f0c02181c0b389c7266a01bc0c192cd1ba64cbc83180250a9205cc8ff4397954617020abc02306b6188463786010c0e17dc12a820106e604fc01380f507c60ebc1d98423083e055c2a18393072e0e542a4869f055212dc19590630886043c07f84bd025e103c7f98a2a8a8731bc3008607286e074c84785490246195c4e341578c02181c9428543138e04a40ab454398de4b342b792b70a92195c1d6435b84aa008c10091b106e61b7c09f802701ea18ac827906f18ce17246df8003150a0d6c2a1858b1546246454f84ef0a261e943d38f791f263df4a14830b067e287c8fe8a4c8b170ec41f1911f055247fc13382cb0de648ca2a1c1a304010d6e01081b303724bec87882ca84030954011813f004e03d428581a90236059c100862118de180430386210b150806100862b00de061c1348a9084ab008c01380f50a16188c312820118de162412a837306b617142a186c7254a30e42d9869f2506071488994370cf63b022a1c16d0302150a2e2caad04e6074c2d94543a4d2061c9528c39237247fa1adc50b01ea04fc01180270c4608042c4825506e61b7c3128c6f1f320ebc1d985ad07b631949528c3923fe0d6c760941d1312092ca05943703a2418c08780ff025e5154a0d8a3b09e20d547b844bb81de03b46c6435b84964adc8dc9205228909563128c6f0c461b1c952854314521b8a011c0230a1603d4013813f04aa188499d86070c1e188c09181670dc6068c1ad81831ba6053c0a88fdb1b7e08fca1f8a9f0bee107c2e08aa309ba12ec20c8b0d2141170616b89ab06a2292a1adc12302ce0f8c1d783b307320e6c1ad9441047e46dc32b8dc686b7516450d82a502b90956091816704023e64037846508c6197432f86570dc6068c1b9825506b6170427f91af07721c2c1f788568b83148403787ad047e402c9dd435b8f56439c27f93ef21c5) (ReplayFast.packedGroup 6 0x331c66981df1ae2001467b8d2b043612bc25a8d8b090a11c43d58239138d323e1a38331098e49e40be4c8b887211823e5c60b0f9531f6137826d011e3f82033c35f04920a94706925b02e62a249a6802500ce4dda3c2c07f00650fee1fd87851c520fe4710478587fa0ffc78d43fb9e7638dc1fd8f288efb046c88a44798f0a1df2203c66d08f10df62639185080e0df213ed15b04fa266263dc32d23250df6198837c98ef087462d4c7586ba4bba634c4ef0da91bbe36b86ee98bf4cf43d347cd8f9a086c10f82071db5315e0b5869906aa46f2224c00519ca336c2248cf2986f1bdc3554ba1800a482a590c33b04c205f253ec005064e09b2538c50f14a71dfc3d44a47880e0dc242dc0f524cd1ff67bc91ca8fe30d848e147df8bd21ada3edc11d24d51e6e26f876d8dbe436a39ec6df0ecd1c7e1a48ff88e0b1e9c7be90d28dab10bc28946b1846a076a34ac4d909fa1b5428e42c185460b022d0c21f040e3bba2cec3592099166e1ac8fa88af7136427c851c8abb058c747455b84ba38da2acc4f1069a3f5a2a8c389114510760d781b10de90e26051871e86fb0d241b84309813633fa0f2c03f242501d62ac807483b3157401d87df0ab5073e32e8dda81e315a4357908480bf118c881846480bb164c85c403580a2001462a9080800b06cc34f86a100be0014838857320fe0acc01a8d1700ba111c8478ba101e2416c82740f18d4212e419484af094e340485e87f718961e746ad405d806a01745d08d4e80bb00d46a58d1700be001483f82b300ba08a428f87bf20023fa4184849306da142c42d4039842608a467d4035806a00141ee837c806b0014590857300be1a8425c8329095e0c742538323036603bc6218ba11a0e1fdc2c78c5318820bcc62f82db039d001601a80ef000900d65d0800500be06cc01a81d90072315c6238d050ada1a5461b8d070af20e246204039800a166c02f8323096a06cc02180650072079434a8d7f0aa2321c0788ca3083a15ec68445518072079434a8d7f0aa200143ed8fc10f7601742ce857d0b42342234ac00500be1a8434f81b31a0a15b468385490aee163c6458d0b0713084c3f841e58d421a7c0d98d3f1a8615b48da4039800a017c01c8d3f1a0a03b463b40398af2001402e805f0aa216743dd8fc10fb6079438280390d62426c63441e580be12e425784a7096a31f201cc05d0af200142a8859d0f763f0401c84490712059464741d9806a001402f8d731a0a03b46414035800a0174350869f036600d40ec81e51a7635d42c785490ae235dc6b1873d0eda3f1c0b18165199232dc68e82bd1f6907960f28d4303661a7c350858f0a9215c46a2805d00be129c25a8d3708c21a5467e8d15042e1e6c66181611a2a0c8c656932f057a3eb234ac00500be40cc0738c9683cb07942e4862b0b43017c2bdc60f18cd079600283f90b92166c02e86a10d3e129c25a81b30c56163c2a4857103ca34346818461089230220f2c2130afa15342d087bb0f723f043b28427193a1cf40738ca483b300142cd805d00be311c1fc819507c629c2078c08f20d60094086816301fd00d62e4926e800b017402f86a1064e12e434f8329095e0c74253869d036634bc5d08d4f006a00146a9856d223e341c3fb85770b1e34041448d5b1aae084c13d8fb9149e29043dc83b50eca291c33981e4800b2e842e4862b006a06cc34f86a10b1e15240e98ba11a9e345c11480f11ab234bc02e805f0a3e1eec3e08fc1215200e465880050afa15ec6808d5b1ffa331434a8165189500166ac8d2f1f82353c2a88377094e1a6c25a8d4b08c24304224800507122a3452985cb272103c65d08d4f1a5e017c350869f036615c484d8d070a9232c42bb8d011a2e085c0788d4a806b34bc5d08d4f0aa2166c02e805f064606cc0ec8c7b1972354c01a8fc10f7629f46ac857121361ff468393311a0231d46254a7d8c8a29f265cc6a10d36390a0eccba11a9e017c02481d90ae234146a9859b14fb32e46ac8d2f094e1a6c25a8d4b08c2112453e8a310ba22a3265cc2291a2d31f66b28d0518f91ac602f8d811a0a323201ac0350d61323e02f83f907f631a665c8d0518d129ce0b28cb68fcb29e4539864f14a11ece13d8a408b37017c2cd8d050972129c209459b80be12e425392c3064e346a02ec3c100ba323c1bec05f2231017602e8ba1192501761be83d307aa166c115805c8b3f1ecc3f2405d836634dc2b98d071a022c842bb859f00b21ee43b2805c8b371a8425c8329095e129c0d9854b0b36341c3fb8d0100be0c7419182f31a3235b464dc2db14c1323e5d08cbf18a5073e62d8c41064e0c741448213039d0df6647837d0b01323e5d08a3d9a9e0f0c6b141cf84f628f202fc05f191e08c40e785971642326c6668c530796358a666c3cd0792313a64dcc471a760f5469b41cf9a1e33446668c8f0366341c2b681c9039e326a34ac0570d29326e25c84a701d2038c2098c7b20ea326a687cc8f036615cc683c6a10d3e47ca668c0ef199b323c118805f0d421a7c0d98c530b2e2c842a4856d0ae2315c1028c5d0a3e1eec7e08c47189e1cf46254ccb8d3e1a742ca868a998f1a7c34e9310997f312c1e78c4e80bb017481b8d57084e326a649c0ef1a9d323e02f8ba1047d31fe8a08bc4974306cc2b387698d421a7c9c246b187fe410a34ac3cd2165)))) (q (q (ReplayFast.packedGroup 6 0xe40da84b5199601c46338025231627ec8cf87190fea4b8c8698975022a2fea017c02702ae001419182cd16f60af402781010d36300434e8c03005a081401c81b5095e0c7425a8019003e057c96d89fb005e2c3401d8ccb233e1c64971818112e900ee18e8157095e1a746018323096a121417a8bfd257a2e8a017d01105ea07ea016c027007206d4683856f02ae001419182cd005a2dec15e84b50f5a12bc0af8484805b01d40138039036a341c2b7800506460b34017815716f614843d681b51a0e15bc01d851f0f8242a40168ccf05763302016c2bd005a070415d816518b9070615e8165188500b601690fa80770af40028323059a11b42cc869b19e600ec24780578f263fc201dc44725be1f92017c00519ca009c0ab8039036a0c8c683856f059a07645bd402782ae00e40da8075000a009c6728d191a6e088c6838ea5000a339401d8d190446154c7f5879f038207642b4825f1ac9009e0ab8039036a01d40028d070f5a152c236802719b63ecc653800519ae08a466d81b51a0e147c3dd8fc100ae00bc0b28c3e80af001466d854b071611242b48ced1d860002013c15700ea015c10182211a2a087c69280271ec631ca10fcd15000a0c9c25c84a70c42345c690826d0826097c1fc8ae6804f087c69280270af24142110cc4301de345a101c15700ea166400282230406090453b420380ea088c01c81b51a0e152c0ab8203044200ec179881103810bce03a822302ae00e40da8d07040608843b882b305e6059465d42f38076088c2a5869b0cca111c755838a844300141938d450ad20f3412f826d15d5080e00284a7064612d432282bb1f6e0b342308b79089a0594656415780ea160403a8039040619140028323059a06d40ab8ce503b2341c2b58d650442097c5604157879e080c322800506460b340da8d070ad60bcc000815704422b02101c1b50406346469383c91a0e15bc68a43cd8ade15a469f420384060f3c0da8d071ab215bc2c042039ad216040028ce50446154c0da86a10d3e15bc66e8549196a15dc61a8716807301d410183cd00ea16640028203047a00e453b420382c601d418e832305e200142cc8239007212bc34e84b5198e12141018a9f14c22a4c3398d6d079e356a101c69d14f60c7419182f114b212bc25a8485040629d212ec69f094e1a6c25a86630cca15bc231421d8cca420c231415783b20f3c0ab41d99a320aec6b4407584ba19a403a41579a2e0aec6ac407580ae055c2d7869b0d3e1b9c9ac81570aca158429a8623094e12e42098005064e09b425a846100ea319c0388f0d01a21cd43ce821d0e1a059c10d90f102c228c4517837f03b11e760028c3f01de000239ac0750f5a05443c7470d9a3234541e58c42843b0014193826d043a36ec6b28d211a7e3edc6c046e78646515c0abc7690a82055a334c25d095e0c7419184b502c60594334803f0dce0bc43868485100919a600283230596015c19384b9094e12d4135862502c2106439a8e8b08c619a42b182bd15722af41bf8d371a8a113465642bd800a0af2334c4b5094e118c34d800506460b2c34f86690f660af63ce8cd719e60af465347b390aa1da23ced04b05760afc6554735894e12d425c8187064e0014135832305961a6c0b084191d162be455d892908c64e5c578425d800a1e7412e938f0472018c39a8323096a058c03d80ff004a1ecc64180ed1a9d1ece0478c9f01ce353a39ac1650f3909763ce800519d2347410d825d0e6a1ecc52847358e6a1e7212ec79d000a33a468e873504ba1ece15c8a728e6b001419192a684bb00146748d1d0436097451e8d3a84bb00146748221144e097c12e87348f3b324c629473599061c6c6b943cd997e0f4c1ea8d4a85e72e846a94161800a0bcc0b08cec85e7097c12e8c8684430014193826b0e3629f210ec25f15d505861308c6c80eb0c9c18e8289000a09b40ec807502c208746a583c7189d08761e583c31895058610e822104be05843d98d08844312d42538461000a3354224827b1675087625a84a708c228b45748161089101d6002832704da33c463b8c5b1ace355c03a83d11459076669780ef188d0586103821d188101d60028cf104be35fa02bc057198e362c03a805702c200140ec82410f1d0766695800519ee318c1108d11047a326a03acd2b000a33dc0b08c6304420c8c6b880751b160bcc6c482cd057618d4442879d03b234446a385651a0d0bce2b1876900ea362c0b08c631a5635c402b800519ee06d468882db0f3a223415c83cb197a33746a340758e1a015e0b08c630e6a35ec17981b51a0e001467b8d2b005a088416a8f691b1215bc6a383cd0ad2361c3d6815119a6015c03a473585e606d46838d2b000a33dc0b08c63044200b42b185651b12351c81c87351fda3a846b842f3863a0c8c179852105e1058603281608e1b1a7c34e92c682c335c44e38d110e1a325c3db8d2b096a1eb42578485036a341c0028cf704360c8c119856328ae05847448a56992f271c68881b51a0e325c11985611d46404264bc9c71a221c346b887b79af60f3c6af470d8f5a165c0028cf71a56086c18e8375095e12d43db84850d3e1a7453b868d0e1a2f123dbc1b51a0e152c0028cf71a56086c29087b7046629da3dbcd2b1b16001467b821b1af61edc3dd8feb0e2e057c65e49c782c60c7419181df05e2) (ReplayFast.packedGroup 6 0x44da428c5670b123262410c0711041213e29a83a8908b157c3d64841887614a241ec16d0a0210e487b90409073241c86988fe906345949b145798a0215e2171c32d05c51bbe1af86ee8f9705bc3e54267800a099a03ac00500e920ae2a682b68af305449d942ef8af20bba410c0052111129e26a846a85ff1b4c25341b983720bfa3f2c4d5191517b627185ec8f67158c842432786320c9a036c56700d916562ef91de8a83165464041f98a8207e2171c2fd05c51bbe6188be88d9b503496446c7a36e4a92352c31728e11a2e2b086c6864f0c9c91a453b8a02148436642bb86ba1b5c15d86ee897713fc98c4495892a130c54144958982125454544b98da61aea24ac3910bb612543ed93f714d512562638918872313142608a8d150a131c48d81a3023a29b4935829d14710dbe1d7853a836f09248eb4161948e144200bc01706de0584454829910ed06d634d832a8367028c67f4161802e05841c881b32356208445681b5036e06cc2e484b90bd622c444d84cf04d64d4c24a87f51ef2200c39c8ba7105512560dc81b30d561a9419c8645242221fa1c8c01706df068c1c8416182c2005a165c367065505860b081b3059617ac8d542cb836606dc9a9826a82c306cc0b08333065a4bf4165888882c306dc0d9826b016a31bc2e4829f25fa12e41b7816106be125416587e4892b06d48c987b30ebe232c4778f7d09750dbe25c85c9036e0dbc41883490d160dc424a875f1efa4f145d388409063066c422468b84ea06d40db834906e21d743af88031efa1b0c2fb828906ca1a2c41884bb899e4f121b7c4b90b9209d41b78851107220f44038f7d10ce213c34584ba907312e442884ef10f6069441c487b836e2e9a428c851108a0d9425d483d836a06dc36185f705120d9441e4867a78a133c46247b38f66464a172c2a305c9215626885429043005c2f48c6e903b0324a0a4811804602223fdc6d324cd1f9e19b8c908fcb224417e88848f9312247bd47178c8a1c5a3e0d1330a391dc627e87708f771b646be47b789fa450a3d9c75d1ef2200c39c479d85fa0ccc7cb86a88ee31b64085473998f2486c8974735898a144238bc1011bd91c3627786c28a8f13642a2c6dd08d514ee013855e802f005c14e886689730d9c0b04017802e22a20b0c1b5036e348a010c6d90ea100762738186802f005c1ac8877052a219a00bc4b9003a219c00b8021034602dc0b085c919ea207225cc01d0e2e219c01381a30a76151c34d86630972005c01080b7104205840508545191a40bc3864717803a1a6c165c1b903660b2c0918c58803b06dc0dc801d06551c3647488850c9e235200ec017003a00840b680b700650e4600b81b7036600841c88c6e8def13e426a851c8dcf009c294468b90820d9443d44bb836a06dc9c7861f0511129e2ea84a70d7a12847e144a786323f0c25285c6858b479480b422b8d060e2a114c07b038e08da0e8c65d1d0d06560f5900a827f04fc25d8da701d237f203fc19515120d641248321045201fc1654195832a0d641248f9d1f1a0744162822b03a20d640ca824924b60dd43108a3325e6008a162c26d03a601246e9422b86b20dd4370808883a3065470683591f1a09247c8826b03a208ac47380d1268108ae124826b06b206547cd856d23fe3e748d4906f00d2166a114c249032a0d64114923b15120caa114c359049208a41368195058a0cac03fc07f00d601c41434229832a17240018e0d06b2060412484a70a6a17c48578287045219a48754229894e15840b291b08437086c1158229044e36e2115c21b1d5e08ac6d9421b84364d42253c359032a17240018f8d1f3a011c6e9419586461a6c34f8005059a065453e85690cc20c8c00282cb06b20c9c0ca826b269a0dd408b868a832b0c8c00282cb059a1a8419384b90d3e129c1ac8195030200e405e828d050e416c3e493068d630a346188f0a832b0c8c00282cb059a009c34f869b02ca048c33094570ad248bc0ca8161146d1a2e002832714fa09ac3108a328cd3006400880b88c2f31ac0c7461189a2028c2a1449d8802127422945998662201c4058f930e524e640be43eb84a20faa2c6c4e7021a061a2c3c4890b0310c428a457786fe0f622a9c5631f890aee15d86cc8a9713b410145218d0619f42a444af898e4612247c4f10305049e273812722b911a627385f3016a36da22ac5f323a5112627784c10dee434a1fcc73908a90f3612480a901a244b21c5c5010d910c7630b86110a91099e133832a85ff161c31f854880f301f403c802485e741c48568416857b0b4c8388468857716347e185bd204d08863e485bd0ca617d210fc5bd2369080e260851080634b8c0188d2c83b313dc0ec41fb8e321fd46968c710136172488d41d986aa3de44018c790d86030c2fb91a483831a446fb868a82af012c6e283ad0ade18ca08ac04500ca0f741df90bd0abe0ea203ac04d211101b602186b0805300a43f3403b898a13bc61b4039808e417a017c43709961fea016c045074d009e01380050d3e1a6c191802d0ade33741658662805b009c0ab800506460b345bd82bd009e00e40da802f005a01b47c1402d82ae001419182cd16f61a74601802d095e0c7425a803b090a0bd45fe8ba30ce60bfc694403b82ae12bc0178027000a0c8c1668b7b057a013c080869b18021a74601802d040a)) (q (ReplayFast.packedGroup 6 0x20ec41487db10d6068c14e88ae904f20a43ed81a30336209c41648299066211c3bc883310c613140d1819b105a22d44149273104f0a7441348638336210a419c779106623aa412c4c102d613b4412869911e214443d28f79091e153c43e482589822092419c16b09da20ca41dc16b10670de41bd8697098a1d5c3d387348ef3021c47288bb033620ec0b5886311a21de44194863810e068c3ed88a5053a218a470c4cb116922ee04384f511751de634b837706f60de4265864f0ef122060d180871102238245dc19b1075220645584ed11020ddc1bd93230c8a235c260873f0a2122063ed829d10d1211e0cd8834904b13b4412431186f60de40b59022861b0dec1bc851106221e94187830d0ee91bce379852886230dec1bc816106220c4c81146f3887a28e200bc505002d055e2738157003a013c37983ad0ad630f2419c089110120be0329105217920961bd83792045208e04d8a71080111e64708087834e021c4554453880211e4229455186ee0de42a84817a5c6134c75a4815833e211a38bcf7d1f264b8c38b85a2901f13e43ee4749854a1d223bfc3e91b0a10e40b981710776167e4748025073e118a1c4c1d903f5021e0438389118e23743b888ed09f6167c0d28c6f103d1dbe3c484fd88e246621c4c08709f231b427e83890b3f231c47586dd021513f604388c70ee223b21c4c697010e0684236837b06f205a426984fd071220fa27ec4d302d20ccc34b837b0a5614bc1bc8833053213dc2cc8757225e167c3b7438989ee1dd40fd4087871213f404386d90a3a136c641454587521f921c4c389102e13542a247778dba14721c4c1a1010e0ddc1bd8379034a0e2434b84cf10462094407881502d613dc21687570eee1c9c3bf8c8c904b133c34b837b06f220ba411c82511750e2645c8389104522d61bb837b21a6193c82448178342021c6438c8b116a0e2440b4c8b834a322a646cc7901be1002645c4c90d32021c1bd8379103e20be0b4882f09ee1dd438c8872905f0e244174817834a205a641cc83103d321e04388bb034a20961c48824990722dc1c4c42d07113206290875098e73e4c91b45a7854a44c2184c3930b4e19148e48eb10b920c248174c6f89a631ba043c087034220fa637c29d02d21a5c1bd837909e61dd438c87f51a5a0a649e2809b10f217247cd88689167191435585c923910e261bb837910e613441c4478b8b9230f2043c547010d1e260b5837b06f2127c395818e85770ccc8c940878f1223ac3c588b305761b6427e83470d2e05ac1bd837918de1d5c39381910186182c0434c6f897e147215dc78911d622cc0d2878b068e1a5c0b5837b06f20aec41284d30eea1d5c38c8727255e037c0c842bb8f1223ac459878b068e1a5c0b583c10a160dec1bc8c6f0eae0aec4038727278e447215dc3330d2e05ac1bd83790eae0aec3b748b389ee23b43c586d91f9a204e14c88788f171e2c265869702d60dec1bc81a7102631cc45984fd1902320c3ba87191146042c44e4c8389ea0ebc4504c81834e204c6408c7389961a5c0b5837b06f213dc3ba87190fea4b8c22685a28f171e2c63984a7034e320636c88b298e713dc639476f868e14c429588070e4e1d7c8cc818f0ede464a63ec16b06f60de424f872b0e460644070817c8f131e241d788dc98ef0fb44744c738d2e05ac1bd8379034e204c269849f0eea1c8c0fd88a311391e2e0d3889e8f1313d40b5837b06f223ac34b878b112631cc393878908ee11d4097866d18de127c39181a5103e060c45192e31a5a21e4463810101363b549b4888726c6235a637cc6f11d531ce475869702d6311c637c4d318db069440f478b89ea0dec09c84770f161cac8e54813834a069c4094779a18e1de2635c5930229030628280c098c707242d782408b43168466f4c5d8cae15220ccca310331085678a8df5042a3be2039c249055609b40398f9a97ef0d7c0f58289063e1d2241ccbf718250ef641c88f6824f0fa42f6812702da137c34d84bd1082271c1f5843d0a921c2497083bd0049316e5d08c599f7a1f9a629c5e90da64532627c4cf18d1311e1bc837b0ead310e1af913c98830e4c08e8d510d7a10ec61fc3b11195169e26e92310b4604043ff92b90b4d30de03587aa986b13643194c3183fa4b4a5fecb89183e193c6164bfb8a2613bc2788a2097d317ac7cd4ba1898631a25bcc3171f3d0aee24887930fd5005e00b82ba8a77005c29d42c5802e0b1203cc01700f1087e00b821e863b005c18e4521802e1482033c01700cd2ba600b8c7c80bb005c02e4ab9802e374a3b4c0170ed11b1e00b86c69453005c5144a85802e34e253ac017248d1fde00b87f68213005c0844541802e1502539c01723cd296600b93088fa3005c3e84a51802e41e2523c017236d28f600b92da8e13005c3844a39802e48e2518c0171e1528b600b91e4944f005c88f49c7802e46a2477c0171a7923a600b8fd491ab005c8b948cb802e45f2462c01722e122c600b902c915b005c8134549802e1522012c01700491af68f784b322d512c607a8d7c86370c6c25886bc9153082477c489b9e2a3b7c1068eb29123182c945488d898a43648694889839246aa2d2d07107470134233438f871e0e8c2d2488583da035c145487f983632444cb45bd8c5e16f4318487b847e010c11c487781e6016c37248678556) (q (ReplayFast.packedGroup 6 0x23aa187c009027622ac198808706260da434e816f08f2131c9c0885b251a23ac443889311c20bf41a188d706e2150c2af875f0ec6231c7be875b25121452186ca270c550c2e38c87a50fea34b49448512843f002419f869708f2131c0b4837b06f21dd438887190fea040469685a30d56026c32285c92211021e043883e82774c0c043813b102906260048479098e10bc2a84087831211e42788009098e05a41bd8379010e0c3c34b833f093e1d6462387230ffe1e9c2d187a3043e4c0c44f4087810e1a5c1874087801205a41bc837b08f2131c27887590ffe021c18586450b460c3a043c00902d211e427884c706f20dec24f8723010e04043888d8d0246222a185c00908f2131c278837906f605a424f872b03121a740438467061a0c2c19b833f0f12222c0979111112a472c46f85010fba059c8bb806511de15cc635430d861a00240b4837906f611e426384f10eb21ffc2e48c71061f021c475430d801211e426384f106f20dec0b4849f0e4605f404d84671f1e311c3d385130eb21ffc0c48087201a0c3463888c9085622e430583db0c550c360048479098e13c41bc837b02d2127c391817d0136311c3d38513010e0ff4464830d06a221bc7cd91c510b90c360048479098e13c40b48c470f4e31f4289421f801205a41bc837b08f2131c2788c470f4e127c395870e8313021c23c84f102760024263816906f60de44788697067e1c4424f8759188e040439187ff0f4e05f42d186ab0a26026c94486450f461724466910911b5021e18780870872137c0c483130a020c343b086b90ca6087c1c5822b09910c3626f8fc2831304ec36988ec810f0c340c4800902ea021c3da88ab0dae0c4a186c4790012131c23b8d6f06191b262b783a488ef0c3c23c88d709160ebc45b4313827623b2188c3af27cd0c3e18784790a4a11e446e813b11da13c400484c702d20dec1bc8477093e0c44189831706ba0d8c45588930d920bf48cb888688ef237409d88ed0e56472c4498363062304ec3fd88ec861f002423c84c7061a0c3c27885110f4e3e4c0be831301be34ca09dc13b0622067c41f431188f213bc00484c706f60de48bc869902d2408c3938807225e31e49a191990bee030c097866d095a0c4446e413b88f213bc00484c706f60de48bc87a70a261a640b490230e6a1c8c3b78477086245a444b885907d217ac8f783af02751dbe23c84ef0012131c1bd837922f21e9c28987350e4603b495746b589be22c435a4735801211e4263816906f60de434c84ef093d1c5621c93c88e2300240b4837b06f2205a364c331027213d430b45ff87d240ba2e9c43f2459132634e831b115a12f42df8fc285ff17fc17f431d873a0e7c18e86f30e150dde26e877e8013002423c412780f64de403b80248013207c00481270a4a1c5409388eb06ee130426481a30e22227a1bbc37709de1a640d1819b115620fc1a4816b0f12311c09788070e4e46648978c790cda17dc2c6c0c3095b12b48d7437791da002438a812706ee23aa297c01d0b1a04640124401829e02c40af801c816302ac058802486ef149427385050d3605b41bb84b308fe182c20043778d3605b428284e7097a0ddc20f84018da61b221bbc5250d3605b428284e7097a0fbc34186d31159049e38a88eb00121c5420081270d3613bc0b6811d003a026c1bb85d28803049c47584ef11ba122445b811d003a026c1bb8c41118d049e08e852f11d6066c00e809b107e23742788489116e049c1bb88c6824f45ac93584ab10d20a54093887886ef0ddc1bc84c3085e100452985128a5f0ebc82092610ade047447588ed003a14bc7fd47158336068c41f84f10d2e13140b58c470e4e0de41bd87750f4a22ac387c4f1098a0d1c928452591ba121c46b431186f60de40b590c906aa1dba09dc8a1090e227a004c81f027611e4188800888ef10bc44e4311898a1a64186847680130c4409d8479103e002434c816d0346066c450882d061a130c260889d06de227a188c47902761a6440f800903360c443878525023a236441a830d09921c4614e846910bd1c3e41b88cf061a130c46087db053a2182292c69902da14943878843061a130c1b788c88a4b1a6441a852506191c3e34d869902da20fc18684c30ba61496264926b053a217a188c4ef0d321304188883e8277207c09d852511d623b433ac6d3229a17542f08c808ba7157c46345318c0a08aa297c69b107a047400e452b86ce216a094c4e70872197409484648a4b002446e413b88f204ec23bc19b107d0c361bd837902d613c4811413b89e220ea006c3690e81002640f84790ef2231c3bc84ed001210bc261800d023a055c1bb837b06f2143c69a8d3120350036261837706f2208c00e4009904a068c23c84ed10521a5c004889d085e0dec1bc819b0a1e20b43d2816b0ee900262768531001a00241bd852b0a4a14bc1998827053a1cd418687a50f4e1e1c7be93e508ee1aac14c82dd02761c3c38887150f8a1d543f585d30cea10bc2fd8112904b021c1bb837b1192239421784ed09862094080811d1f622362412c08711ca130c276842f06f620cc28787a50f0e4f94336818709c2066c46c8825108520ce04388e5098613b4217837706f2208a414c087098a133c46144c9810e20a446884c9118520a626084c3117d209e34b83108ef322043bc84ed104e) (ReplayFast.packedGroup 6 0x278a45dc32d275921e643c8a0c90b3053c42c489fa6e61fd215bc89f085e0ada43bc34909de434c327829f0fea1ffc3ce887710061d6c3618ba10bee4e8c4ef48a5914a22e682087db233649842b783af0751229645284c50982494c2348bdc914b2dcc5ed88b506aa507c69980c922b204bc4cc85f701860eec2248bed16660f342978181015e229245bc18710ab02a442a48b5833627c2459c16d04920d7c3f588af8bd24bf461e85710ccd22ae2f48f9a914b009422080ff062e3f4243ec4c110f9228615581b48f2302a40124577891615da15bc0e718f233bc39387291efa202c83d93c521a644bc31a864d0b6e0adc45e857f0f21227e27881130a2650543d287a70f5e031c7be86fb112922765c2848b075e2df244bcb2716360bf463d4895900646647bc8f6d20f64f1415d86350aaa4c6c0054893838a4bf2445c5e91879221e124826a9103130426189fe90fb130c60648798666434c35489d70c8a0a7c97f89aa90ef1314a0489a50e0a144a435c299139d218e32789d690bf092428083670c1a1ec486e867d0d06486451388890d8d21660a2802486bb04140ef935710be04f40ec81df020a17a44238caf0bba0dd418c835d04da07144c68c0f085e21645fd413d833e077a082c1d90dbe077a007c0f3027a041400748598f4e3e4c3f38b86908f068c0ef46cb945a1b2a412ce2901be399240fc1eb274d207698e8ec083bf07642a381de8037006c1df41df83be309a35ec3e9207a2962358d24323de1af47168c7683bf2f8c40f81d903be2f8c23486b10f8b18e40d446b188d2179c2718db706f6026c14c87c5191e272231cc1e925fa15c42f38f9b009209240b786b106ca3bec0da90cd0c76271c0fdc5950a91077e5f1881f17c607ec31c81df05321f145a1876f90e63ef45d04639908e07642f4860f0ede0a7c31c842f086218ac53f85b117e518e630781d90bd23e6c0548c3d25fa15c40248249033613bc28987a51ef2200c509941510323db439c80c3062e0d7c097881d1df622140f780250d8e043431c80fe903b183c42c91748edf130c60741fb97c61dbc0ec81fb250e0a74583476f83b221ac0ec8863104a2074217876e904b07642f48f9b19422094615481d8bba207414c8b431392028c647486b98a630aa431d381253e218a434cb0d00492156057802490871c24146481d927e2074480400fa12e003a2eec4c7098625f222dc5ef0bba15220ecc1d91851077e94f81a883b3077c0ec81a7108507ee22d885483b3077c0d381df108e21ac5f1829f10d226345498a130f6e183c9d1887703b207ea43bcc2b181e028c09d8bb490df134c2cc919890d706940ef48698342077a431c29916a51f164b48299127d077e61387c503be4c0c0cf8a1318562634430c4f1098a0d5493c8d2d01da037ca30485f96a20a5c54947c58346077e0ef87c50351217607685128f8b1f14421cbe3103f0a7458247c5984e2f8c40f816d03be20940db8249053e210c1d987c5098a183c3718a1310b22174289842f181d217626287a50f4e3de47be819120f64f1406188350b920a2c8cd91ab213e18a242cc2490236256a421c7c50666269c54a8a7f189e1e943d788190df60d7c1b8931b14b92096124869d06ce18341958fa901820ba6174863f21a1207e22d88551086077c5f08b2f13da123c3938f791efa1e945f089ed09e2131440f93ed0a25077e0cd8847253e209414e892d1606077c583883f21622bca0efc5090f6219b41b2885b1662491455f81df05c62b3a412cadd12d2442c412485595560a6456e484797c6210e14c8b50907f228c7de8c4e907b0cdc0be483b891e3de43d284f109861b5241bc39f08cd20d641a8b86824f16bc0939180863b1a742848841063920d63278c1c906716d484f859a905b1b6c89d48298e8614ca413c6f10a6520968588bcc903f49cc3ed881e904713142898fbb092d207e5b790d317ad09567c98254902f10c48b14815a1aa45a2116c22d1b95204e98088a28dfb13c437e848e83b330ac0ec8a128ff7173c3aac5fb0eaa1dfa3f5c69f201d1fa607f80248f8b0d241a38a168f231f1c3bf43fd87fa0eaa004c00910ed00c600480308f13002495f400f8012003a372c0090dc9002e004800a8eff00243c84533801214ca3bcc00921d91bc600486f08dd30024374476f85322d0a3b0c5eb1d451d6688d910d1fc91cd6265864f0d591ac61b2816f0bd609248d68f9b23fe29f405989c724b61ac2395c0ed1c051c461b186d78db2499a2e6cf99087a1c2205dc1e5017641d43f4455184920d940b7869d0a121ec4306903f06563ea431f82e90d2107068ff81c08a5b22cc354452580120cf41aa84c50a260b5c3d287a710063df48cc867b0d5618d42bf85550b9a14b2264cc8f01be03b4a0a445b853a116a24fcfa30f4d11e615290e080e7289c039447789ce1db21fec01508890dee2f485070d3605bc0f484e327060fa4a23903d0ade405405986c707620eaa1bcc9c705190c4e3ef85e925da195452386c70b52189a187c75d05bf3de410fcf6b112106261aa869902d63de440182df0e2504ee268835510aa463c95740878dbe40a2004c087027622ac00492251025002623c800911ba13b42928313010e4e04475821f0312231a004c313010e002423c84c702d20dec1bc830f11ba13b481186972702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc41c46938b5e18aa1d0c8c3075e1a4c1bd8665253e043428583a10dc61e742ec889d11b91e763ce87d1117222bc600843111e122be2249397132922762188f508fa30a6458c479d917e2dec47688db0aef4e5c60043a18d260dec332929f021a182c94687cb001a0da498b91eb09460ee433e83a10fa215dc2ec941111ba10c479e4577931222743ce88af1f261c8c3d388010a2a22e421885768f3b23844c388eb0c9e1e744ae48eb8532250a457c5eb066222ba44ec89d0e46200445c848b0aef15dc600489d931217ac44e832d11da22be475817c913b17ac44e88af1a5a23ae7b7809b0202105c07f8f4b259522be4a4848b12991a4e086850b03520ebc086869328220b7428a87a71f2651145b9896d0fce36340838bca8d271a4c9c0929f021a22bc9f385150f4e3e4c45c88eb11e314543d38f9326c623b614c894091d723844398299162d238614c893491bf4d8c4ca48afa88a4f9c45f88af09de144c3d38f9305322ce44a087e716291a4e086850b03520ebc349866511be1764a088f5e91bf4a7c08688e127be237a472c29916b5238645f85228d27142c08681a9021a142c274869302de1b8c006860b242e47aa46fc5150f4e3e4c7be88b90aee2e349b189928aef0a648698b1885c710bc37e41e1a8660784277911d10161d6c9ef851283c30d14171857703c2184414c8303149d07865a48bad03c22a1a171c94512a624744b081e183c20b8a46ecbc312c62da49cb8bc691b70a6459d48d9852e299a46bd38b04e523467bc8803119f31e4940912e919b10bc4fb48c9808a1f52463c4df07de0fc445888e908c9230e285810d03510e862ef80b3084e105c2ca83a10a9122de0b8933885830bf416048af97920a6459f489797be0a645a746438c8602b401245f19dce0b6478142cb8d3a09241654119804a215408c8186876f0edc93542119b9e084476c441589e232521dbc16d09ca02d41f4841485770abc89b410d821a314c0868501057613848cd87db2082047493085f10732061c05488590fba42141db88ae8577043444b92d727fa066c42f88b7251a0ebca0893e7117e31fc15d851309e227ea45fc48b11730a645a5486390c6283244bc10d0336225c42f92d727fa22fc94688b91166456c0648b2505fa2c62460c42f140922fe9fe8b33117e1454288842f09e227a245fc7a51ef2123c4f848b981ea216c08d8751062e4fc244bc19b021a22dc45c885f251a4b5c15d93fd0a2a144421784f114090aee3d786fb05320aea314c60b0ea208ac33e8a270d8e16bc31442bb93960aec44b48b9916e19942ec8f0e916f043407a860b10b61d4411583190cfa289c97886c68bb32dcc5f6864f17b514ee1b485d90bca148429d862123d522d61d785f08b730d243d285b90f5d17c62f89040915f046c25b88b6914b128c74e45c78b8e15222f8d10324c1177e2f885df0a91190e3218024845b08b410a441981ce037c7194415882a336420c4895800a4aea43cc431085e2fe20ccc36503311df621f84848b87170c2ca4643a0c61fca16ec43117810a3e020801c825310fc32140af815e071c139410d821a49cc16e828f098a130c43e812918350a3e0869273096e046c147843909c2466c8f490cf015201e442c8166851f0b745f7828f021a0b743be8299053e293a3bec11b038a1df497f82a51fb249f4851926926490a3e086819b24e60b741478bfb10d710bc60c428f821a12dc147819b05ba21ac1a384f10f4a3de40c880c30492183c94e828b0dde1e3a435c9f510d627d425b828f0fd30a7c4d742dd821a046c93982dd097e061c43c87e924a521e608d84390e1d1fa6086927305ba130c26087e905322d023f4c10d24e60b7425b828f264d0b76086811b24e60b743c8c43909c247a4387c3af219d0b7608682dd116a0d54277941f0a2234cc8ac8ff90f4a0324097866d1ef2200c59984b7051e1c3a16ec2dd021a066c93987910fd221e423687a50f4e1ebc7bc88031efa1bec2478c79225e031c44a8b5a8fd31fa4086479185ba04340cd92730f2221e61888bfa8f2312dc14787a51ef2200c7b69199025e19b4387ced50f1e1ce216ec2dd02190a3e124828e85bb066c939870f0f4e3df43f482dd10f20a644e642dd896e092416e828f9f220a3c94e879090ef054476a47e9896e046c00e80a9015e22f2387cba114090a3e0e28077051d0b7614f89aa821b043416e88b90982131443e8c2517be0a6422a8b4e85bb22e408682dc8aef0a6458e43718fea1ffc7bc875b0e1d0b765f792d705ba0a645ae42dd833630645c78c23085e2fec3d38f7d0fd2434c619410d9172043496b82b789861304604410d9172066c0b684ff056e139405a926b07d2046408688bf07760ebc1dc802520c6009c04c84bd084e10fc2ca8ce127ad0ade43b88a5056e0a645a28b4b085e31a4a0a87a901c61dcc1d7857716790ade43b88a5056e2e0c5bf842f18d250543d48773075e038c2bb8b7a856f092443b88a50692095c236832d056e1fa460b8c690f4a1ebc7bc880310321bec7b6919906be0dc416e8bba8fd30f3497e88ab0092060442c801d015e0f3430785e925fa22bc61e8efb087e18ec44287e890ef4b5c43b48bf879a22f61dd802490ef22940cd887711670a644e54877869228144eb8a0d18d20cb443b87af143e1bec459837105fa) (ReplayFast.packedGroup 6 0x36fa113c4ff004e2a8c5208a7914f60edc8308353044e13bc2fb8fca808f007c023837398ce0842023c05d0dbe007c1c8885b008d07ce6f280e31ccd07860cf92c4812f0e44023ca4b0dfa26aa00fc05d06e6007c04b8061033e02040b193d320ae41dc01387ed1f2209ac11788bf05a2011a0e3c68905ed025e00f805d06e6142c04b84390346067c6318811075e071c0a885f0838f4f4ca178439004e0ddc30d83a90fda011c0af92b1038e119a04bc01f00ba025c0cf924c812f0ebc00f805d06e6068c0cf861b0fda318c04b815108c621b411f9035259e07cc2af409780ba142c1b9801f0346067c30d87ed0dbe204427484ff285e009c0f088592562025c366455f8fd6289a231c6250b56164413741e198c64f4c408804703c20b442d5886d2069011e27f84850776133494d401f803e02040138463003e011c03d80770c8605c42af4463803e011c02e84630102058c21c8373034601ec0b285750942017a2bac07b0fba1a043448a27112e08bc8364463803e011c02e86db0872020403d816302ca0c1c0ac83a908c6119c4528593270d071e12e909c82b701140208462803f011c02e8373003e071c2f58c63271a056c2ba86810d1216442a4826f0b2a02b43118167230623a20e3c047003e071c09f80ad10b2059c1dd88e8803f011c00f8c6302a210e42f8c4ff090a0ee434086c6803f0ebc02e81c7004e04fc0d1801f0cd202e431185ab01263c320e3c011038e0904a2f82368b230c7c12682f50d0215222bac2f705ea0aac0f88642844f3e4c6968974803f068c334823f003e14fc7ed401f83460dcc9c98241236241a405c8265003e4f3a023c05d06e6011c2f5938d0346089c05688590aea17c403b85908be3142c02e85eb271a089c056885903461b7c631816710221d04332812d0d022a422bac5eb271a02b442c857500ee05943218307226e056415787408aeb4e34056885902ce219c9db83072225089e09f8273082e02047a5404780ba1b7c1b9850b0be2068c37f8047007e02049c59069004e4264125809320ba19948d782270c42188c0e48574808f011c312826904811bfe2f8805d03461b7c28586ff007e02049c58027060e024c0ac822789fe46bc113843f148d1bfe02e81a30be20dcc37f889b11851bfe18381670452444c37f48c3804e017436f850b028a19a427f8811118641a483182d1044d230e1838228917f0bdc3448896913716c4a3445f180ba0dcc09f816302ca17c41dc8897045e09cc3108a270d0212b244bc15905e20ab436345f1827e01ec03b87ed060e05641dc85f10d8e188431284ad24c608e481884cd04cd219e0598643060e08dc002826501ed05560aa88668be309cc13781c503920c7c83181e101fd16460b288670c85011e0d1815102ce011c878906d003e07140964397a0c62ba211dc23b0b223f6a10ec21d08c9089e27480b920d23fda108c211044e17c2116c045072d088e44d8897042e088c7544215842a08b46eb82191dbd22a64cd8000912f22a4769486d80d2018411f485b833e017207bc17101ed1b3616884bc8be3083c6e142139b86084c6f2456d84de15b413545df8fd6177a25ac9c70b350b4625a93af065508ae1d7802683c310fc9d792710a9105662d793bc821b0f541e48dd880bb08ac0f0810d0a160174086850b035205640f0822b1afa0b42115c22b0be210c41d78bc48be3056411583af28223d0203cc0791ab9170e281814b0331056608681590a1649ea0acc1e10a1603d40ac863d0dc505660f0802301ea12dc28586e302b217a41f4938303d2511c05980ad00f23e120acc50b03c20434011822b0352058c0ac83af060e504416e83451d1e17c42e18f1a83a3137c0e845c3972e2e541bf8b928b17140489d438b916e1c220adc15b02aa190a1a2c3a50ade1b32115c1e1021a142c1a2805d045501be03787dc80bb137421c805d035108ae086850b0b1606a20e9c60b01ea216c115838b062e19f436381d32869162e0f0834509620b460ac8439075e048c84985930d1a4e1c154886d05a101760b785030b8610e409190931f9e01740cb4345821a142c0d4929f117e230c19884c703c205641a2837b05320a7c5a2842f19223e4c3d388d71742225a0acce9f150a05621a2c50b0dc6131c1a282990b1617ac97486310bee236c957809b01be03b41398d9f155a105c73583e11d79236e38c88030e1a2d722c5c331053e0a642638b4b168a10bc6488fbd11ad0566152836102b244dc2c58a3c91af144c28a84ef09162cfc8d98a4e9187043428581a9021a489447648bf86d2216c0f048af92ea122c4c344c9898e132244ec4c5098e25ba41cc39f0166105a29dcb91184a4d8c4cb43a1971e237c61141e1875e043428581a903c214ec1d0802702de157c086883917a22fbc5f6883f12d907861d081e1107317a426f86330cb2194c3a0c3b90d8d078629d83a10872043428586e321260ee41dd81e11d3e1a0406784270d8e289c474862726164d920f0c3bb077210e4849866d004e05bc2af9433253e07849c3868d0c7e319441c862d0e82033c51c88e900f6119c0258d9e8e8313fc3a08429063246747584839860e052c2fb829927d2044c74a8b288d272f44051896c8a77182c8f586830cfa1b1c086800d019e03541d0802702de157c29d869311d2357475e88d68f3b)) (q (ReplayFast.packedGroup 6 0x290452787f18cda1fc44614a4f89de1b044038f9322d22b82520c9ff02de29045278bdb06de0ebc16e4a4f888e507c277916715c12906277916315c128ce243916693ff067c4ff4a17890e261a4ffc19b12d916562ca8b94857b3df47c9833f1a5a4b8c355809b0202172415e450f8862143a4efc42f22c526962438b828c0f181c1f487ed148e232c1ce93148fe7138c35e93228497092c3f946ed85321bb458c476f8cba4c8a376c2990dda1dbc2588b5d06f62d145d087a71f2621cc4ef476f8962066c1b689370a0e05bc14e8ab3134a1dbc55346ed89620a645ad836d0a161b8c5ae86ed13bf066c4a046ed869213bc1b6829d107e2abc5a2829f017e4ba40e285f70dda3f2a4e7c29d1255272626384c31301269e57e848b15d5269627186bb27064c8c01186bd133700fc8434991984626548c88b1092672c3c8b48992922324cc86289229163265c8b48b128fdf121c606459f89ba167a10cc1430fdd082e1058dbd1da208647534225821a22c2105c20b041a08946e4420b9dea082c6f9410d9222043448f491187860f3c1e88ddc916324446f145ef8bde196461e46c589be194c31646b58d8e291c4c8466ba1ce18aa302c2ab022243fa162c3e30f0609020d8c6d305fe0b140d842fb86aa3de44018c792686030c09791530d8a0bea2f0ca550546297a2e8c36d12d22e2217dc35f05f501362739127009906c617f86d30d6a22c42f081b111a914c636985310ba1164617f86d30c0a19ac3428590849b09345ab4969a7a22a5a087c10f023e00924adc7252395254e3cb854886e70c5c18c82cf0d5e0dca3cbc3ef0f2d06c65168fdc835f06bc0d88712929b0dfc713494989aa1192033ca7d00cd24fe0dd8e10926b503480e863089a31344957492da59a4d5248fcf1d1e720f2c6f249038bde2222450c24906be2282478c0f300610b2e0b682ca901f04bc407467f898a4f12302c6d305fe1674162c5350589164633f8a2d11aa1642162c605058923ae0508aca91c3093c01248df8c1e1bba46ec1ef166116a626f8fc30d7217842ea86530b5222c2365c2ff0da61b2c2f08fc291b7012451948d7849e2142420c31f059d0fde04d83f71081230ea258b9a917f43144f1489ba18a23e244bcc5f0a2921b606c883690cf15ac2b786b6904710bc41146098c12240a42dc60f267d21461af905c9083449400e42fb83d60bec78b4269800a09a22c5c6d30b15029e0538970906f183c8ba430b867e130c185472182d21c848ab45a9948e16a2419d303132920be1d789fa880b130c2024827814a48720eacb5f092e2aca095c65f025607522d4c5a90c5d208605180a5123d0c760b7831c903f0d7c40f4811824220da2a5c4870a9510060a284008fdb1a7c420435d803e0d723a0c3dd105d1cae1248f168dff3154410419586be0652378c23510a1185e1a3861683f31c240fc42218ad2088201bc037196500a61e580288d9b030c7cc919e8c5b17a431945f1898a17c22e8c6d305fe17422f8c33302c117462ce88c509461adc2f088d50a4248b22c6c8070e4e4664897934318f219b42fb812f0b19167646286b8814f029c572459b870a0e0c4134595973a125c56343a39fde0e8a202c823092e174424d84048b23196c35b4585a51e2cda129c3f304a5157e53a801c809b0774026804900390a3e01f828e88c713fc0f08faa872f17140be4373a44e2312168d2270a9109a612482d084ab289c87792a280db000c1b98a8880bb1e9c7be805c8083010c020929925e5017687a8254803f0174036801f26ad01b61d7839704d201b400f805d0bd64464865439780da216c2f594670abd09a6036805d04d2067c9e9942f0bd60eec1cb426980da017400f8375062e0c649d884630776058c0b291370c8501b6134801f0b0a01740d1819f003e0dd418c82690b22186c1358f910b2a01b4317459580ba068c0cf801f0b22186c1d793e72739164602e801f06ea0c5c134855f02c6059403b807b226e350401245858c5e18b42b083af077216ca2bac5af0a9109a621382690b0a007c02e861f2196159c1d785b3046a118a134c05d003e40a400f805d04d2157c1ba8319075e0eec88c92b5010509a600f805d06ea4e4c18b83190c0e4c942ba816502c601dc89b8025083e026413486308aeb181c0d1823f1fb619a409f455f803e118a274c3570fd5118e9cf80ef01ce36ba20cc4190e563e5220ac0c7018a1bc2034cfc30d6e137c8b6401f80ba007c124807f00d22fa42f580b304da20cc307801e85a307d40398785065501a602e801f06b209241db806902a2068c3f581c7082a289c877406980ba007c1db850b0346105487786df0c4217942cd8069034643bc03f835904920344115832b276a0b4427483af11d2467423342d180fe09241ac82d10ced105602e92a3003d071e0fb81c6876f000c3f683738b923282039c2ad03ee01ca10dc1f50b39078634d84df1b09025e1a68414808f15849b5401f875e017436f80970862142c02e801f008e078440884ff033e50bc0d18a7706e6086c6df90f924b10dce312862326ea09cc622906c812f017400f804703c2067c1b98096844f14e47d34047803e011c02e819f18ce019488c8083007e09cc36f85eb0c4a1f345518096808f017436f86db003e04fc04d8047085e10c411383b70c4641845fa43b798ce) (ReplayFast.packedGroup 6 0x37408f80cd0ff2057c0698609222e1cdc42040d380a603343fc815f023e029c06e853d06ca054c18f8a1b27e2164c09540cd819a034c0878d5c81bb0a940a491210ff23574066810e814f14243d8405383364914053918b216202f45868109252247040b180530ade072c94c8645244a0364436819f06ca037432b8378823f052c08f85c2814f21b48589433017a067c8c5922523822c340b181df021213b410a82d30b4a029c1c888e30a2508560cf9225238203641b285210ede085494c8290842b067c91285210cae197c0ef84ed2316051c436850b0dc60d940b78005058e3efc1d8878f0f56085455183908a43077c05388e10a42238c28a45019762431461240dd83be13b428586e311c2140473780dd1be1170e25b85c28a0326242ee851087230e44280851280fb01f40b3486d8d3621b415281492242474483e824f03ee043c35d48dd97aa43145ca486d90da47045d388dd063e1aea053c1df09da2384a2285110f4a1e9c28088031f2610bc0538981218a45a456548e38f4e3e4c3d28803014e431414f8b9a814f0a7c0538bd48e7f13042a584370e7d23860ef9207090e1dfe14e8afc8a4314849fb92068d0738ac0748de48a431454280c7a71f2628dc8b4829d121d0f9e05188ea811705ac28887a51ef21e9c1aa89991ff231e49a1841d0b6e15fc33784730efe408c04583e6873b183426e8501203e19f434188cb163e148432f839d1f91101e097840682f3131c8b281788abf0fa48f740d181a2035c2af438b89fe0fa41c5441389ba3dc475884130876232a467d35b0f4d1f8e9a280bc8f47128c8834603839a29ca146d3410ece0c7c9a442878c121e44143828d0c06416c32f8a508ecf23849a045dd8f4e1d9c2ee4791863e290419343eb8bce4c8c271865b0caa271c1f5862b0b5628a23c4d2a704811dbe32f8657138d04ae9a4812b18b91d9e3d38f930f4a200c26391571a5a2b4c8628b128abf157c47393448d770d940b788e3118a0b3a2f8d43923d517767be8f93126619ec4974117822e0092287c1ef1efd0ece34e85050fc5032e1ae850f0196114425881d90346176c2ee9303076617c40c182e30e4e2bcc99e897c8be326fc48089df14011646261842f17f5143e228850f01964c0c2c886bb034650cc2f846bb83461cf4a2285f186221bf22c8c3290346176c00f85910be216347c98f7d0d7643849718d2d18e2168c152810101361724322841705a641c47a5830726411aee8b48b0e8be3007c27881830e4e3e4c4c8459193120d6c1d788ae8a630fa427f8ce30772232c6db450f88a212c400f8295138109f613e91668197032c0ef432f94462714885890883a72fc44b8910b15c9032e0e980ca861730242458bf483a70a6422840cb8196143c19784f10a622f442c885f103a625b4185871517dd17c62c8896d22162b822c8c1d117d914c609187908a1f032c228832f24a60b8c5e8432f8962143a13ec4ef144103d67c98f7d1a5a360c63840cb83be1644228853100c203d42f8832906ba0cbc1a884f102d6262413e86bb03223db406583af115e0c6c34c858d260210747be817b02fa03cc3c4829323762c3a18dcc230916300a13ec98906a209f41498b1081eb01841a884f10d3a03d4448860b0ea2030c18d847b06ba06441b7867709ca1aee19784f10e4e3de47c98f7d0f4a0a4c587907b125e1e8c57e453188a21644194806106a214c427f84f1289e1aec3a2d41f0a211aee3d28f791006233c5f745f1896e139408d8187077602c2030c3e909fe1a6c35d85e709c64e0ca239323004622dc025865514b2018404780248a6314c407a88910c160ebc061831b06de513ca088d328b2312c4228835d280627c2287c01f0f310ca61b7832906ed114604f8b188603122c287411f823e059a04fc301013e12c44e584511696068c4a085f1155e0d7427884c50b221f242898b3d085e0c245a245f189e2208c8b18b4508620c2459e445188a20d740d18941090e13c410185918f4a1e9c7bc90e123960a9459244518346294c7c987a70a964c0c5a8858d16b90c0604f84b113960c04599431589922502180c301053a2abc1ae8489167a0a7c8d98a4a86030ccc1a384f102d6131434b85110be21e9c3ad8f931efa41ec33f8645060225042288b21155d0c0608d90f322220a8459283150602096c52592ff155d114627884c500ba14420e7c05b11e205ea04fc4b1013e272c5ad81cf0e7a2d2c243848b16a20ebc59e41cf83461cf452f86df09e214443d287a71ef23e4c529902906ba472c592409f8962027c4e58b5b14ce2d442438b4b0ece073c5ae92bd1649027e2588a6713962d6c5998b51013e130c2608b450ede2d2a04fc875068e13c40b5851122b645643d3805b026604e43bd8707164a16440e78b5d16961a647fc8999086e19c43379023011616ec2fd87cf0e8a1ba43bc859b08a210bc04f85550805299e599801f2809297e26384c1127929760a886890b2e0bda376c1390ab112c625886ed033e2cca529c94122d22aba320c53f26bd12c60cf84b10dda2dca158c6410561293e05180a1157521ee11c887b27a91fc63d3854a896312c43f847678da61d9a520c1cd286927fe5f1848917891fc6376819f17de27fc1a98a41003e0d743f884c71ff23ccc9038489085e18f45e28bd106122fb2520c35313fe))) (q (q (ReplayFast.packedGroup 6 0x8c26284c1056e0fac610402380c20a7404b80870346008c42384f1240e14443d28f790f0e472c295920702a61d240ca8bde8047018414e8061010e008c29580970162068c06680970346142c371885b2821033628586e309e209d428887a50f4e3df430784ff267e2fbc5f6849711a213c416e88990a49008e04b8087034603340dc81a31736068c25b811b004650441b285b10102055c1f14023869a046c8ac8d33025e030c30482510c1e22140118373051e2932030c061010e071c295828d09e20c6c58885110e922c3c19985b915a1018604b808700c2211c068812b030e130426183eb15e1061e1a3915b22b2030c097813926f62b42030c1870982130c0308af0830f162c0c3425189ce45342ea859c830f025c08d831b038e0d1c8ac812f09e214443d2808702ce2c444018f7904a21ce418b822f04661e22058c1a3289d02ae25b811b24ae13940c380ab016221641904365803a1004058832180ee059a18dc097023603444d384b7010e02040d1816715c204bc0a78f6d1ef21e945888ba115ee13940588186851b13142608afe838f025c095c1a315c1033634d812b22221954152932f203244841af8151038e033204bc365012d09464018f7910321ce4127825103de07b4462810f108109f61af837683f316e49b78ad2828f285c4c64097812e07e2069c0c70015025e13e828d028e269c0698096828f0a342858147115e14ac18d86e310b50c6e45780d38102034a0a3c52b04fa0a34029831b147607649be8146863709f44c491571f2616341d7831a84fb014c0fc941b141a122c41741f99312021c190835904fa13c428887a50f4e3e4c0fc9167072226444998749067a090c4ae437783d644aa0fcc92f131209f427885110f4e3df47c987a51ef20c841ac808706ee076425b8b0f067e438469692e30b461aac18f82a90136040432285c925220b4c30a81f9039a15221c8c6db26ad0dde043935723961b6c588874915a10c8613e84f1012e0a742a0427d80a65084277832104fa14ac484427d8a5609f2190c52b138906561528195080e4652068c4eb1609025e57084c9125d021e04380970d360c841bb811b003a428418b831f25560a3c0684377812e0d9602992f720250c8e14d88f286430a942e142c786ee0ebc27f8715105a21e204bc087051a048c1b280968523068c4ff8c4117da208c5e84097851a048c043850b012e0a442788391247e4cc43228323058e07641908377075e264c3ce916286431314411867b249e1ffc3ad851308620ddc1d78972858f448c163893327ba2eea163c67b249e1fd43fe895c8523025c146812300a648fc3228a1f249e241204bc28d0246021c2d282c706b20e4491f93310c8a0c7c19083790ede105c0ec836f075e0a4406185950862025c568459586f22b9c57689271592228c1a69278882f24bc5878ad112b6168a1bcc4c5098e24c2179c6f911450a36146924105e6068c185d41f240d0bce14682f31842121c24581d9075e3002179c087051a0de416383910b2a0d6427880531046177425b83af190a22bc185924f19ea45a432285c91f26163420b82f306360114919861d0e120a422eec1d92606051a2cac4eb03b214be1d789a689d7121c57e43918722021a146c0870b2a048c1b285952482021c029852f09d613c41468b0f07cf459c4c942bd86ee0762146c4f10246131428887a71efa0af4146867a857b13c426285110f4e048c99882a5063e0d6415e834d1a66030c95542bd9efa3e4c4918d2d0b460af41f344eb80a613ac4d6829b138513ae02985950246490429785a50bba13ac277923f0c8a493c41689088bbb459c48245a580a62702297c89d1ce213c42d2852f09e214443d38f7d1f26249445185a315b20af632282bc8b2b49042ca81a317da0de427884c50a221e9c7be87a51ef2021c2ca85dd248214ac570867b0c8a17c425b85dd02364cc48a58841062e010c38492aa8be3211c8e581528bbb046c15293308b2b0de427889890a221e9c7c985951265170e09593308b4b25bc8b38ae28b2b0de42789241010e15042ca92f513120d3469980c305aa0d6418f92aa8b2b0d6427889890a221e9c7be87a50b2a459c33d864512ba0a9488882cd000a04aa2cacad1054a42dc9988b110d3a04aa2a0cae10a5f459c4b6452180a6143e0d189f087230a9497a4379810e014c738835902ca4cc418f82a525561e3c6894365a47e197c8f49345007e2ae2163c05320250a36322923e842b209c76289ba840310bc20241c18a5645520dcc06124a5054e5cb8b9f0982230c10041418272185a043c1410a16014c043811b25ee06a2043c1410a16014c043802326ae06a400e91a1268a196c32a8317063e271c3c78288810f1a6c152912101ba021c850852f0351051e51d941b090e4af45d7414181a614ac029850b03521b8c3078141063e1a9418b8fe682834d146cf412b854a448406e810e823f515c2d940dd82e6235a069c02326ad03363c28fbe814f34cc8ad834d0b29014e0cd8053014e067c28580d91fbd029e02980a701ba047c06687f90282051c0af80d3025647ac30c8613118a1aec16982a90c0504ae3fc815f23f614f409581532522143c4624153828e05041b2816f0212150412781c0825714241b292d103721aea069c7f906ca0a3432d865514e617c2053c053014e) (ReplayFast.packedGroup 6 0x2482046c08d019603740cf817502a613bc0b48adb22c610c41d78bc282a7054c5ef4175a44a0376065808d01ba05d40cf84b1066e131c5ef8b2d15b645bc34c8353048a45a4390871905420a8c4018b970d8205241b090b482eb0374065808d033e008c5ef8b6d18b642c45e540dd811a0db40ef80dd02d30a7414c8aa882a72c041498b4e81bb023401180dd053a2af404b92451599037614e8b0081970234065819f12cd032e4e7808d8196023406e84ef02a64d8c7c987a70a96080c09e83af033e50420a9c0dd02a64894258415389de04ae0cf802303be28cc55b40dd81ba067c2c240dda44a008c0958f930f4e152c09e408d819605a4260836d066203742589363020e1c6438e8f9310061d1c3af87a71176152c0ef814b24461a64277834924fe1c34336857f212610d43ba85bb02a60d8417a82a10e26023413b85fb0f9e1f4c123879504b219e431a82c282a70a7414c8aa081bb032c922836d01ba008c2a587a50f4e200c7c993630256431414e8ab482574d8c8c88ac48197032c0cf89368197067c06580dda44a077a065c19f0a961e94401924512220a7404fc971218a255204bd0c51ee622ea043c2fd12b900be243802e80c3012c7e9405b8ce62572029c171087a0eca011c2b3004612c402d8087012e016c02982b30046032c2588061120a287c8858a0509da04aa043c1a30f31018615980dd00b7018415980230196021c02d809700a613b4236809f01620a6414840618566008c065808700b6025c04f805308da054c0ba829312da27fc885806082eb0a4c5f641538566008c02d8152810f016c04b82b30046027c0c384c5052a0a64571405b812e014c15981a30046032c0ba9123013e0d44091844709da06346ed864500b6021c4c9867b0e4a495202dcb0f125e0cfc02d85a2831b068c0c6808712ba4af4419418da246122420b8aeb0c8a0b8c8df8af682eb0acc0d180970046027c0c3829506f1025e1598023013e0a5404b82b30046054e04f80b185322b8204bc73d00a70acc01184b101621e6415980230962014c04b80b1816205d41598023019611b404f8153032a061a0a9c299289d02c6159817506da054c058898882eb06340ba82b3004612c43cc418d8566008c258817500a6025a0bac1750566008c065846d013e06340cac299240d06361598023013e0a540c384c102ea0acc011809f05322b6a0c3c2b300460d6c04f4175834605d42ed944482eb0acc0a9c023013e032c02981a308da051c1ad40dd804612c44e04087902a4952029c2b30046032c276846d0962014ca0d842480a70acc011809f0196131c14a846d01a20d6a011c087053a008a018c0f50f4d008e0188053004627c40188053012f068c4824023812e00c4011805301ba0764276808713be2814095d1670157122450f830913f5025e01180ab0652014c0118031025607440a981a313e6070404b4153920e23f410a8200825723d40d189b68157008c194852b010e05d401181d10062014c05584ef065e2822055c9df1409021e01885a480b71fd43ff8f790df2016a030c30917a1016e0c78f790d2e05ac0c881af039d00c606e80230062016c42380ab00c2021c262829d161d021e27885130a22122414e8aeb085e310457b406181560d1c018805b108e008c091808700c2037427887a50f4e3de47be91cb0322030c304812b222e1a3c3b58287062e43cc322907b053a2b4a055c03100b6008c0d180dd09e202ac0a984c517d9054e0d1851105222b82055c03100b6211c0118123010e01840d187a51ef2472c5cd405b804600c48f48123010e138421c80ab0e1d00c6029850b0f6a014c28581a901ba061c0ec8087072200c426284c7132e1d2495e895e80630e441ac80dd030e0764018808709e2008c091805b0e321fd4499867b067a19143559177059e21042e481cd0552271c31582310511016e0918f7900b6054c8e58bbc830f014c28581a901ba448c0118439030e00c404384f10246144c0ca833d031a1fd433d86ab0c8a17248bb82cf08ce065c0e682a91fde271c8ed419581ba063438c8932831b008c11582c6830f00c404380dd09e21e943d38f791f263df40c381d92396054c5cd808701ba008c091839100b6063404380dd0046048c1c8805b116219ec3228ddb22d225820c3c7a71f261e94018808701ba008c09180530a1606a41c8805b030e063626288b0830f008c21c87a71efa3e4c3d2808701ba048c1c8805b1162125c33d8645032e45a44c2405b86b2200c7bc88190e7207bc095403181ba13c401183790062144c288805b03b21224587892f15d610bc1848af680b703741bc84f10062144c011805b0a5624bc588883f06522bda02dc42f06522be2018c08701ba13c43d28f790062076402d8153854a0d7c0f5937922420bc49e68025025e093c8a4818c80b7472c56840318f4e3e4c06e80870566008c091827d161e00c41ce839102a500c63d38f930f4a3de4278844700b60d340c78191125e2194018405b8e2a2b52018c05b026200c2030c061000a40620a9cae3124a228c56c412b8f22195c42040dd804619740918087212a465c8bb8841062e0aa415381cd01b90496244897481bb271c42140cd93ca288c8628a14812f208c4f44061854a4de406e9121024a0092011c0610046014ca0940618046148404b4023810e)) (q (ReplayFast.packedGroup 6 0xa645a2418385fe1b4c8d0916d115a1d42068c4871811002e06881d309ca05b400681ef03a6060c0058230830703440e984e502da00340c181ef8766182c946843f249614c20c1c7a50f0e3de4068800b03a613940b681df09da08541d98891086a030c035819106820304336918708ea310490340d180162b840e9816d03060dbc0c18023001a074c005915503f20344a2787448307008c00681d3001607e411880d1a2aa0fd43d287a71ef2200c0f7869913e205ac0c18c792686466489780c3018a17dc2bf821f01a231045e288a717da10c429240d1a89e1d5c23980d0843f16ec2fd87430fad07be3d38f7d0f4a3de48aa84e513ea2ddc5f88183098a434c33d8b3717be191408e81ee83f3008c0e9800b02da087c118836f03f108c60ef854b17b631045e289ff0b01087e10a81d3001a002c8aa87a51ef2200c0c1821f18f244bc06185f720c2200c89785f723323de463c80c30bce230c59983e922a619ac429421f80162fba0fcd3230bce13940b683e903f228ac1ca8852842b003400589f081a341840ef400b83a60a7400580d1045613c410a8c410972087a10ac34709e20852115c29d001a270210ac2df0f4903460e9800b053a003406889c109e20854620821f95d610c428984c5161d085600681d3053a002c06889c1068e13c42f68c412646194c14c82150eba3de40c880c3155e2bac25d84311b8e077a10ac299053e03c445d8b11155e2b4451b89c717ed0346005829d03a605b400687a51ef22704247836f0455002e14e81d3001a002c06889c109e20d1c187821481a313943d28f7901a213c41a3821e81a31ebc37d87a71efa008c4d989bd1176434c14c89b513861b2c4d8400b853a003400589c109e208c414685110a5e0342118c29d001600344e0834709e2074c0b682150eba3de40c880c30fe613fc0ef854b15f9085627880f1053222ec14f8afd155e28dc56884c10602478c57541f987d2118a005c29d001a008c3d287a71ef2200c7be89c109e20d1c7b6848f0322031c118908d051a07e4354867f0aaa2c4410a85b924fe002c38642319ef213c41a381910186123c14e81d302da1fcc27f822b83be08567bc91cb15a22c449b78aae83f31e94011908d162607e4558400b8c6a002a101c08105890806382854a83df2044232860f0b9905861a4816083c3181c2e68ce283ab0d541a88b3683a7003480941d19e863c741ff8e2a8287050c30241cf92be434c4ac41cd89e20636217818c838f201c39387a7027a14420e0cc1926de2ea20ccc9b313aa442c4ec414b82e6052a0c3c00d13e105067bc8803027b13f49a140f180462b0206ec2fd02810366011894e81ab041c5b5408d801a241203ec12d02e21b42006c19f033603740cc808d00460034078831106d203040c980d5019e23a406c807d1472319430282af07621a4206cc3690182036406a80cf11d24e0434e816f0c6e47ec0c39085002a4f62078c023011a0374006836901824e0406c80d5019e23a40cc860b24ce070409e83af0cfa071c0e680f126b218aa0e6c4670faa422c31541c78046023406e800d06d203049c080d9033212c40e0813d075e15e406a80cf11d202f434e816f002a133419591ed0a6e42141d18001200e381c15f8e2e838350cc2768513126e1e9c8038f93072d0036305836901824e042848ec7001a1fe48fd815f210a3e3c2144199811a05bc1b7808d09ba03741b4850902de008c975831d07661fb421e80c10d3a22440c38ec10d0a232a0cad18d1f9d061e29e84cd261905d626e846508ce10f41cf81988297137425e83ed0b3d03760cf8175032a0374046816f03be140c0a5819b0fba164c1dd83af030e0704218842f05ba0a7457341c1a86619b427785131eea50f43d34195833e03740ef9225032a2b9414c8ab2832b05d40b7808d01ba077c281814b0fba164c1dd8187244a066c0ca91690e4620040e081d3053207520e0c29d17a9065614a8944830f10e446381e082eb0374046816f06de04f206ec19b01b905a604b8ba881bb0234011817502d2061c0ca842f086224a455d8ae70382067c06e41c1812e01e45654195885e2bea0c3c16902ea061c8b4842f053a1c640cf880311ba491414a8b2a830f067c0ba8169030e0234011842f28ca252c4b2809712ae01e60a48ec70c0a033c06a88e900f1061e217898482d3061c0b4817509da008c0ca8ac118b62bda0cac4c700462bec562818d98b2144a0c3c92f02d313b48b1819f02d105d60468175031a0654218819f0382061c2f386b115d507061848ad721620a64552418782de061c57641b996260c245774195833e063426384ed0a261e944018175162243145708ad11eea0a640a4866d053e2abc8a38a36831b24bc0bac19f011a05d4218818d053a2f1435883090bce2fb20c6c431011a0a740b78963030f141c3f68c3f0d6105d6276916302d30a744b6415392da04ae04b895c81bb008c56c8c5b156d02360cd808d01ba067c5ed40dd811a1dfa065d245175d0236065819f011a48949f0408d8256023406e84b1272e0a649c08b5a8257067c49b80dda44a032e06580dd027a13b42a587a71f264d8c09540dd8196067c4b640cb80460db40ef84ed090e152c3d38f9301964d8c8b38ac081970db449b836d03be152c3d38f7d011a032c869829d0d4e24c2065c023053a) (q (ReplayFast.packedGroup 6 0x167a0e0c4870e7d04d61af813483770c7c49641b986da25a20ccc46d118505ee911858480e707d4039401d9996007200bc507002d014e26e8052827b0d1c0ea40fd82e22282017c257005d03c607e82b0809b02b41254031808a0f747c2845700ca23bc2b785290751007618f82e8802f05bc3794009805e002400681a30062013400b801d027a03c4278817b032310bc8b088a281e34c0c078413d804624c44e181cd15850076017803115ed005e0178009003a00c400b86df0b5210bc2188ae6802f00bc004801d09be005c01881a3001a03c402684f10a261e9c7c9802315ee24bc3f38ac081e3008c4d988f51376316c4e2404d898e130c4944031803a0134078800926060664278804d032205ec263801d005e008c01885ff01360c240dc8ac3107a1c647c98141208900c627884c715de2bb4018851101ea201c393813c832b0e4c6c6883d0202026c0dd91bf0ad206520ccc04d032205ec00e800d005e270c18489b8832300741e080270322013415e419182f6002400e802f0f921e9c2ed80f5161d05ee0178009034624ba026c5db001100be004804d09e2064419d802f22d2458c21787191ef2123c5a2930306b2306412181c0805f01340c8833b098e00740cc80090346008c2ed86b10bc60c240dd8101005e05ec38c9303065207640a08c32837746fc8b5843b0cc506460268009032206ec0d184f1104626020ddc009034606ec35f8832837700740cc8191067a131429687f510063de400481a30d621724351804d132a00ec09e80f083330134278801d001206640dd916922c6459c38c842f03a62fd49818c03028203c20e9c1bb03320134278800922c610bc2ed8bf4837701342788817033300240d18975032213140268009034610c440d82151065064600481a30322264c004801d00461b7c2ed84df0d723f0c32988d50b560d3c110862e832300240d181910012068c0118199053624320ccc0090dbe068c2ed802303ae02f448c9007127d064614d891a811b51bc000404d80124c0c0268023011a16c4101408d803a013404681990012068c00681910646288462d830914090666004801d0346003401188f713b20c240cc408d803a013400486df09be1ae47e1865311aa02342cb9320811b002400e81a3001a176c76280bd0dbe023426f8023225238440dd88f3135e316c4d1404d8012068c006804d26060022026c90513f601345104191853626b2078c32903b1013621884ef22c50076004801d009a4c0c58080f1009a00740c8800d137a218457f4191803a003402689bd09e2008c55e80090bb62bc4261842f0a261e9c7c981a30fce24aa078c1a31255013600e8009009a068c0c8404d8012068c00e804d0012176c27884c101e2401c57b892f02fe06c621791608323008c5608b0f272e24ba06cc3370321013600689c1003b00240d1801d00120034506804d260613c44c3916922ce1c647c98c23028216340ec404d8bb613c44c3916322ce4f9c21780d1075e301a00ec01d075e00240d1804d03b206c410084ed090e459c06c41b183b213b424383e6809b00240d180090bb6007426081d309e2013424381b122c610bc1d78c0e8363176c36f898105c64d5c4a0404d83620cd400485db017a1b7c260819106b64bdc49d88210099074e00680090bb63b1405e86df009a28120d8c0090bb61b7c006808d09e200242ed802316fe277c4a7408d817a008c76289d5009b10bc719401d8012068c004800d0046007424588af13f6013427891630bb64f9a00ec023036201340d884c10862225c04684f101b2223400e41b18982002400681b10bb602f40e99167112e13c446641d38bb61b7c4b980a51c7906c600484c10dbe176c0d88431112e02f4803894d130106c62ed86df10ce0e920c8c4c1020e00ba0c3c24518ad060e7d78449120d055e7d7889b1201029e05382610e99029e2ad8eca809b2dec2bb8974805f13c4467851080572064815401d89e226244c988311841002e4eb8a0d1426241450f8107005d00260c88ae1009a13c412c84c3085e144c3d2882303a6002c0c88009023a00345f6801d0056077c820804b116901360c8818680573de44f884f110462fb426182e31666472c5cd81b105362fbc17d8a6a8013064418581910016494c006802304b2002433285d9014a10bc202851513e62f743d382e31efa4ca459a829b06fe29b45e3808123c637bc07180a680130964011800d03a606440059253009a08c428887a90ee61e9c3bd87a51ef227c44538bdb014a10bc0c18bef06aa26649a18c79018a0ebc5e2827704a20a6c92f83d707b200ac00487b905dd013612c81910016494c006822b0a221e9c7be849717da06440059253001a08ac28887a51ef2077c12c81d3004601340fc81568307139c0c141f993e22dcc8e5842f05c62e6c59991e314d606ec000415782ae077c5b98bdb178a09dc05281f90e7e0afc75b427797b60dfc5e242598322002c5e8425197b607e45e242318cea4552115c4ed09e227b210ac4f10dfa14920c8c00b053a2bdc11584f1053a130c11882150daa0cb4261834709e21e943d78f790df63db40c89193025e030c568830305c628dc9bd8aae84630a740784215898613c445d87630eb61b520b0c4ef02c107e6261842b06fe122c0fc87a70a1a126c24c845283f31dec383849c83df) (ReplayFast.packedGroup 6 0x14c4b88bdf2892041c243817880bb066c005c09d139604f404e800906ba05fc005805d120a131435184ed0156036202ec00905460d72005c00906ba007c3518009141a002c482805d0a950a8e276821e85430a3c47d847913b9087e2628a05032224120bfc09d02fe287c2ed829913e105fe04e800902fe0d740298a05143e164414c87a513e2200c36f9029117d05fe1ae813d013a014c4848a2302fe28242ed821e82ff17a426384ed00a610bc14c80a30a2627d43d3879b0dbe1adc7c98a110c8a05fc243932913b60dfc18989fc851f274c10089ea827b027414c850e82070a644f940d981ea411204ec103027a0364004835d013a11440f8835516b6131419c81c7035e3df45d08587168a14b407a8938813b00241ae8103027a0364278816b06a2123c41d80c90e4e3de439487a51016161c147869919de1b0c338866f0bf20a84262835b08de1d5c1f2809d054617ac8f78124813b3df47c9833f1a5a168c638841d01390a8e41d886113010a860048c170bd6157c600428f891e3de43d285870e4e20ec0048053051e0a842f580f503f10a8641d829180a63062147c05318363014146c5eb0abd071e27881c6835f0ce434c84f102d61e943d38803028206bc7be86c30d8200ec35486710cde16dc3268754829b0a645e8413d81b2040c09e814d04a31e6c004414d92821324599413d801203641ae85e90f36123c7bc87a50b0e0a64128855f1789040e06c810300a6002412c81a3042a0d7409e81f1257a2ccc5a28b25098610bc0a18f33053e2154336814d017d07c60298b5c8207036412c81a30532094206cc1f10206002406c835c8207040c0f8898906b60a3441d898906b6123c3938f93051e1ca440584f106a21b0c2fc80c919de15fc34c8f7d02d600241ae866f08de1d5c6108a1711a634b42d18c71013b02742aa8828851f014c4c591691602007c51d428d890e08aa0f8c103051a03040ec81f1051e00bc0d1845127fa07c41aa8291168221c45968b4d085e0dc433f907b05ae3ccc2e785cb0c9215fc3aa429188a20d5434c84f102d606f421b84870402408c69991591ff2266459a85bb026619c4337803c851f03040ec8355052107c69fe805303e211445af8201169d07c6029883b0fde0d6a081c50b0206176c0f881a8848f014c26384c1131507c60f88103820600241ae824701b311444a080d91695091e004835d288a20ec068835a8207030442384e709e205ac029800908ee18b409e8645048e1a64148845121222d2c5a288751666121c21b81c1051e10bc8ad8f751332408c1c18385020619c433785bb082a14ca148c83b0192034415b8d32848f0304029887d14760d6c5ae421f853227d20dec3550d3213c40b584c1090e10dc7fc8d331332408c33880c5043d01ce2288943040224f201ec0c5018e2e843d384c306aa1a640b5832d02c2107406f80e31f0e1f3c3748779048e0e1c0de86f5056a00f2029c05300e6008c00f82910aa212c2148c0730a56014c228829900e6008c981850b25aa014c228930304a101ce0298073052212c2039c053054201cc4eb84c9129d01ce1518009003e01ca151c05308a20a64150c05326062dca084c61d06ce4a52026ca31009a0422149c4c912a10a4660a800881b3121c06c428f8a9610dc24383f8851b4b5c004418d8182077c27689c912da06345e8428792da2f6c004936306ba09f67c987f0829325543f38b9480a705249c0805284ef19143c58402829300240298c53029100762a7861d003a0a22130c21910aa05360a6915084b31f6c00441f188d200220a4d3032025030600f800880a7002400f80c100a601ce165816d06ce0962029c0c100e64c0c004801f03be13b4262814900a607c44c0842f0a261ebc37d88bb12ba4ee4122c29f123107c62628191099230545024053818201cc9818009003e077c10081f100a6261a0f8c149018201cc9818009003e077c10084c903e2305450641f18012014c0604149818201cc9818009003e077c10084ed098a2f6c4b6819117a2014e12480530bd6445c41c8708818307c40cd824500e64c0c004801f03be13b426280c1053225040c88b44818307c41b4824500e64c0c004801f03be080414c8941169609341a18b2502920302126c2011696074c2c385eb0abe2cf20f8c24500e64c0c004801f03be08042768339098a098445c82150532272c1b880dd0d562c9414f85c90a0a182c1b18143017e09348018855145a07c40ac4261848a0a6418a89ca848b01cc9818009003e077c1008bdb166609144b687db033609465e8883b13e1091698180730012007c0ef820117b613b4262819117a2137412889f10bd609120a4c50902de1fb41f4831d06d213740a48143147a02cc20d8685144d0946262835b061227fa039c00904a201cc14c8c1516b501ce128832d2606007c0ef84ed143e03745dd836305322d6c2648993059618741e680731f5109662a7861d003a3ea2128d30317d9092e5e9944f0fb62272122c55f0f95090e50f8fa3120908c61248f9b1512177a115c35d001108862718507263e1af202dc05b1319085627093da8407216489c8024833306645f7405b80b626520fcc55f12f1075e27884c7093e144a0eac7a70f5e074c7c986fb26c622ec5d841d3866e1e9c8ee87ae839b0bf4530402b89de131c015414b8296))))) (q (q (q (ReplayFast.packedGroup 6 0x23fa060c02f0016014c224896f26de067c0c1409d807a00bc029809d04563dec3d38f930741027601780531316265c100822a807b01b4060809d045600bc005803d023a131c08c84ae823b025c017800b12b213042a581198f4e3e4c08c403d801604742638f7b0f4e3e4c41e809b007a002208ec133023a1e92099c02f0a96176c4b3411d80160024124846d005e014c401809f06b220640cf8156813b08ac005806d08da027207ec02f20250306115802f048e13b428887a71f26014c1d0409d80a6002412481e90be645b49aa888905da207c333406d805e002c060944500da076427685110f4a1e9c4018f931efa0274862800901fa0cb41a4816113320c0c2fb811d274607540e7411d823605fc0e98a8c823700bc48a8201123503f6005806d005e511406081d909da14443d38f93013a002412487a5100643147be805302360d6407e81cf10323e8c066c19f0199046e06081d9013a00bc153817f040225ba07ec0c103b23e4c04e8f7d005e002c004936f033e0ef47d18c5b02fe302a04ec02f00a614ec10081b080db00bca22800b013a13bc28887a71f2608ac07e83490e3e266433685f700da046600488ab013620f4095406d801604d40fb835f00120864124806d0fd6116c13788db04d903f6005802f25ee0632062c02f0016142c907409d805e51140058009045613b428887af0df601e404e88bb01fa22ac97e8049053e41ac39580c481fb00bc029896102fe2eca062c02f00a624740bf8a8e80f34bdc005407387d217f202ec5b70ea900f62f98f9a805f002c004802f007a06dc02e8009033608ac039834b018a01e407e842f086227544fb91b3053e502207ec34909da002c1248f330a2619cc3d389d113ca3df433f829f0b9235544cf4079818a01741a4800b0012066c039834b049201e44ea842f053e0b5c9e0899c80f305b403c40c580ba08ac004819b012e04644f140738012066c03980c50986220431e89d4818b031402e8349033623040cd822b1e6619cc4f140c580e6139c34d805d0692002c004819b02da38344ea84c3085e0b5c054c5f7001901ce02e822b0336025c4f182b309ce002400f800b06be436c97e862d115600340248efb05c2098202ec009033608ac02e807303460964939828f13e501e608d9019000a2142039c19b045605e40d1805313d217048108ba080bb00240058455001600240cd807909ce05b497b92fd0c5a22ac4f48571015210bc039805c80f3130c0d189e880bb08ac276819b00a6144c3d288030346170201ec02f001600240cd822b00a600f4504825924e6115450889db0402288a01ec02f045613b400580090336092402984c3085e144c3d387af1efa1bec0d189f5007a288c33f91bb0b9219147cd80a904da01744ed8d550fd101760058009033608ac0b68053117608044f38a1100e604742b98466807b014c017800b0012066c11584c309da10bc28981a313ea1ebc37d816d09ce4bf431688ab0ae202a414f8073135e279c44988bb13b500be0058009036e08ac004802f09861304262803d257a01745d28bab03462e5431e816916c1017602e802f007a002400593a5053e125202ec00b0012068c017824b24a617bc02e403d805e130c148402f805e06440bc822b00f2071c7be8355257a0024005827517522eec5d091bb035e191414f8b6525fe2982017c19102f208ac03c81c70e0e1dec95e869902d613b4017800b04ea2ea42178ba102263dd4a0a87a50afe19bc06380c51ef205049a1813308e61dd42dd803d01f906460bc800b045601e495e819104560d5495e8009001609d45d48bbb17362e8403f81af16c9064697b8b9a82f3002408cc0d7001503f6115800911162ea44478b650cba2ebc2cd83f704ee070203cc00b00120924115805300f2046406b80fd02f204e42ac842f10f20a7c5c091b3150d05e60298bbf16ce0ccc1b886ab0b920a7c6aa8a6281fb002c004807901ae03f411540d782da035a08cc079001208ac0b6800b00a6139c45592fd0c5a02a42b8807301fa046409c886b0ab10466005816d001222ac05492fd09ce18b42b8807300a62d9c449829f14c503f62768053065a03745de407384920d7c3f589c700e501e6004816d001601e406bc3cd0c1e01ca03cc22b0346014c5ea8b9f085e1bb2039c24906be1fac7d481f704d2289c136405d879a139c124816d06be03f43f581b50232271c0fa80d716f1005e0fa8f76801b17a4316824927464d52005c22b02f213b4039800b0a0e05bc0f8805d001a005c151800b09620abc62d8b2b168e0d2404b81d31646161c03c8b3880bb01cc02e800b0a0e0a8c0b7805316be251400484c50322005c5a441f180160a8c258800906f607c41578c5b168907c615181f080e708ac005819f00ba0aa4004800b054612c4158807318b605fc5968b4d16820d2412642b180ba0aa4151800b09620dec1578c5b02fe2d02157c05d05462502154c2a3001612c40298b4f02fe2512151c17905320174004800b0a0e05bc151801700ba002c14384b0854f2f2c62d89668547002c0c684b0802f17ac303855f10724c4c013801684fb014c35180c103b213b42628c19032226520d8c0530d4603040ec84ed098a30340c8898a82ff09f49b14179833e002a09ec053098e130c4c240d980a625c4a248bd5098e06c441e409d89da) (ReplayFast.packedGroup 6 0x2864617801710a90136005804d00db0a74029c00916110136004801f06be002c006833902da09240cd801d0fd6287402681b91f12133c608404da74607ac0ac89c6807718341b381eb18864f8c1448685049e049c193400d833600ec01e8009001a4924005400d801213cc35f846d001a4e24011804d065a28747c0404d80122e6417289ee807b0024616400d82da007c1af82490fd6139c0da888b0bd24bf400681bb0392271a01dc009007600f486f8bea807b00246169287003d00ee0048c2f003b007c1658367049211b40b6801c805f0024044402b80122e22011c0092565007e0d2800916aa0a640d181a500172f9c004c00b0012008c94f80090046002c03f80fc801300ac017800b001208ac276803d00764bdc00f819f009a03049b689a50156087a026c02b1719007e01d800b00124bdc01e802b00a62e4400f80c0807700f40058009009a00ec036929f067e131c11584ed001200ac00580790692132414f899d0116201c4058f930eb621740be408ba18a1c349e089d080f320fc11580090056002c13a89d303ae06f42188b6d06122da2036c83f0056002c5b584c9253e275201dc009005600bc005803b16ea0a4c94f89d88077002c004802f0a161f14026802b00763e4c3d38ba116fd00ee01e802b0075013601e800b001200ac0298b7709924a7c4ed403d805e00ac4a7403b96fe21cc5b9402b807a00ec015802f0016002411584892246013400f806d00f2022c9b68fa3100e4314184802713f62e8c2f58118811730040ca87190282067c50f407980160024026801f045613b4017807926da067c10f407998b6305a036c02b0456121c004800b007630849b6819f1419007e11584890012007c029806d14750136017822b0012007c0058053028e04944c98995009a313c1468980809b1e943d38141033e090a01ec04d007a00ec28580530dc600ac00580090456122403c8761045600bc005818d012e316c2648ba9248a281203cc05300db300c6198309005e014c13e8c32809b00ac04e8053005e002c1158125132a04ac8f18244807b00ac01e800b00a60024115801f090e481c51d84c9012e032c506403d805e285c115403b80f200f401d804d001208ac04b802f001604ac62d84c9175218e44f1404d805e002c28580090f8a063201ec02b0456002401e803b0016013403684df0c5a1b140068659138d01b62438c5b0992034431c8a0c809b0024017800b050e027c0c6403d84560024015803b005e002c4b68a1709be027c4e48981085e02a4089403b80da00ec01e806d001600240298a21177a2fbc1a182fd0c2218e460c403d807a002c0299245144100f6036803b80a613245f7402b807600f4015800b00a60024115801f0492022c7bd87a510060314026835901822064066404d8456022c7bd87a51006031486284c70f4e3e4c6c681011efa0024017800b0a1603647c585a306fa19142338149073e06a40cb84ab087a013206cc22b01163dec3d28803018a43145dd40c5811608ac7bd87a510063de4004801f00a603140608bbf23960332062c08b098e08ac7bd87a71f26363408087af0df63df419b84ed001200bc005850b018a168c3228c9101b2065c40884ab087a06a4026c04d02e90366017805301b222ec5d640c580a62fc445d8bbe811708ac276800b0012092401780c502360d6404584c50a221e944018819218a067c47c408b8012002c1ac822b033e022a08dc0c5045613b4017811b098a14443d28803218a257208dc96f012e257a062c22b09da00bc0298961132e131428887a50f5e3de437d91cb11763eba060c00b06ba127c7bd402b818a002c1af803d007600241158249033e030426383371ef61e9c7c98fa3107a026c544856d09d204740158c5b140e046c118411d80163e6c01780530bd621fa060c00b0012067c11584ed06be00bc036808b098a14443d2936f1209022e0058249005e241c40c87a51742161c4c1828d12ed01b60178053132900f601d8251007a022c005800904560304263806c818308ac0178152813f137c060408b8116027a08dc1f70969027e004803b0f36002401d84df0016027c060c1e90bda194c4e3800c813f002401e803b09be02741a4802f001627240548998813b00bc4b6403d807a022e0058009098e08ac036cf7b0f4e3e4c41e809b115500f601d802f00a608ac03687a50f5e00f47bc88030df6258445d91cb013e067c484406d845613b4004802f00a614442c3813d0be607e201ec03d001200bc0058053053e247448193a30d8a271a01ec009005e014c3cd8970807700bc0058053007a2624036809d09de14443d287a710063e4c0458337045620f49b1809b0a0200247d0803a811700bc01e8989013a13bc28887a71efa1e94401806d039e4314115406d805e00f44c4809d09de14443d38f9301824d8c19b800b0012022c036834902c226640e983030bee4e8c546408b80160024124802f131213bc28887a706be00ac7d1819f141d01b6017803d1312027427785110f4e3e4c060822b26c60cdc7be869900160b5403683f517ba00ec2d185550116491415040c1813a00f4060411982de0d7c1248f9b065602cc05682ab1462086c01240c1805e2624005800904560304196834902c2266418185f72746046a060c02f131213bc28887a5001603044b3936f033e)) (q (ReplayFast.packedGroup 6 0x3d2c42b40d3875219441d340ab841a06fc13187310f8e20aa04ecebb042e42aa026c4dd01ae152446590150a2d00f60d1804d013a067c055803c815f0924084404d809a1b6c066803d0492068c0cf835701963ddc0fb80af076e13a412a40af83ee09241ab8b59046202b4134403d807a0a5c036403d833e02740578129005e05240d18127009a04f407a827527961c9c36f803d01a503d60a4814706b209249b68819026a1c649d587e7024902be07a80af00d903d60d180c5021a03340cf802f009a032c9e587270dbe3df401e815701ea06e42d1403d9f264d8c01e80f502e9043606680af009a068c0cf802f0dbe034e065806d27961c9c7c980c501a6055c3f3819681a7228c0ca40af849202bc78b937903d608a438440af8346067c055c0cb001203349b680c4813b1b6c026c097033e40a4981804d0012033406593cb10260dd4393819518e6347a026c02f009a031204bd35700d901a69b18fa50e69017636e857a801b02ac02e81b90bb2003432780af13260a7c54e88e526c63e4c3af8719065a1edc61984f705f64eb45dd400d984200340348834801b30840dc8097013a308c006898703420e2403f409d83721dc404bc097013a4c0c2ec409d9812025c0dc87b7169600344c388730e323de492a87bb00fd025e6048c2309e6308402e80ab001a17644c38349012e203414e82990c221b0c5d78afd16960c0c2fb93a3042901a60dc8069037202ac05789871842027460487710712308a04ec0ab0bb20d1c23680af130e0174610864d0c9206e405188a30e323de4401829f042a0274611886f09ee31e49a18cff0276034c361409d8db23f343148b4b052a2bf202ec0ab00ba06e404e819d129d017603f805d015e253a055c1a7037102760dc805d00d3068403f405d8bb22e345c1864b0c8e132c199888303720a7414c8ac1163201a43db8b65171e212c2cc886f225e31c42bf805c80d317645c681b9034201fc3e887b7171e4e9414f820280b314e42d9402382a21a0415687dd0219002601e8009005e016401186df1eb64ea2011c03d0012008c0178059009a17a40db81af11564bf4124809b0cd24e6c024935520d61d9c3168341097e002c2a1829f024d0166029829b005e05240a081bb066a080463a819f25ee04a409e8187028d00a60d180ae804700f42ed812b007a002401185db0351008e2ed837b0139002601e80090046066c0b785e709c6074c3194023807a00242ed809e8013008c9818009013d008e01e8009013e008c97b806d052a014a011c03d0012027c01786df06ea0c6497b81a30d361e6c3b685e925f21f7c13784a309421294034937f0cd241dc9cd81851fb64c84847820500460334055806d00b2394c13d811900520baa08cc2db17b205a202cc0e3019209e46e0816b02f20dfc0b640299cc6392c7288dad0aae01640148e6c815731841df4023840a02ac08c823518c2008c73b8f011dba3c440c58f128233038c6eb40ab840a395472f8e5b1c8e393c2ab802318c2368c02c802927e5002601e819f0056077c00f80ab018a067c9c081b5001218440ca40ab807a067c01581df003e4e040c18161026604640ac8c3b0e310276055809c814b075c0528152813f00bc04f4159805e1f9c0ac4219805606a210aca9d04072a2c3278a56802f135c1f4801684030a7412b809c825700bc05740a5814a028409541f98b12453a0fad01d28c507c62a287e5009e37b20f4c4d51b0907662d5857483af028c802402b834200aa0eacb7f05fa2ea2015c19f0016489401541d386f608820e7c6eb1fc60e9a0e4c8c303322f920e3c4d7103a446a0e0ce2d204906c626b8ec0806700cc3c2832500061724644409f813e06a2004c009005e06c2004c00b005e027c00481a9247a00aa0dec3e1208d002600485d0837700242f041b980122ff20dbc00914d106d60048bb8836300249c441af801247c20cbc009182506560048c1083230024246418f801212420c6c0090925060e0048b9882ff00245db41798012282a0bac009183d05b600489f882d700245014169801227820b0c009179d05660048b7082af00245c5415380122bd20a4c00914a9051e0048a488283002451a413d801226a209ac009153104ce004896a825700244bf412980122a6a093c009122d04960048a80823b002454b411b801210ca08cc00917d5044e1aa84f70e2e201c3939199031e19b4407410d8cca04a207ec5e5277d0376047938a803300641f8838e81b31bac027875881af1a7c350854881a3034448580a5122503460508ce6819b002461740cb80122862062c009131d0226004804d034a0222060cfef108a3d2a057c1a5013d02ae00492088153089408680a9123e0f1c79340a987a6480204fc04d00390276004921f15bd022e0048bfe809b068c0d2804c80ff218c50f404d801201fc04586e3009a007c42381b701ae4e2404e8bfd0cca3c6204ed19b1169022e026801f10be211a03fc04d08aa007c4238249079a222c2f492fd0c1e4d540578571110a22d4333863b040501e614c800a80db00245aa404d801600ae0049188803f00340d2802e801b0694006401789f612f2006c02b0346002400b800b001a0ce45db819b143213d406e4017803e005c0db801d80da002a00bc00900160034351804d17fa49240048143003e0d7c0cd801d042a) (q (ReplayFast.packedGroup 6 0x365c07c8d98813f38a46ca80ff1c55025e004800b034a007407680e904260394029d3fb153a298448c8a6b153e0ccc4258c70807b1e3c0248009034a0074032911901061f34022806d00a600f40768e61104a04ec733405380ca020c02292c5084e3f9402980d1007601fe08d8a8280db039c06f803a80a709241458ebd04d501260298009034a007403f861b017a41ac02491ab0012014c0d2807f00da41ac02580a90ac2500203fc05300da002426b807f00963b048d180898c4a02a203fc0530012007403584d700da023c83b8025004e0e2c0448443087a30dc1df80a90a6a0ff2036c03f24d9014e029803f19f1014e004800b034a007402980e701c63124625806d0cd201fc0548dd9106e268406487ab0b12024c03c810d16560a7c52140938e021f9203fc6690096426405c8147012607a2036c0e301ce13ec98c870b23461e3c4d086230192084c525405380a603bc732808b01fe39848738e6680a736a46d380cf01f236948738daa807b37ec6ff813b1c0100ee70f8e2b027638a2005c1a70013027c01e8053013e002c00481a3018a00f40ab80cb0142471401d87190db633fc12d80cd031205fa01dc09f00fe025a005c07f019601b4005937d00760332065c01d019501fe14a8161013d007e00f8846801b003403f416b82d605bc53590fd27ed05be0b5829f053643f4570409f803a027a0b6c7b7144905ae10a829f0bb1051e27d90251c9901e60a38299053e291200ec1a1003a01b40cf8078803b068400e416994c219cc54f401d833e4a7c00e411d94b60a7c5cb400b823a0a7c14d800b02c300f4029415d823628120acc0cf1ba1055e19f833d125d054e14c829f053a292c51b87b721fa2a7c54e8389075e2a0c0ef8873257a1c649b78a60829719146f6821480bf135402f41499e62033c7aa414791b22cb20a0c5a1115203e40678ee5040e3ae2045c3cb011504ee1e4808a823710b40454115878e022a088c3c5011504161c0808a82030f4404540ff87aa022a07dc3d3011503e61e7808a813b15f404e40d781ae045207bc5650379013e02783a90756116437340cf8786022a060c43900de1f740a2814a812b0eec30a825301b502260b8801680af11f42408408806b00140288c550ae6165c08a8057027e02541d680350112033c06087e10ced033e01a807100a202542b983ad000a31542cb811500ae04fc04480cf060e050c831845905ce059a067cc55050a1734060816702221c22060c1930cee135401e81a8806b02542b98051075a001462a8597022a030401a805701ca04fc1e082050dfe1e0c0178809019e0a14a1d81230b9a1192067d1e90566111c18382d5200e0c143a990010f261efc0c6851f1c690256002805118aa03dc3c1802f002e00140288c550ae6165c08a80f9000a15cc0288c550b2e045402b813f00e2009406780050ae6014462a8597022a030402b813f00e2009404a80f70f0600bc40484fb0a3a0acc1fa803501ca0f0410286ff01f6057c44a8281060e0b5439783af020a0c143a790010f021efc08d851f28b63a442388f4681f70acc072816708fa057416a83050e9e40043c087bf0236147c34140f7800a01442b980570dfe31542cb8115027e02d6213904e80af014462a859700e215cc0028057011e009403e840f016a483433b8443084e07ea05ac05100ae01f4205840f082201c40478025000a31542cb8573016a1e843c188e701f600bc07f819d084e110c36785c680fb41d4044906a80af00142b9805118aa165c08a805702761bfc03e81410c5501f6002857300a231542cb811500ae01c4847840f081601f48478035000a15cc0288c550b2e045402b813b0dfe46c404d807102ce04040c0810f059200bc61a80910342069c44a91a50bee0a0c1838799126e37dc2e2817b261e05da03ec1dd0c86099405a859700e2059c07b807d0d661e3485f4141800a15cc0288c550b2e0454038816711d2116422e8093084612f209dc40d22fe371202bc03500a2315400285730b2e04540608a3f0782081437f813b01c603bc733815f1c92015c223844d211e3714734840f0816147c3df8fe9031e11b40a3405780ae399a09dc03500a2315400285730b2e04540608a3f0782081437f814103e6057c09d8149075a111c02bc057031905261e083930822103c205851f0f7e3fa40c6818f089a11b46f381478e06108c3154141806a014462a80050ae6165c08a80c1147e0f0410286ff01ce36ac28f87bd0f7e1e047f4818d088e423c1fa811a81cb039496040fb81f619da075caf7053a2f42052cd95014a069480340a5805e00a405240e19cae03840758df8827b0a74852413b9b62039c6d04135826a28bc14e8a64826b0a6c14f8ad8815302a41f1808a82671364017412b8bc6232c06b9360825338740768f0881cb03bc0748e1681c303940708d90821b0dfc0454109838e36dc0e091a4811704cc5e2810d12ea04a4601808b025627ec084813515d643f41c48c00826b04cc14e8bc48267069c045412b8342022a094c12926062f12094c08b0f6e148a030c3a507560184085412789463752092c4f90f81041e0838a4e8233075c4bd80a115e10426086897517ea04245d185230146022c3db813b180504360d2808a8213022c08487111805042614e829915d62cf49d2829f14ed03c6078832a81eb) (ReplayFast.packedGroup 6 0x38d40498f52802b014c023807b007e010c00481a709fe008c00a82730772289a024c04700a60114004803f0086059403d80b5034e00a401584ff02a2147409284d900921a2403985b30ac2023ca168fe506be183c7d48665016e025c0068f371c8a024c76b408f9d4607fa039c0591d7e07fa02cc665017e088c10a4053808e00240d384ff02a201648d1851d1fe6014a02cc0b5001213fc28d802700b2023c03a80a900e612f4a06841f0c55023e00484ff02a2016424286810772009c28d8047002202d40d386230c4a1b7401987970aa601cc33b854903b207d42b3808f02d64a4c9ae408f813228fa02cc0470022004c05a8009034e00ac259843f00b2188c31291af012a0ee423d80db0a92076443b85630aca05ac03cc079013203bc6f74059808e05447f980a8808f0eec02c808f0012011c2208025024e10fc05280b102ca00ba058c2a5016a03d4054408f8012016452e82a5008e110401280b509fe05440418167011e047c054408f81b233747a581cf011e30c48d293190f8501660048047024e1b740238441004a0024093843f0966069c02c8623235e1bbc0528625011e4dd4a164059816a011c25184b30882009400481270056054405c8759015a023c5b1847b001a46940d386650176443402c80cb04be00548a380b1155d032e768800101f23b3205dc621036102e605a8047074e02a40418009016a069c015815108f619948a3800d018a046c0a68b44808f0eec05c804702e605c401240b9801213fc0a884850d0200a405c80ba818b3d14790813b1e7902ee8d180ba817f3d9c7af80f91ea102ee1dc862f0c62109c51380bd083102e600481a7234613fc28e80b5074e014c0b2815502a20eec04184a5090a1a04343866d077200ac0ec85af11be180436391af018605ec6778798816f19947978f5f1c7a3a14227811880a7014c0544047801213fc0a884850d020ee41dd80b5034e00a428d802700e611fc1d383ef07e2152401280b9096e05540b280a90ace158c2b081d9008e029c0b58098816b00240a183bb004e02d4012817307e207a205ac00909aa054421c812102b6059a04cc09900f1029e05383fb15ed02be36e8008814b188c312825303b1026608080cf1bbd01d603a80991a9a03fc6244099820203e4628407580ea3132017c2a5004e00bc0a88ceb20321d2c17b805d27e100be02484f9024610e42328ceb00623ab2014c1a5005e00a204bcf4d019e3cd2049c3ff04c62bda044cefd1e06022c6e740799e42379c0458f3c80eb352407d8d6080e32b8424b8bd080b33d247b080f91eb1014e029901d0099014e26a84e1043101360268f2f1e8204546f8404d809a3c940808de0809b033c0458dea809300bc26a84a302a21284242813309ae073c02680a90aa6059c2548053005e135425181510942121409984d7039e0134054855302ce069c3368a5d0b4e068402482a5094a44ac83e8319023e439405e879902f633bc06180990776043a029c2a500e201d4166404d805e04cc26a81510946128424282a52429012626d802e807b266c04440399e0603b470c402189f23de43668c78802b490400a829b14d500569208ae0800f024c0048007015e05b2003c007007a0ebc3474007812e0024010803d000e069400e81630f1e005410883af03be05a402c8049017d001e00380390149001e004803d075e077c010804d00a6007402c812927f601e40768e0b026e04e43c783dd100a384c71280071c8101e6749813702721e3c1ee88051dd63c8c0038f4680b336746f480e91c61014e01e83af03be014c073804d1e7d014e01e83af03be01347368f3f007203b471d404d82d20a7c0cc4039807201260478009034a00f402480b709ae17ac76090e70169012600491a3034a02cc0f28625038d00e6004803d034a007405f40158012025c01c8015007a1e3c02483b7011e13548788547094e13ec1d8842708420134233894907324f0c21d86c6809b40f4026830d017501362d6862526b230e436387e280930e4c1d880a90356104c2d684fb07d21fb4026403981ca03bc076803d0f1e363c1078009034a012200ac0ed01de016400a80e50012135c00e81a50f1e36dc6c785c9041e1dc49c18052802b002401e8097003a069400a80790125005684380391c5a00541c6816680f3016426b803d0bd63b041ed85b480b3039c00481a500b2031406680dd019620dc03c40cd807a0164062801d01da38640b181651c123814066811d141a04e41d781de819b112c2268e15045a386a065ce5902ca391c225844d1caa08b472e40c58012069400e803d012e039405fd39b0cd2023c1c691f680b300240d2801d01ce4fec02c829f0a8e02fc3db8092817f2f444b68bef17da4dc44514059803a4fec02c803c814b20dc0494049803a01249fd4097906e002c049408988220222049c0bf053e0a5c599405980120694024ca6b02a6246201ec0490016002401e80970126046c032858920b23f9409a804700b21b1a049c097007a0124004800b034a439c03288052232162489a8fe50b66024c2b18561008e49a4046816b125e38bc73e81070231025e01e80490012025ca2d80c521ce16242d98fe5008e0292062c0e90116439c70f409781de03b46cb80cf21ce364a01ec04900121e3c01e813f084e18bc31586dd0db2172404b809f01de)))) (q (q (ReplayFast.packedGroup 6 0x14e0e280ea80a3026c58590068067010c0198f031cf207545e580d512c900ce0218bd103aa3bf473a844b1811008e0b2808100f6034c0218001002a00a4005805d00462f4406780f900662ea44c08c09182e0b045bf4033804200648e780bd200e388a011c08100ba059403d80d300860004010801500ee058c014801d001602e401984b70032473c01280bd02e601442da83f1060e014c94c912d084e008c0888e211dc63adc79480ab1e55008e0118ec880a715c43188661012a40f2028c8410c56109c89640338cca00340628f0f1d023a5c11a82331d9a3bc415c82d916c1003e005800480030fd40108029001e08d4000803304e500060408029004208141fa802d0236003c11a8051021a000423680bd07f602343cf87331fd20642028c3f50066387c13981d68067011c9c5400f8102046c1fa802d00420144213800f00a60fec09d803280a7020402883f5005a003c0158029084e005402b80530042020408d8f1f1dc2153477e809d02c63a3202bc3f5017a095c9c580852736020408d807b040a0414086813b141a399406380c900a63b9c0d6857d03ce1cec7f586e90f3e00040e2812d1cf203cc2ae40538c1e40ea007c029004202041fa802d0236014421381d11e3a399c9cd938b017a04140868085005628340078ee90e96011a007c0c9018e3ce40408f1d04ae0054102802908da06b400780010f3e1cb43b286e503c6079c09885831d22120c7a3400f835a3c7403d81c51e0a04b473d81631d22419c16c800f12b10146010862a806701b4730401980320014010803300c2407413f8095009636da019c0510b1200642d98015004200cc6aa911304920c1a019c0210b1200642d98029096e0054028805303961da41dd8033004a0fc402c81671952017c02b847e80bf044c2e980a480b30eec01980b908fa12f402bc09500990156213813e80a708dc18381ed025202f49ae886880a3162400c85b300ba12dc00280b90de201ec03b8033004a0fc40b2816305a6154c33088a52079006600a8019044e00542d7878f0ac6159c0fe923324d216bc0af81130c461a2c1448a248033158c2b381fd01f5001601080e900ba0014311801900a2034402986570aca10e405a80b90b12254a029c05101a2001402e8019016a10e405c821d04ba01bc63080c10066422c33b804b027d0146002805d00320484194908a803302e402180e302be048c3d987dc800b001402181650151001600c856f000a058c03288ef01ad001600c856f08be10e405a80b902ce053c0a2848300a600147ff8051018205cc02f84bd076a0fcc2a48657006a076a029c01908be15bc01080530cae4a641dc8a4705a1014e21c801908be059c05c815104821e3c9a7848301d202c402e80b5003a00a412e80c100ae0e6c02580750cee03849fd8a5700aa0734029405788be10e41d7805e80330ca400c405394de042c487401981a2038c05c83bb075e23a40138019023100e667f8c7101be227a010c05702ca0454021816300ba002c2e4802901720ee401086250c3e025c0658113094a12fc2a980650de20f7c78682d3002a037402982d30072015402c85d90d5a1ffc5e882f312d901660438069025501565dd82fd17d900e601c8f0701da033c70a4053971a014c5b585d9221e251a029d3c50ffe1be45bf88a3129d008602b8165022a010c1d78020808710e40934021802a0ee42e4800300ae058c0b2805d003a002c05c80210196044c2de862f0c1e40ec305836b044e4e1c34685f50c7e099c83982d300b1008602b816300ba02e401080550ad21df433040218b92000c04a83b900ae058c00a80b100a601940138621022a059402e801d001600a4062802108fe1a341f8884905760094776807b00864aa40a0811c8043031402e80b9090a12b421f844101ba003451382d3200e010c01d870902ba05ec0108719284a046c09e40c5818a052407c81111e5904ce88c814105a600ba08ac05702c617242b58003217a035e9b3859301ad015e09983af0e36045403a8057016a10e40138677027d015ea06910d1fe6009c02b41158172189407480cb126900d611f8035048102260448135022a056209acdcd02023bfa099c0a90c4a0ebc026412b930e30240d98c20808f02f4048826c8013011c00441298362002202fc05f0011049e7568008824b051c00440218042002208fc547001104760a5800882130424004406180c20022069c0d30011017602e8008823307c40044113824a002200bc0170011043e38880088217044c00441078712002207dc6d7001103d63db800881df1dc400440e98dee0022073c4a700110396235800881c71f9400440d98d2a0022068cded001103368d280088197042c00440bfa346002205dd11b001102e627c8008816f13ec00440b589aa0022058c6d9001102663708008812f147400440958a360022049c5190011018e26b8008806f05940b180451e223a64741803707ba0eac041809300c63d743ec8ef28127115c1ee80091ad635b40228017075100de0048d6b02ca3a0c0b18e991e2235b4022808107520eac22380371eba115c00b4037840a03cc01b87d91d9e08bc779408f986619cc5dd40739fca0022029c3e909fe04aa024c7ab002239ca023c4d90eed00be52b8a9d12324e5c54540158012014c0b280490dba00bc00a40239e4e) (ReplayFast.packedGroup 5 0x1fc006401380e620142c4804d0b66004c2b38032801f003400280010f5a439c021800f01de4e0c00e8dbf003e2a7c48c8a9d020e26aa007c04321ce00043d68fef269e01fa006c001003e001400787ad21ce010c04f80151fde003200ad0e7000a010c04f80010f5a007c0318db70bd6084451b80a11231003e000801f000a003c008c805186e04fa007c0730f5a02a401d9119001b22a448c80a315050016000801f000a00340318e2d204a042405f803d01990016000801f000a003633483bf0f5614d47fd80a901ba00fc0924005803a000403185eb015a02cc05b80e5004e00140b8802500ca01ac03a86230e15001609483e9016e005c0f08528800302e41d7800f001a018c0138001000a012c20580ad116e22f2002c00d004202ea000c00f075e003405c80cb013200140008063004200a400a8db71e9602e40658099263a012c716827f26321c2c11d8a24801b00a400783af001a004c008802d203a426402a862a80230264002400d81ce003c1d78fef005a407436486eb2132503435b80110032401c00d80fb06d2501c006401b9b3638e407f8e3e8033503484c8fef04e203ea008c00f075e1b24a0686b7074a14d41d38011213240740168fef002a0064803834501fa0074875800d041600ba00cc3af002a003c1d28227281a426480e802d0056189c089809f0bee04bc08d815d24ee3062007c05d0056003c1d7800b000202a400c8665001a01e200bc0bb002e012c1d585390a6a006c222404180823b840458dc28083033c0808dc0804718bc009c0210082008400986af0ad218940498095004e01d40548fef281a1f5438d8457202a004433b841f077e008c32092cb10ad01063d680130d5e189404980950b92009c03288c9077e40940e1927d0c82000c0238f990082498c9364047897a056c09383f1022d004e31280130a6a15ac054806500020efa011c1c30bea16fc78640138c4202bc31280950026019446480c50046011c88c801d000205941df846703f2071400640238026008c3d64047812a18940578621002623240008065015e02541df81f9008e3e64230802902ca08e40994047808e221c01f807c808f007411c92c4802702a47f7940d0faa1c6c85d8119002600447cc83bf03f2221c00e80da8087011403283dd0105000600083af002a002c003403384e6029a011c0010f1e0ebc00a40018002020400a807700f6059400e800b017203bc0078021004e008c1d58f4b11de3e1411382d318c211043d18025012203c407b85b506d5008e010812900030594040807b01a6010c00a80770052002c0108001004600cc25b8019004a014c02880470075)) (q (ReplayFast.packedGroup 4 0x3bc0f78001800603d400080a309a21c647bc91cb24aa043c5924005800603d400e88b3003a002c4f8400380060074005802913e22fbc4b68355023e2fb419f84d3000e4714451817d15c22f4404d8004800f002c08f8bed003a27c400087190e463de4400925523b2472c59980c31736183c1af80cd1fa201c2001c11f0006003400380108007000c004829f003a26ac14f8a9f0006000414f8011001e2a72008c0290489003e14f829909a621bc01c83090b3219c43378a83225e21342e587fa800f00740058029053e26ac54f829f153a001c920829f053200e42e4802f00ce292a000c0010016077a006c003001316c40408035015100162f580ba8007002c000800d00121eb40018fef009208f4022884f05f1000e0068009016e00043d6820503be007c002806301de4e0c00e8db719c20fa405f85c90bae17ac3128003004e08fc43d804f0fee1d0401882b3088e376c007805b0392023c2e28cf518e22704588884b15a1003e0b1800f00223bdc7898f650a4e3a6a008c0f91e9e3c247498eeb0fb239fa007c0371ead00260068001000a02dc0398009002202a417c853f0a6a163c0fc80230d6900360028001001a003c3d68015002e20142c48013011216cc0208101019e159c1048db4802f1eb405491190f990056007800500e6) (q (ReplayFast.packedGroup 1 0x1c4c98001182d001e002800301b2002c5f64005800603d4077800b00520014004896d0d262ccc6968351000d002600180f5005223b4002800301ea) (ReplayFast.packedGroup 0 0xe800b000603d406c80050002040c4e64001800a000c06c80ef0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32969 : (runProg 6 (evenMask 217) (s32969,get4 s32969 0) p32969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h94 h99 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,Z5279,Z986,Z986⟩,⟨Z1946,(R (R Z5786 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6895,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u76 Z187 76),Z4451,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1191,Z5385,Z1191,Z1191⟩,⟨(R u99 Z2233 99),Z6078,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3041,(R Z7275 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z459,Z5067,Z459,Z459⟩,⟨Z1418,Z5493,Z1418,Z1418⟩,⟨(R u109 Z2420 109),(R Z6420 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,(R Z7695 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5162 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1725,Z5624,Z1725,Z1725⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4182,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z5311 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5850 u60 60) u124 124),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u120 Z2868 120),(R Z6994 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4531,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1254,Z5419,Z1254,Z1254⟩,⟨(R u109 Z2313 109),Z6150,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7493 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z500 76),Z5089,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),Z5522,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),(R Z6516 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R Z7745 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5197,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1757,Z5666,Z1757,Z1757⟩,⟨(R Z2651 u56 56),Z6731,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4246,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5330,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z7025,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4599,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1330,(R (R Z5440 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u45 Z2330 45),(R Z6252 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z7542 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5112 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1553,Z5552,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6554,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z907,(R (R Z5219 u60 60) u124 124),Z907,Z907⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z6808,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4347,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R (R Z5360 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2183 u108 108),(R Z6026 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2993 u124 124),(R Z7129 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4699 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1380,(R (R Z5461 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2362 109),(R Z6371 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3310 120),(R Z7589 u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u76 Z593 76),Z5137,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),Z5589,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R Z6630 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3616,Z7834,Z3616,Z3616⟩⟩,⟨⟨Z941,Z5253,Z941,Z941⟩,⟨Z1860,Z5738,Z1860,Z1860⟩,⟨(R u120 Z2771 120),(R Z6847 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z991,Z5284,Z991,Z991⟩,⟨Z1956,(R (R Z5799 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u120 Z2820 120),(R Z6921 u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4462,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1196 u88 88),Z5397,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2247,Z6086,Z2247,Z2247⟩,⟨Z3045,(R Z7291 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z481 u12 12),Z5072,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5500 u60 60) u124 124),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2424 109),Z6432,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3413,(R (R Z7710 u92 92) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z724,Z5176,Z724,Z724⟩,⟨Z1733,(R (R Z5644 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6708 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1007 24),Z5315,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5860 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7009 u104 104) u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z281,(R (R Z4542 u60 60) u124 124),Z281,Z281⟩,⟨(R u93 Z1287 93),Z5424,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2317 109),(R Z6190 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),(R Z7500 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z504,Z5093,Z504,Z504⟩,⟨(R u93 Z1498 93),Z5531,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),(R Z6528 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,(R Z7749 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5203,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1761 u97 97),(R (R Z5677 u60 60) u124 124),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u120 Z2660 120),(R Z6741 u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5335,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,(R Z5998 u104 104),Z2150,Z2150⟩,⟨Z2953,(R Z7045 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u8 Z308 8),Z4615,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1353,Z5444,Z1353,Z1353⟩,⟨(R u45 Z2334 45),Z6272,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,(R Z7546 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z544 76),Z5117,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1557 29),Z5558,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z6602 u104 104) u108 108),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3575,(R Z7809 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z922,Z5229,Z922,Z922⟩,⟨Z1832,Z5716,Z1832,Z1832⟩,⟨Z2734,Z6815,Z2734,Z2734⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4359 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5368,Z1140,Z1140⟩,⟨Z2187,Z6036,Z2187,Z2187⟩,⟨Z2997,(R Z7149 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4722 u60 60) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1401,Z5466,Z1401,Z1401⟩,⟨Z2381,Z6380,Z2381,Z2381⟩,⟨Z3319,(R Z7606 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1595 93),Z5598,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z6644 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,Z7844,Z3632,Z3632⟩⟩,⟨⟨Z960,Z5259,Z960,Z960⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5745,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2775 120),(R Z6861 u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z995 24),Z5297,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1969,(R (R Z5808 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u103 Z2827 103),(R Z6958 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4502 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,Z5403,Z1200,Z1200⟩,⟨(R (R Z2267 u12 12) u60 60),Z6118,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3049 u124 124),(R Z7371 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z5078,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1475 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3425,(R (R Z7716 u92 92) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z748 u16 16),Z5186,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1737,Z5652,Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z6720 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,Z5320,Z1019,Z1019⟩,⟨(R u8 Z2048 8),Z5868,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7014 u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z291,Z4550,Z291,Z291⟩,⟨Z1304,Z5429,Z1304,Z1304⟩,⟨(R u109 Z2321 109),(R Z6204 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3196,(R Z7517 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z524,Z5100,Z524,Z524⟩,⟨(R u29 Z1503 29),Z5537,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R Z6541 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3491,Z7756,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5208,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5691,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u120 Z2673 120),(R Z6756 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z5342,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2157,Z6006,Z2157,Z2157⟩,⟨(R Z2970 u60 60),Z7105,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4655,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1358 u94 94),(R (R Z5451 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2338 45),Z6288,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3263,Z7554,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z548 76),Z5125,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6610 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R (R Z7816 u64 64) u104 104),Z3585,Z3585⟩⟩,⟨⟨Z926,Z5235,Z926,Z926⟩,⟨Z1836,(R (R Z5722 u60 60) u124 124),Z1836,Z1836⟩,⟨Z2754,(R (R Z6832 u92 92) u108 108),Z2754,Z2754⟩,Z3821⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4393,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1146 u94 94),Z5373,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2199,(R Z6058 u92 92),Z2199,Z2199⟩,⟨Z3016,Z7165,Z3016,Z3016⟩⟩,⟨⟨Z406,Z4731,Z406,Z406⟩,⟨(R Z1407 u92 92),Z5474,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2386 45),Z6388,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R Z7615 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5147,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5603,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨Z970,(R (R Z5265 u60 60) u124 124),Z970,Z970⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5752,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,(R (R Z6868 u64 64) u108 108),Z2779,Z2779⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z5304 u60 60) u124 124),Z999,Z999⟩,⟨(R Z1974 u104 104),(R (R Z5815 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2831,(R (R Z6985 u92 92) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z244,Z4517,Z244,Z244⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5410,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u45 Z2302 45),(R Z6138 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7381 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5085 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1490 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),(R (R Z6508 u92 92) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3451,(R (R Z7731 u64 64) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z776,Z5193,Z776,Z776⟩,⟨Z1752,Z5658,Z1752,Z1752⟩,⟨Z2628,Z6725,Z2628,Z2628⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4234,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5325,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),Z5958,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z7019 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4583,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨(R u109 Z2325 109),Z6216,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u94 94),Z7525,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z531,Z5105,Z531,Z531⟩,⟨(R u29 Z1507 29),Z5542,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R (R Z7797 u104 104) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5212,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5701,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2688 49),Z6800,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4327,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),Z5353,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z2989,(R (R Z7121 u92 92) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u103 Z346 103),Z4667,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3298 120),(R (R Z7580 u92 92) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z557,Z5131,Z557,Z557⟩,⟨(R u93 Z1581 93),Z5580,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R Z6620 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R Z7824 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z932,Z5245,Z932,Z932⟩,⟨(R Z1840 u35 35),Z5733,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u120 Z2764 120),(R Z6840 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4411 u60 60) u124 124),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1154 24),Z5380,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2212,(R Z6070 u104 104),Z2212,Z2212⟩,⟨(R Z3023 u60 60),(R (R Z7265 u104 104) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z5061,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1411 u92 92),Z5479,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2409 109),(R Z6406 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7622 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z693 u16 16),Z5156,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5610,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3668⟩,⟨⟨Z981,Z5272,Z981,Z981⟩,⟨Z1936,Z5760,Z1936,Z1936⟩,⟨Z2802,(R Z6890 u92 92),Z2802,Z2802⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z988,Z5280,Z988,Z988⟩,⟨Z1947,(R (R Z5787 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u120 Z2817 120),(R Z6900 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4457 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1192,(R (R Z5387 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u99 Z2235 99),Z6080,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3042,(R Z7276 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z469,Z5068,Z469,Z469⟩,⟨Z1424,Z5494,Z1424,Z1424⟩,⟨(R u109 Z2421 109),(R Z6424 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3355,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z712 80),Z5163,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1729,(R (R Z5635 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u49 Z2590 49),Z6682,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4183,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z5312,Z1004,Z1004⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5851 u60 60) u124 124),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u120 Z2871 120),Z6995,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u8 Z262 8),Z4534,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1255 29),Z5420,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7494 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z501 76),Z5090,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),Z5523,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),(R Z6518 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,(R Z7746 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5199,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1758,(R (R Z5669 u60 60) u124 124),Z1758,Z1758⟩,⟨(R Z2652 u60 60),(R Z6737 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z5331,Z1042,Z1042⟩,⟨(R u109 Z2128 109),(R Z5988 u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨Z300,Z4603,Z300,Z300⟩,⟨Z1332,Z5441,Z1332,Z1332⟩,⟨(R u45 Z2331 45),Z6256,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R Z7543 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z5113,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),Z5553,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,(R Z7803 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z908,Z5220,Z908,Z908⟩,⟨Z1829,Z5710,Z1829,Z1829⟩,⟨(R u113 Z2719 113),(R Z6810 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4351,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z5362,Z1114,Z1114⟩,⟨(R Z2184 u108 108),(R Z6028 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2994 u124 124),Z7135,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4702,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1382,Z5462,Z1382,Z1382⟩,⟨(R u109 Z2363 109),(R Z6372 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3313 u124 124),(R Z7590 u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5138,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1592 93),Z5593,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R Z6632 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,Z7835,Z3618,Z3618⟩⟩,⟨⟨Z957,(R (R Z5255 u60 60) u124 124),Z957,Z957⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5740 u60 60) u124 124),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2772 120),(R (R Z6856 u104 104) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,Z5293,Z992,Z992⟩,⟨Z1957,Z5800,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6930,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4463,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1197 u88 88),(R (R Z5400 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2253,Z6088,Z2253,Z2253⟩,⟨(R Z3046 u124 124),(R Z7312 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z5073,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),Z5501,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6436,Z2435,Z2435⟩,⟨Z3417,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z745 u16 16),Z5177,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1734,Z5645,Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R Z6712 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),Z5316,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2041,(R (R Z5861 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7010 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z282,(R (R Z4543 u60 60) u124 124),Z282,Z282⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2318 109),(R Z6192 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R (R Z7514 u92 92) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z505,Z5095,Z505,Z505⟩,⟨(R (R u93 Z1499 93) u94 94),Z5533,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2497 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,(R Z7750 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5205 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u97 97),Z5678,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u120 Z2661 120),Z6742,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4294,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,(R Z6000 u104 104),Z2151,Z2151⟩,⟨Z2963,Z7051,Z2963,Z2963⟩⟩,⟨⟨Z317,Z4618,Z317,Z317⟩,⟨(R (R Z1354 u92 92) u94 94),Z5445,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2335 45),Z6276,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3259,(R Z7547 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u76 Z545 76),Z5118,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z6604 u104 104) u108 108),Z2522,Z2522⟩,⟨Z3581,(R Z7810 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z923,(R (R Z5232 u60 60) u124 124),Z923,Z923⟩,⟨Z1833,Z5718,Z1833,Z1833⟩,⟨Z2742,(R Z6817 u64 64),Z2742,Z2742⟩,Z3817⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4363,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5370 u60 60) u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z2188 u108 108),Z6046,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2998 u124 124),(R (R Z7151 u64 64) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4723 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1403,(R (R Z5470 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2382,Z6382,Z2382,Z2382⟩,⟨Z3320,(R Z7610 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1604,Z5599,Z1604,Z1604⟩,⟨(R u113 Z2554 113),(R Z6646 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨Z967,Z5261,Z967,Z967⟩,⟨(R u109 Z1905 109),Z5746,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2776 120),(R (R Z6862 u64 64) u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4147,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z996 24),(R (R Z5300 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1971 u104 104),Z5809,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2828,Z6969,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4503 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1203 24),(R (R Z5405 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6128 u92 92),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3050 u124 124),(R Z7375 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z491,Z5079,Z491,Z491⟩,⟨(R u29 Z1476 29),Z5508,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6494 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3427,(R Z7721 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5190 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6721,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4219,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5321,Z1025,Z1025⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5872 u60 60) u124 124),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2893,(R (R Z7015 u64 64) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z292,Z4551,Z292,Z292⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u109 Z2322 109),(R Z6206 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R (R Z7521 u64 64) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z525,Z5101,Z525,Z525⟩,⟨(R u29 Z1504 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R Z6542 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,Z7761,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5209,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5692,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R Z2678 u124 124),(R Z6795 u92 92),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3769⟩⟩,⟨⟨⟨Z87,Z4314,Z87,Z87⟩,⟨(R u93 Z1088 93),Z5345,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2158,Z6008,Z2158,Z2158⟩,⟨Z2978,(R Z7106 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z343,(R (R Z4661 u60 60) u124 124),Z343,Z343⟩,⟨(R (R Z1359 u92 92) u94 94),Z5452,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2339 45),(R Z6292 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3292 120),(R Z7556 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z550,Z5126,Z550,Z550⟩,⟨(R u29 Z1568 29),Z5576,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6612 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3586,(R Z7818 u108 108),Z3586,Z3586⟩⟩,⟨⟨Z927,Z5236,Z927,Z927⟩,⟨Z1837,Z5723,Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R Z6833 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3822⟩⟩,⟨⟨⟨Z141,Z4402,Z141,Z141⟩,⟨(R (R Z1147 u88 88) u94 94),Z5375,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2205,(R Z6060 u92 92),Z2205,Z2205⟩,⟨Z3018,(R Z7207 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z5057,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),Z5475,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2394 45),Z6392,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R Z7616 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5148,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),(R (R Z5605 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩,⟨⟨Z971,Z5266,Z971,Z971⟩,⟨(R u109 Z1917 109),Z5755,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6871,Z2780,Z2780⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4177 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),Z5305,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1975,Z5816,Z1975,Z1975⟩,⟨(R u103 Z2832 103),(R Z6989 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z247,Z4518,Z247,Z247⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5411,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2303 45),(R Z6140 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z497 76),Z5086,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1491 93),Z5519,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2477 80),(R Z6510 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3452,(R (R Z7741 u104 104) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5194,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1753,(R (R Z5660 u60 60) u124 124),Z1753,Z1753⟩,⟨Z2644,Z6728,Z2644,Z2644⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z5326,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2115 109),Z5962,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R Z7020 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4587,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u94 94),(R (R Z7539 u104 104) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z533 u12 12),Z5106,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1508 29),Z5544,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6548,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R (R Z7798 u104 104) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z894,Z5213,Z894,Z894⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5705 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2693 49),Z6801,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1099 24),Z5356,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2179,Z6016,Z2179,Z2179⟩,⟨Z2990,(R Z7123 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z347 u72 72),Z4671,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨(R u109 Z2359 109),Z6364,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u120 Z3299 120),(R Z7582 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z558,Z5133,Z558,Z558⟩,⟨(R u93 Z1582 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R Z6624 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,(R Z7825 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z933,Z5246,Z933,Z933⟩,⟨(R u99 Z1847 99),(R (R Z5735 u60 60) u124 124),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2768,(R Z6841 u108 108),Z2768,Z2768⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4414,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1155 24),Z5381,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u99 Z2229 99),(R Z6072 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3024 u60 60),(R Z7266 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z5062,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5480,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6408 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3339,Z7625,Z3339,Z3339⟩⟩,⟨⟨(R Z694 u16 16),Z5158,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5614 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3672⟩,⟨⟨Z983,(R (R Z5274 u60 60) u124 124),Z983,Z983⟩,⟨Z1937,(R (R Z5771 u60 60) u124 124),Z1937,Z1937⟩,⟨(R (R Z2810 u39 39) u56 56),Z6891,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R (R Z5282 u60 60) u124 124),Z989,Z989⟩,⟨Z1948,Z5788,Z1948,Z1948⟩,⟨(R u120 Z2818 120),(R Z6906 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z194,(R (R Z4458 u60 60) u124 124),Z194,Z194⟩,⟨Z1193,Z5388,Z1193,Z1193⟩,⟨(R Z2238 u108 108),Z6082,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3043,(R (R Z7277 u64 64) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z476,(R (R Z5070 u60 60) u124 124),Z476,Z476⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5496 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6426,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3357,(R (R Z7706 u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z715,Z5164,Z715,Z715⟩,⟨Z1730,Z5636,Z1730,Z1730⟩,⟨(R u113 Z2602 113),Z6684,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4187,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1005,Z5313,Z1005,Z1005⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5852,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 Z2877 120),Z6999,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4535,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1281 93),Z5421,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2315 109),Z6160,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),Z7495,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z502,Z5091,Z502,Z502⟩,⟨(R u93 Z1496 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),(R Z6520 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3460,(R (R Z7747 u64 64) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5201,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1759 u97 97),Z5673,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6738,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4250,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5333,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2133 u97 97),Z5990,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2946,(R Z7035 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4610 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1341,Z5442,Z1341,Z1341⟩,⟨(R u45 Z2332 45),(R Z6264 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,(R Z7544 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z542 76),Z5114,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,(R Z7805 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z920,Z5221,Z920,Z920⟩,⟨Z1830,(R (R Z5714 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R Z6811 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4357 u60 60) u124 124),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1127,Z5364,Z1127,Z1127⟩,⟨(R Z2185 u108 108),Z6030,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2995 u124 124),(R (R Z7145 u104 104) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4703,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1383,Z5463,Z1383,Z1383⟩,⟨(R u109 Z2364 109),(R Z6376 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z7591,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5139,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R Z6636 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z7840,Z3619,Z3619⟩⟩,⟨⟨Z958,Z5256,Z958,Z958⟩,⟨Z1871,Z5742,Z1871,Z1871⟩,⟨(R u120 Z2773 120),(R Z6857 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z993,(R (R Z5295 u60 60) u124 124),Z993,Z993⟩,⟨Z1967,Z5801,Z1967,Z1967⟩,⟨(R u120 Z2822 120),(R Z6951 u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z213 1),Z4474,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1198 u88 88),Z5401,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6092,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3047 u124 124),(R Z7354 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z486 76),Z5075,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1471 29),Z5502,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),Z6440,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3422,(R (R Z7712 u92 92) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5180 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1735,(R (R Z5650 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6713,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z5317,Z1009,Z1009⟩,⟨(R u8 Z2043 8),(R (R Z5866 u60 60) u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7011 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z283,Z4546,Z283,Z283⟩,⟨(R u93 Z1293 93),Z5426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2319 109),Z6196,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R (R Z7515 u92 92) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z510,Z5096,Z510,Z510⟩,⟨(R u29 Z1501 29),Z5535,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2499 49),(R Z6538 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3488,(R Z7751 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u97 97),Z5679,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u120 Z2666 120),Z6746,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4301 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z5338,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2152,(R Z6002 u108 108),Z2152,Z2152⟩,⟨Z2964,(R Z7087 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z340,Z4619,Z340,Z340⟩,⟨(R (R Z1355 u92 92) u94 94),Z5447,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2336 45),Z6280,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3260,(R Z7549 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z546 76),Z5120,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5570,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R Z6606 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3582,(R (R Z7811 u64 64) u104 104),Z3582,Z3582⟩⟩,⟨⟨Z924,Z5233,Z924,Z924⟩,⟨Z1834,Z5719,Z1834,Z1834⟩,⟨Z2743,(R Z6829 u92 92),Z2743,Z2743⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5371,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2189,Z6048,Z2189,Z2189⟩,⟨Z2999,(R Z7156 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4727 u60 60) u124 124),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1404,Z5471,Z1404,Z1404⟩,⟨(R u45 Z2383 45),Z6384,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3323,(R (R Z7611 u64 64) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5145 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6648 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3637⟩,⟨⟨Z968,Z5262,Z968,Z968⟩,⟨(R u109 Z1906 109),(R (R Z5750 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R Z6863 u108 108),Z2777,Z2777⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,Z5301,Z997,Z997⟩,⟨(R Z1972 u104 104),Z5810,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6982 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4507,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5407,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u45 Z2297 45),Z6130,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R (R Z7376 u64 64) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z492,Z5081,Z492,Z492⟩,⟨(R u29 Z1483 29),Z5511,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6496 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3428,(R (R Z7722 u64 64) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5191 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1750,Z5654,Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R Z6723 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4227,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5322,Z1031,Z1031⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R Z7016 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z293,Z4563,Z293,Z293⟩,⟨Z1310,Z5431,Z1310,Z1310⟩,⟨(R u109 Z2323 109),(R Z6208 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R Z7523 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z529,Z5102,Z529,Z529⟩,⟨(R u29 Z1505 29),Z5540,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z6543 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z7762 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5210,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 Z1799 99),(R (R Z5695 u60 60) u124 124),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2681,Z6796,Z2681,Z2681⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z5347,Z1091,Z1091⟩,⟨Z2159,Z6010,Z2159,Z2159⟩,⟨Z2979,(R Z7118 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4662 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z5453,Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z6352,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3293,Z7559,Z3293,Z3293⟩⟩,⟨⟨Z554,Z5127,Z554,Z554⟩,⟨(R u29 Z1569 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),(R Z6614 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,(R Z7820 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z929,Z5238,Z929,Z929⟩,⟨Z1838,Z5724,Z1838,Z1838⟩,⟨(R u120 Z2762 120),(R Z6834 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4409 u60 60) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1148,Z5376,Z1148,Z1148⟩,⟨(R Z2210 u35 35),Z6062,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R Z3021 u60 60),(R (R Z7240 u92 92) u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z5058,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5476,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2395 45),(R Z6398 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3330,Z7620,Z3330,Z3330⟩⟩,⟨⟨Z671,(R (R Z5154 u60 60) u124 124),Z671,Z671⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5606,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨Z2574,Z6660,Z2574,Z2574⟩,Z3663⟩,⟨⟨Z979,Z5267,Z979,Z979⟩,⟨Z1924,(R (R Z5758 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2785,(R Z6873 u64 64),Z2785,Z2785⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4178 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),Z5306,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1976 u104 104),(R (R Z5840 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2833 103),(R Z6990 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u8 Z249 8),Z4519,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5415 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u45 Z2306 45),(R Z6144 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7390,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z498 76),Z5087,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1492 93),Z5520,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6512 u92 92),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3454,(R Z7742 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z807 80),Z5195,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1755,Z5661,Z1755,Z1755⟩,⟨(R (R Z2649 u56 56) u60 60),Z6729,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3738⟩⟩,⟨⟨⟨Z61,(R (R Z4242 u60 60) u124 124),Z61,Z61⟩,⟨(R Z1039 u92 92),Z5328,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z2116 109),Z5974,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4593,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1323,Z5436,Z1323,Z1323⟩,⟨(R u109 Z2328 109),(R Z6232 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3209 u94 94),(R Z7540 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z536 u12 12),Z5108,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6550,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R (R Z7800 u104 104) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z903,Z5215,Z903,Z903⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5706 u60 60) u124 124),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2708 113),Z6803,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4335,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),Z5357,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2180,Z6020,Z2180,Z2180⟩,⟨Z2991,(R Z7125 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4683 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨(R u109 Z2360 109),(R Z6369 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3304 120),(R Z7586 u92 92),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z564,(R (R Z5135 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1583 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3614,(R Z7830 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z934,Z5247,Z934,Z934⟩,⟨(R u99 Z1848 99),Z5736,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2769,Z6842,Z2769,Z2769⟩,Z3843⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4415,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1158 24),Z5383,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u99 Z2230 99),(R Z6074 u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3037,(R Z7269 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z452 65),Z5064,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,(R (R Z5491 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2411 109),Z6412,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3341,(R (R Z7689 u92 92) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z695 u16 16),Z5159,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3674⟩,⟨⟨Z984,Z5276,Z984,Z984⟩,⟨Z1940,(R (R Z5776 u60 60) u124 124),Z1940,Z1940⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6893 u104 104),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z990 24),Z5283,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1950,Z5796,Z1950,Z1950⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6909 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4459 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5389,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2243,Z6084,Z2243,Z2243⟩,⟨Z3044,Z7285,Z3044,Z3044⟩⟩,⟨⟨Z478,Z5071,Z478,Z478⟩,⟨(R (R Z1438 u12 12) u60 60),Z5498,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6428,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3359,(R (R Z7709 u92 92) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5175 u60 60) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1731,(R (R Z5640 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z6688 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4195,Z35,Z35⟩,⟨(R u24 Z1006 24),Z5314,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5854 u60 60) u124 124),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7000 u64 64),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z267,(R (R Z4541 u60 60) u124 124),Z267,Z267⟩,⟨(R u93 Z1286 93),Z5422,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2316 109),Z6180,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3180 u64 64),Z7498,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z503,Z5092,Z503,Z503⟩,⟨(R u93 Z1497 93),Z5530,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),(R Z6524 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3462,(R Z7748 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5202,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u97 97),Z5675,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6740 u104 104),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4251,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,Z5334,Z1065,Z1065⟩,⟨Z2136,Z5992,Z2136,Z2136⟩,⟨Z2952,(R Z7042 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4611 u60 60) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1342,Z5443,Z1342,Z1342⟩,⟨(R u45 Z2333 45),(R Z6268 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3242,(R (R Z7545 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z543 76),Z5116,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1556 29),Z5557,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R Z7806 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z921,Z5224,Z921,Z921⟩,⟨Z1831,Z5715,Z1831,Z1831⟩,⟨Z2731,Z6812,Z2731,Z2731⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4358 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1128,Z5366,Z1128,Z1128⟩,⟨(R Z2186 u108 108),Z6034,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2996 u124 124),(R Z7146 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4706,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1400,Z5464,Z1400,Z1400⟩,⟨(R u109 Z2365 109),Z6378,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R (R Z7605 u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5141,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1594 93),Z5597,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R Z6640 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,(R Z7841 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z959,Z5257,Z959,Z959⟩,⟨(R Z1894 u39 39),(R (R Z5744 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2774 120),(R Z6860 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4123,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z994 24),Z5296,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1968,(R (R Z5804 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6952 u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4501 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5402,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6108,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),(R (R Z7370 u104 104) u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z5077,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1472 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2457 u16 16),Z6444,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3424,(R (R Z7715 u92 92) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5184 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1736,(R (R Z5651 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6718,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4215,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z5318,Z1018,Z1018⟩,⟨(R u8 Z2045 8),(R (R Z5867 u60 60) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7013 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z290,Z4547,Z290,Z290⟩,⟨(R u93 Z1299 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2320 109),(R Z6202 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,(R Z7516 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z512,(R (R Z5099 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1502 29),Z5536,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2500 49),(R Z6540 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3489,(R (R Z7753 u64 64) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5207,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5690 u60 60) u124 124),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u120 Z2667 120),(R Z6747 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4306,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z5339,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2156,(R Z6004 u108 108),Z2156,Z2156⟩,⟨Z2965,(R Z7096 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u103 Z341 103),Z4651,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5448,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2337 45),Z6284,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3261,(R Z7550 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5124 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),Z5571,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6608 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3583,(R Z7815 u104 104),Z3583,Z3583⟩⟩,⟨⟨Z925,Z5234,Z925,Z925⟩,⟨Z1835,Z5720,Z1835,Z1835⟩,⟨Z2751,(R (R Z6831 u92 92) u104 104),Z2751,Z2751⟩,Z3820⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4387,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5372,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2192,Z6050,Z2192,Z2192⟩,⟨Z3011,(R (R Z7157 u64 64) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4730,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1406,Z5472,Z1406,Z1406⟩,⟨(R u45 Z2385 45),Z6386,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3324,(R Z7612 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5146,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1611 24),Z5602,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2556 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨Z969,Z5263,Z969,Z969⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5751 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2778,(R Z6866 u108 108),Z2778,Z2778⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z5302,Z998,Z998⟩,⟨(R Z1973 u104 104),(R (R Z5814 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2830 103),(R (R Z6984 u92 92) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4515,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5409 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u45 Z2299 45),Z6132,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7380 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,Z5083,Z495,Z495⟩,⟨(R u93 Z1489 93),Z5512,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6504 u92 92) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3430,(R Z7725 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z759 80),Z5192,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1751,Z5656,Z1751,Z1751⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6724 u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5324 u60 60) u124 124),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z2084 45),Z5956,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7017 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4579 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1319,Z5432,Z1319,Z1319⟩,⟨(R u109 Z2324 109),Z6212,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u94 94),(R Z7524 u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z530,Z5104,Z530,Z530⟩,⟨(R u29 Z1506 29),Z5541,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R Z6544 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,(R Z7767 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5211,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u99 Z1800 99),(R (R Z5699 u60 60) u124 124),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2682 49),(R Z6798 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4326,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z5349 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2170,Z6012,Z2170,Z2170⟩,⟨Z2982,(R (R Z7120 u92 92) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4663 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1367,Z5454,Z1367,Z1367⟩,⟨(R u109 Z2357 109),(R Z6360 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3294,(R Z7565 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z555,Z5129,Z555,Z555⟩,⟨(R u93 Z1580 93),Z5579,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R Z6616 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,(R Z7821 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z931,(R (R Z5244 u60 60) u124 124),Z931,Z931⟩,⟨(R Z1839 u35 35),Z5732,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u120 Z2763 120),(R (R Z6838 u64 64) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4410 u60 60) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1152 24),(R (R Z5379 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2211 u35 35),Z6064,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3022 u60 60),(R Z7246 u92 92),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z5060,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),(R (R Z5478 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2398 45),(R Z6400 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3331,Z7621,Z3331,Z3331⟩⟩,⟨⟨(R Z692 u16 16),Z5155,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6664,Z2575,Z2575⟩,Z3665⟩,⟨⟨Z980,Z5268,Z980,Z980⟩,⟨Z1931,Z5759,Z1931,Z1931⟩,⟨Z2787,Z6876,Z2787,Z2787⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4179 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),(R (R Z5310 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5844 u60 60) u124 124),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u120 Z2867 120),(R Z6993 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u8 Z260 8),Z4527,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5416 u60 60) u124 124),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u45 Z2312 45),Z6148,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7490 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z499 76),Z5088,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z5521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z6514 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R Z7743 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5196,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1756,Z5662,Z1756,Z1756⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6730 u64 64),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4243 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5329,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2121 109),Z5976,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z7024,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z298,Z4595,Z298,Z298⟩,⟨Z1327,Z5437,Z1327,Z1327⟩,⟨Z2329,Z6244,Z2329,Z2329⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z537 u12 12),Z5109,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1510 29),Z5550,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R (R Z7801 u104 104) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z906,Z5216,Z906,Z906⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5707,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2713 113),(R Z6807 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4343,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),Z5358,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2182,Z6024,Z2182,Z2182⟩,⟨Z2992,(R Z7126 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4687,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1376,Z5459,Z1376,Z1376⟩,⟨(R u109 Z2361 109),(R Z6370 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3305 120),(R (R Z7587 u64 64) u92 92),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5136,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1590 93),Z5586,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3615,(R (R Z7831 u64 64) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z936,Z5249,Z936,Z936⟩,⟨(R u99 Z1854 99),Z5737,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2770,Z6845,Z2770,Z2770⟩,Z3847⟩⟩,⟨⟨⟨Z183,Z4426,Z183,Z183⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨(R u99 Z2232 99),(R Z6076 u108 108),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3038,(R Z7270 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z455,Z5066,Z455,Z455⟩,⟨Z1415,Z5492,Z1415,Z1415⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6418 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3351,(R (R Z7690 u92 92) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z696,Z5160,Z696,Z696⟩,⟨Z1723,(R (R Z5622 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3675⟩,⟨⟨Z985,Z5278,Z985,Z985⟩,⟨Z1943,(R (R Z5780 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u120 Z2815 120),(R Z6894 u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32969 ok32969)
