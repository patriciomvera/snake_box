import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 882780299661443080) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1008905279020490804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 9297933724652820332584) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 138004279394331) (lf 7449927719) (lf 7449927719))) (node (node (lf 13355835527) (lf 3342701) (lf 140747018469390) (lf 13355835527)) (node (lf 130303739076749) (lf 1144026463994478659) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7822230229749414133804) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 891797947900542990) (lf 1957999) (lf 1957999))) (node (node (lf 5435924489) (lf 963856087935901724) (lf 140748628885542) (lf 5435924489)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7527172397661583638574) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421719) (lf 91269867438118) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286299) (lf 1134999476013858856) (lf 17180819544) (lf 1286299)) (node (lf 12953559213) (lf 8264916051025648255006) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 8265060179407863906358) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 138001997561926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3457353) (lf 639588118269378572) (lf 1335431)) (node (lf 31338833174565) (lf 1008906378532012067) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 8264952085320225423400) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353597059760168) (lf 85221278679048) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2885787659) (lf 3277175) (lf 1153030366190682132) (lf 2885787659)) (node (lf 61026049777679) (lf 1135030262339436640) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 7896071249239915102252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 137998641856532) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 774706001822973982) (lf 140750642249784) (lf 12147925139)) (node (lf 135801968320663) (lf 9371765730346996776988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 9298122879135705120814) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 1130538757541249062) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 918828887084392492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 7527082316872943042590) (lf 8523341879) (lf 8523341879)) (node (lf 17248821469) (lf 7822338327135587500096) (lf 17248821469) (lf 17248821469)) (node (lf 3277079) (lf 138004547862608) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 1153029266142167052) (lf 2483200005)) (node (lf 7046897705) (lf 954868679756505152) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852101) (lf 7896107275837910876200) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638012073) (lf 698140415009931276) (lf 15638012073) (lf 15638012073))) (node (node (lf 95118293049483) (lf 3441023) (lf 140747555340310) (lf 95118293049483)) (node (lf 532527) (lf 7526983236581629083676) (lf 532527) (lf 532527)) (node (lf 53331750395977) (lf 9298113870836938735660) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1130511268676403222) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 918823944785068062) (lf 1153030369411907652) (lf 30238650327059)) (node (lf 1007677) (lf 8265060165114212745244) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 8265006135112823734324) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 138004547862584) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 819750800632234030) (lf 352291) (lf 352291)) (node (lf 4362592313) (lf 8265006123018195828766) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 7896125307828606435400) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 17181925464) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 7231862345302922264590) (lf 1006706695)) (node (lf 11745468587) (lf 963880277192015907) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1130531059214909452) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154370575) (lf 810733698323603484) (lf 1153029267752779812) (lf 3154370575)) (node (lf 31339638579221) (lf 6715389547731715719196) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 9371756733043346669614) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975162423) (lf 1130512369127571492) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14429642887) (lf 810740302842593320) (lf 140750776565830) (lf 14429642887)) (node (lf 1400987) (lf 7084306415907579953182) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 9372080995515052818484) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 138001863344196) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 1008901980485607470) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 9371900839435329765406) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 8265105227498765598796) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 1152998479547695112) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 891787498916200456) (lf 155655)) (node (lf 96218610196615) (lf 1144013272338382900) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 7084333443002902364200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 698139315229851656) (lf 16040927463) (lf 16040927463))) (node (node (lf 7305658333200028598407) (lf 3260783) (lf 6051207677487115059220) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 1008922871206674499) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 9371756731943835041836) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182190) (lf 85221681332238) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1204243) (lf 1008892084880957468) (lf 1153029267886997542) (lf 1204243)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 9298059828740921819182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372058511608756486326) (lf 891803996086911014) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 6715398556030482104350) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 9371900852629469298742) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 1130533262130511942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3375437) (lf 6051198665889813790732) (lf 1597579)) (node (lf 2751782921) (lf 1135007172595253302) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 7896026211044618059816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353596925313064) (lf 1062934733338279944) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5033517067) (lf 3187075) (lf 7231862349700968775702) (lf 5033517067)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 7527172396562072010796) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 85222083985428) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537312389) (lf 783713201077731358) (lf 5906235448) (lf 10537312389)) (node (lf 1107986125593821334) (lf 7896071240443822080028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 9372080992216517935150) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329366077) (lf 107756703383579) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966579343) (lf 963877534184423468) (lf 14966579343) (lf 14966579343)) (node (lf 12953575607) (lf 9371756724247253647390) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 9371864829330008408128) (lf 827459) (lf 827459)) (node (lf 3391773) (lf 138005219033168) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1044912086343876620) (lf 9463472261)) (node (lf 128104447402121) (lf 1008911880586788928) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 7822338313941447966760) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 1130494775330652172) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479093893) (lf 711654507528044572) (lf 747687703466000420) (lf 112710479093893)) (node (lf 532521) (lf 9297870667660967264284) (lf 532521) (lf 532521)) (node (lf 1728595) (lf 9371909854331165917228) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 1130531059885998102) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256632915856606773254) (lf 954849988058832926) (lf 1071964470836330564) (lf 10256632915856606773254)) (node (lf 1564861) (lf 9298113862040845713436) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7822320306140008218676) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 138005219033144) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400995) (lf 878307492130979886) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 7822320294045380313118) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 7896161336625625464904) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 138004279492712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3260771) (lf 8560027918612425900046) (lf 1543626759)) (node (lf 15772016811) (lf 1135017065582231619) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 7084333445201925619756) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726061) (lf 1130534357749841932) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911367) (lf 819740898585133084) (lf 8707755005684329529380) (lf 96217938911367)) (node (lf 64325255864357) (lf 7822194192156302082076) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544182333624451366932) (lf 7822239238048180518958) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13798732086116386258998) (lf 137999715860516) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782145171) (lf 878301994170105896) (lf 1153051260267364422) (lf 118209782145171)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 7896071254737473241142) (lf 14832738461) (lf 14832738461)) (node (lf 17249050817) (lf 1130533261996294212) (lf 17249050817) (lf 17249050817))) (node (node (lf 99517413499013) (lf 1144009973803499566) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 9298167906335885885470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 9371954907919625748556) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 8559928836122088685576) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1044909887320621064) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 864791194952532022) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 7895990182247599030312) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 1130494775062216712) (lf 16577847527) (lf 16577847527))) (node (node (lf 11342520455) (lf 3482023) (lf 738671708118220820) (lf 11342520455)) (node (lf 3154468903) (lf 1144030862041055299) (lf 3154468903) (lf 3154468903)) (node (lf 12249124497688531337228) (lf 7822239236948668891180) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 1130533258372415502) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 1144003926019784732) (lf 91265371340838) (lf 14161191059)) (node (lf 65424633159703) (lf 9297969746852769595420) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 8265060175009817395246) (lf 135804116164807) (lf 135804116164807)) (node (lf 2097398) (lf 91269867700262) (lf 2097398) (lf 2097398))) (node (node (lf 10478020865789331144716) (lf 819749701120606252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 7822203200455068467230) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 9371954895824997842998) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 140750776483867) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3391829) (lf 738667310071709708) (lf 1089541)) (node (lf 57727112241161) (lf 900825483422752832) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 7527136365566029725736) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 137997837041672) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3416479) (lf 8560027923010472411158) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1144052856904466556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 9298059827641410191404) (lf 16040648847) (lf 16040648847)) (node (lf 17248919785) (lf 137998642348052) (lf 17248919785) (lf 17248919785))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 17180590136) (lf 14295408773)) (node (lf 31339772813353) (lf 7527172387765978988572) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549287205854937160) (lf 7896026217641687826484) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1153060609606910172) (lf 138001997414456) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1581215) (lf 1135001675037114412) (lf 1581215) (lf 1581215)) (node (lf 12819292335) (lf 7822239229252087496734) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 9371900858127027437632) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 127553751547992) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 140746884317196) (lf 10000375941)) (node (lf 1044928033423917192) (lf 1135012667535679552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 9371864816135868874792) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1130511268005314572) (lf 16040943819) (lf 16040943819))) (node (node (lf 918820095354028164) (lf 878294296783290396) (lf 90165322645540) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 7379454319987958022172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 6715425586424339398702) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101522781798484) (lf 1130538756467507222) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256777044239291965446) (lf 1134996726899245086) (lf 1071964470836396100) (lf 10256777044239291965446)) (node (lf 2056381) (lf 9371909845535072895004) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9371846808334429126708) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 891820483057057819) (lf 17249067261) (lf 17249067261))) (node (node (lf 29140078338053) (lf 918841538044854318) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 9371846796239801221150) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 8265105225299742343240) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 1130534364192292972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 140747018272782) (lf 4764917767)) (node (lf 59926403964965) (lf 954875276826345507) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 7895990184446622285868) (lf 7181279307) (lf 7181279307)) (node (lf 15906676909) (lf 1130485979371716622) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 878307490923020316) (lf 1062939679261327396) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 9371720694350722990108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 9371765740242601426990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 1130533259848810532) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 900812289283219496) (lf 130849266401360) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 6420241643651337650206) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 7527172402059630149686) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 1130538759554515012) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113757855906) (lf 864790095440904244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747322053) (lf 6641602578033813061672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062977070777794724) (lf 9371909876321398472788) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3309881) (lf 738665111585325064) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 5460875833932270125068) (lf 1335429)) (node (lf 8486322021408760414342) (lf 918834390481076278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052551) (lf 6715425583125804515368) (lf 14430052551) (lf 14430052551)) (node (lf 16577781927) (lf 891797947497889800) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 3162487) (lf 7305793440084505690132) (lf 110512261111941)) (node (lf 3154436111) (lf 1135024762163740739) (lf 3154436111) (lf 3154436111)) (node (lf 130305886822541) (lf 9371765739143089799212) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 1130493676355878932) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 756691603313459230) (lf 891820483057057848) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 7527091322972686172188) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 8265096203806836424750) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1062940781927301158) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 878307491996762156) (lf 14832345229) (lf 14832345229)) (node (lf 4362592287) (lf 9371729702649489375262) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818520) (lf 7896107289032050409536) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326229) (lf 16845045840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 747674509326467084) (lf 4630585349)) (node (lf 31338833158153) (lf 918839882200670272) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 9298023796645367906344) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241449) (lf 698136016963354636) (lf 15638241449) (lf 15638241449))) (node (node (lf 3020136461) (lf 3539325) (lf 882787995705966614) (lf 3020136461)) (node (lf 4362461229) (lf 6641539521041959993372) (lf 4362461229) (lf 4362461229)) (node (lf 130855441318030) (lf 8265060173910305767468) (lf 130855441318030) (lf 130855441318030)) (node (lf 17181819116) (lf 747682760361295894) (lf 17181819116) (lf 17181819116))) (node (node (lf 117110136348821) (lf 864777994370547742) (lf 891820483728162884) (lf 117110136348821)) (node (lf 1405154423445291048) (lf 9298059818845317169180) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12765696389844098957338) (lf 7379562419573154644020) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1139548160517701820) (lf 16845045816) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1843393) (lf 1144008871808360492) (lf 1843393) (lf 1843393)) (node (lf 17114325167) (lf 7379562407478526738462) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 16845275224) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 675618015336906766) (lf 13221666949)) (node (lf 1400875) (lf 1144021520621748288) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 8265105207707556298792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792478797) (lf 137998105182220) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828892453707908) (lf 783712100156727324) (lf 7305793448880598712356) (lf 918828892453707908)) (node (lf 12282388627) (lf 9297915703657241051164) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 7822230230848925761582) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 137999715598372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671546503) (lf 1144001175226966046) (lf 108857557385286) (lf 10671546503)) (node (lf 2056383) (lf 6346436652957855711262) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 8265105214304626065460) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 138001863278660) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274414891845003001860) (lf 963865983540813870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 9298077834343338311710) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 9371954905720602493000) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 140753998143606) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 8560181040999756775438) (lf 11208302727)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 6715425585324827770924) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 85221681070094) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122889) (lf 954848888546943004) (lf 140748494864420) (lf 122889)) (node (lf 103366241173652) (lf 7379481341585722294300) (lf 103366241173652) (lf 103366241173652)) (node (lf 120960574849172) (lf 7896071250339426730030) (lf 120960574849172) (lf 120960574849172)) (node (lf 17114783927) (lf 140748494503963) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220745) (lf 963877533915988008) (lf 140753058463824) (lf 1220745)) (node (lf 4094009373) (lf 7379472335485979164702) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 9298059833138968330294) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 108857020432411) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 900827139937992756) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7527046293573482151976) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 9372081014206750490710) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 1044909887320424456) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 8560172030501967134728) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1008913530995081268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 9371720700947792756776) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 698134917183275016) (lf 7986798663) (lf 7986798663))) (node (node (lf 11208417415) (lf 3162479) (lf 1044913185855569934) (lf 11208417415)) (node (lf 846771849111306380) (lf 1144026468625399884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 7896017206044386557996) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 1130512367651176462) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 663565) (lf 963856087936163868) (lf 7305793449980110340134) (lf 663565)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 7822320302841473335342) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323415) (lf 137999849816102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302683) (lf 1144006675268616232) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 9297933719155262193694) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 9298077847537477845046) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 1044943975603830854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3162443) (lf 639588118806249484) (lf 1597575)) (node (lf 22542605918217) (lf 1008906383028650038) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 9371756729744811786280) (lf 15503909063) (lf 15503909063)) (node (lf 13282128667113555558440) (lf 137997836812296) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5033271307) (lf 3309943) (lf 140747421188116) (lf 5033271307)) (node (lf 96218744414351) (lf 1135030259721961539) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 8265006130714777223212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1130511268542185492) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 878296495940796446) (lf 108857020432440) (lf 14295408787)) (node (lf 855784546461073558) (lf 7379562406379015110684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108007568553853078) (lf 9371909855430677545006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 140748628738075) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 918841537910636588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7822230222052832739358) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 7896125303430559924288) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293463) (lf 130852286480464) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 891789697402585100) (lf 4630683653)) (node (lf 7046766601) (lf 963875879145439267) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874309) (lf 8265042157312772997160) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 738675560435449868) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093899) (lf 3506559) (lf 140747555405846) (lf 112710479093899)) (node (lf 4362444841) (lf 7822131141761518780444) (lf 4362444841) (lf 4362444841)) (node (lf 5436448841) (lf 9371900847131911159852) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1130512368188047382) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 918821190502998046) (lf 107758045757508) (lf 47830836371475)) (node (lf 516123) (lf 9298077833243826683932) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 9298023803242437673012) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 130852286480440) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 864786790262095907) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 9298023791147809767454) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 8265060189303468556360) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 1062977065811017832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 7305649321597894688782) (lf 1543577607)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 127556839325892) (lf 9372080988917983051816) (lf 127556839325892) (lf 127556839325892)) (node (lf 13429720636300764741676) (lf 1062934733606715404) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938911371) (lf 810733699330375708) (lf 891802891542118436) (lf 96217938911371)) (node (lf 64325255864371) (lf 7084324429206577840156) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 7084369475098456277038) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975031351) (lf 90170356006948) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429905047) (lf 878300894658461736) (lf 1044943972181147718) (lf 14429905047)) (node (lf 2056363) (lf 7379454321087469649950) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 7379562420672666271798) (lf 16980353237) (lf 16980353237)) (node (lf 17249050849) (lf 1044942876092203076) (lf 17249050849) (lf 17249050849))) (node (node (lf 99517145063557) (lf 1135002774548742190) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128261) (lf 8265105202209998159902) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 9298122895628379537484) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 7231763262812585050120) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 8560181037701221892104) (lf 548871)) (node (lf 127005338443943) (lf 1144013269854871604) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 7379481348182792060968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 738675560167014408) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 3285391) (lf 6125057704176870785044) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1008922877850550356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12248998395249496195084) (lf 7084369473998944649260) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718443) (lf 137998239465486) (lf 17114718443) (lf 17114718443))) (node (node (lf 1543675923) (lf 1008913529384468508) (lf 891803991053746214) (lf 1543675923)) (node (lf 65424767508519) (lf 7379508363183486566428) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 9371846805035894243374) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001705) (lf 1130512369261789222) (lf 17249001705) (lf 17249001705))) (node (node (lf 1279038238836817932) (lf 878297596391964716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980091061) (lf 7084333437505344225310) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 8265105215404137693238) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3457357) (lf 666609716033650700) (lf 1335443)) (node (lf 7046766631) (lf 1135007169977540662) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 8264961092519480180776) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 1130533257969762312) (lf 1908967) (lf 1908967))) (node (node (lf 9597722763) (lf 3219847) (lf 7305649325995941199894) (lf 9597722763)) (node (lf 855780147877691534) (lf 1144037463741677664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040681615) (lf 7822320301741961707564) (lf 16040681615) (lf 16040681615)) (node (lf 16040960233) (lf 137998642118676) (lf 16040960233) (lf 16040960233))) (node (node (lf 12147990677) (lf 878297595452440606) (lf 127550328799288) (lf 12147990677)) (node (lf 1107989974220062870) (lf 8265006121918684200988) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348809) (lf 7084369478396991160372) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 107762541953080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140077751713934) (lf 1008900885470511148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 7084369466302363254814) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 7896161332227578953792) (lf 827427) (lf 827427)) (node (lf 3440925) (lf 17180524571) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 1062926485121794060) (lf 10000343173)) (node (lf 128104447385737) (lf 1008911876090257472) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7896125290236420390952) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 85221546852364) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552835717) (lf 878288799225069596) (lf 747687704002871332) (lf 112711552835717)) (node (lf 1369129474180087848) (lf 9371657643955939688476) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839167571) (lf 9298167914032467279916) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 1130533258909286422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777031044682629126) (lf 963857187447791646) (lf 140750642348100) (lf 10256777031044682629126)) (node (lf 1548467) (lf 9371900838335818137628) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7896107282434980642868) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 17181139000) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466531) (lf 900827139535339566) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 7896107270340352737310) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 8265096218100487585864) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1130538761970434152) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 8781388847497343172622) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 1135017070347386952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839325832) (lf 7379481350381815316524) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307900154029) (lf 137998105477132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480967) (lf 878301993364799516) (lf 1153030367264423972) (lf 10671480967)) (node (lf 64325255864341) (lf 7895981168451274506268) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 7896026214343152943150) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 1044925283906158628) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615985488007) (lf 864783498371137576) (lf 140750776860742) (lf 100615985488007)) (node (lf 4362575925) (lf 8264898036627138740254) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 8265006136212335362102) (lf 16980353181) (lf 16980353181)) (node (lf 2105569) (lf 1071964473856475204) (lf 2105569) (lf 2105569))) (node (node (lf 125906229502117) (lf 1144009971319988270) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9371954882630858309662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 9372081008709192351820) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 1152999579059339272) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 140746615816200) (lf 1106053)) (node (lf 6715398561535624495238) (lf 864791188510081078) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 8264925063722461151272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 137997836550152) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004103) (lf 3195253) (lf 738671708655091732) (lf 13490004103)) (node (lf 3154468879) (lf 1144030866671910996) (lf 3154468879) (lf 3154468879)) (node (lf 112713566560397) (lf 7896026213243641315372) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 137998239694862) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 140748629082150) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 9371756723147742019612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 9298077843139431333934) (lf 118211661586583) (lf 118211661586583)) (node (lf 2015464) (lf 137999850078246) (lf 2015464) (lf 2015464))) (node (node (lf 10537312397) (lf 864785690750451747) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 7895990176750040891422) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 9372080996614564446262) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457297) (lf 140750776918086) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3424597) (lf 738667310608580620) (lf 872488965)) (node (lf 3825541157) (lf 900827140743299136) (lf 3825541157) (lf 3825541157)) (node (lf 40136939708425) (lf 7822284270745919422504) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 1130538755527983112) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 8707601875600417259542) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 6198817663272125448220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845455) (lf 9371846803936382615596) (lf 16040845455) (lf 16040845455)) (node (lf 140753462198504) (lf 1130538756333289492) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14295670933) (lf 819741998096760862) (lf 140753326932024) (lf 14295670933)) (node (lf 35737953558569) (lf 7822320292945868685340) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549291054346977352) (lf 8264961099116549947444) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1153060609606910140) (lf 10402529336) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1843359) (lf 1135001672419401772) (lf 1843359) (lf 1843359)) (node (lf 12819292319) (lf 8264961087021922041886) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 8265105220901695832128) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 138004279394392) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 6051198666989325418510) (lf 11074117765)) (node (lf 1044928033423917192) (lf 1135014321366990912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 7896161319033439420456) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 891797947766325260) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 774708756574732316) (lf 90165859516452) (lf 918828891447050372)) (node (lf 12282405043) (lf 7527028272577902870556) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 7084360467899201519662) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 140754333909014) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671546515) (lf 1134993975838007326) (lf 140750642413636) (lf 10671546515)) (node (lf 1564851) (lf 9298167905236374257692) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 8265060178308352278580) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 891820488761327684) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528894275589) (lf 954858784151683107) (lf 55528894275589) (lf 55528894275589)) (node (lf 680003) (lf 7822338308443889827870) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 9298122893429356281928) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 138004547928172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 882783597659455502) (lf 4765048839)) (node (lf 3020201997) (lf 954875282128011340) (lf 3020201997) (lf 3020201997)) (node (lf 5167996939) (lf 8264925065921484406828) (lf 5167996939) (lf 5167996939)) (node (lf 16980484301) (lf 738668406630473742) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739465) (lf 900805692213452828) (lf 1071946878650286116) (lf 1006739465)) (node (lf 93091568025196665124454420) (lf 6641611578635998052380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120960574963860) (lf 7379562416274619760686) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577880247) (lf 1071946881670430756) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237141) (lf 900827139132686376) (lf 7785349200) (lf 1237141)) (node (lf 4094074925) (lf 6641602572536254922782) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 7822320307239519846454) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 140750642249755) (lf 3219847) (lf 3219847))) (node (node (lf 8412490009117514285188) (lf 864790088998453300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 6715389554328785485864) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 9372081013107238862932) (lf 1892455) (lf 1892455)) (node (lf 3326265) (lf 747672308692598792) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 6051171644292049518604) (lf 1597573)) (node (lf 8486322024707295297670) (lf 954863187500105782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 7084360464600666636328) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490266249) (lf 3211639) (lf 882786896194338836) (lf 13490266249)) (node (lf 7449468967) (lf 1135024766928781398) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097464516) (lf 7379562415175108132908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958063) (lf 747682760227078164) (lf 1958063) (lf 1958063))) (node (node (lf 10182981046450943836164) (lf 878294296917508126) (lf 107757508788280) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 7822239228152575868956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 9298113871936450363438) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 1130533259983028262) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 900827139401121836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 6715425577628246376478) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818512) (lf 8265042170506912530496) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 127553751547984) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 76971183112204) (lf 1409392645)) (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 9371810772940340330536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908937) (lf 698139315498287116) (lf 1908937) (lf 1908937))) (node (node (lf 5167620109) (lf 3359103) (lf 891795195497594902) (lf 5167620109)) (node (lf 385069) (lf 6715326497336932417564) (lf 385069) (lf 385069)) (node (lf 130856783528078) (lf 9298077842039919706156) (lf 130856783528078) (lf 130856783528078)) (node (lf 17181819112) (lf 1130494776001740822) (lf 17181819112) (lf 17181819112))) (node (node (lf 117110136283269) (lf 878307491057238046) (lf 891820484265033796) (lf 117110136283269)) (node (lf 1405158271937331240) (lf 9371846795140289593372) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1827037) (lf 7527136372163099492404) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 127553751547960) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123158188507292) (lf 1144021519279570988) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325151) (lf 7527136360068471586846) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 9371954901322555981888) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 138005219033176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 9076473702282449567758) (lf 13221798021)) (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9298122875837170237480) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 85221547114508) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171471) (lf 783715955829489692) (lf 882795692287361060) (lf 1171471)) (node (lf 16308953267) (lf 9371702679952213475356) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 7896017207143898185774) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 882795697320525860) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12282224791) (lf 1144021518340046878) (lf 1044943972181082182) (lf 12282224791)) (node (lf 1466539) (lf 6420223629252828135454) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 9298122882434240004148) (lf 15101305037) (lf 15101305037)) (node (lf 17249067201) (lf 107758045659163) (lf 17249067201) (lf 17249067201))) (node (node (lf 88255274414894044026257412) (lf 963877534318641198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9371864810638310735902) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9372081006510169096264) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 140754334695542) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 1153030365788028942) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 1008918479804039244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 7084360466799689891884) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 137998239203342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435940873) (lf 954852741669879836) (lf 1044925280483475492) (lf 5435940873)) (node (lf 99517749035156) (lf 7527055294175667142684) (lf 99517749035156) (lf 99517749035156)) (node (lf 1761367) (lf 8265006131814288850990) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 140748495478820) (lf 16577781975) (lf 16577781975))) (node (node (lf 10067542152) (lf 1008898686447255592) (lf 17180819536) (lf 10067542152)) (node (lf 8389107757) (lf 7527046288075924013086) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 9371846809433940754486) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 108862053679174) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 918833285130903604) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907571875973) (lf 7822194198753371848744) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 9372081019704308629600) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 140746615619592) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 1153029265873731592) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1135006073083625524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 6641611585233067819048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1130480481410842632) (lf 7986798631) (lf 7986798631))) (node (node (lf 13355901063) (lf 3211631) (lf 140747018534926) (lf 13355901063)) (node (lf 1062952877763674276) (lf 963886879429279828) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 8264952087519248678956) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 85221681266702) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 663561) (lf 963877533110681628) (lf 882796791798988838) (lf 663561)) (node (lf 31339772796951) (lf 9371729701549977747484) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 7896107279136445759534) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 882796796832153638) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 1144006672785104936) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9371720695450234617886) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 9371864823832450269238) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 1130531063107223622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3244363) (lf 8559928838321111941132) (lf 1204363)) (node (lf 57727112241189) (lf 1008906378532118582) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 7084369471799921393704) (lf 14430036103) (lf 14430036103)) (node (lf 13282128667113555558440) (lf 1044920334828765192) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 3342711) (lf 6125057705276382412822) (lf 2885804043)) (node (lf 131403384971407) (lf 1135030264486920288) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097415308) (lf 9298023798844391161900) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 85222083919892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 783713199668355102) (lf 108857557303352) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 7527136358968959959068) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 9298167915131978907694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 140748629434406) (lf 2056427) (lf 2056427))) (node (node (lf 10671546511) (lf 954857689941966892) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 8264952079822667284510) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 8265060184905422045248) (lf 843877) (lf 843877)) (node (lf 3326231) (lf 138004682096720) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3293529) (lf 1153030365653811212) (lf 4630814725)) (node (lf 92919941079177) (lf 963875884313002048) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120437257) (lf 9298059825442386935848) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1130493675819008012) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 3539327) (lf 747687701855387684) (lf 112711552835723)) (node (lf 368681) (lf 7895918118056491204636) (lf 368681) (lf 368681)) (node (lf 6510223437) (lf 8265105209906579554348) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 137998776270870) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371463) (lf 918841536971112478) (lf 1044942872669454404) (lf 47830836371463)) (node (lf 1007679) (lf 9371864809538799108124) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 9371810779537410097204) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 138004682096696) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351843) (lf 864786796906020910) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 9371810767442782191646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 9298077857433082495048) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1130533264412213352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 738668409583337486) (lf 2617319431)) (node (lf 15772000427) (lf 1008916274136809539) (lf 15772000427) (lf 15772000427)) (node (lf 110514207752328) (lf 6641611587432091074604) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484331) (lf 1130533258238197772) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671480971) (lf 878300893853155356) (lf 891802892078989348) (lf 10671480971)) (node (lf 64324987412517) (lf 7379472334386467536924) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 7379517380278345973806) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 90168208523300) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985488019) (lf 819747502097350696) (lf 1071965570348023878) (lf 100615985488019)) (node (lf 2056347) (lf 7527028273677414498334) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 7527136373262611120182) (lf 14832803997) (lf 14832803997)) (node (lf 17249050817) (lf 1130531062973005892) (lf 17249050817) (lf 17249050817))) (node (node (lf 125906229469349) (lf 1135002771931029550) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505150469) (lf 9298122870339612098590) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906709733) (lf 9371909871923351961676) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 639585919246123016) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 1153030365385375752) (lf 286739)) (node (lf 100616656707719) (lf 1144021519816441908) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 7527055300772736909352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1130493675550572552) (lf 15638257863) (lf 15638257863))) (node (node (lf 4899282953) (lf 3309935) (lf 738671706507608084) (lf 4899282953)) (node (lf 1062952877763625100) (lf 1135023662652096579) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124497688531386380) (lf 7379517379178834346028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958123) (lf 1130531059349127182) (lf 1958123) (lf 1958123))) (node (node (lf 3422724115) (lf 1134992876326379548) (lf 891803991590617126) (lf 3422724115)) (node (lf 65424767508503) (lf 7527082315773431414812) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 7822338317239982850094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181884648) (lf 91269867634726) (lf 17181884648) (lf 17181884648))) (node (node (lf 1279055281468424212) (lf 810742501865848876) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12684992669) (lf 7379481342685233922078) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 9298122883533751631926) (lf 1826975) (lf 1826975)) (node (lf 3260681) (lf 138001997791302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3490125) (lf 675616915288408076) (lf 1597587)) (node (lf 31338833174537) (lf 1144014371850010678) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 9371765736944066543656) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 1071941932593037320) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3375485) (lf 738672807629848598) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1144052854756982908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040845511) (lf 7896107278036934131756) (lf 16040845511) (lf 16040845511)) (node (lf 17248936173) (lf 1130531059751780372) (lf 17248936173) (lf 17248936173))) (node (node (lf 14295474325) (lf 810737553727979550) (lf 17180524600) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9298023790048298139676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 7379517383576880857140) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065756220) (lf 138001863180344) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1302685) (lf 1008900880973979692) (lf 1302685) (lf 1302685)) (node (lf 12953575583) (lf 7379517371482252951582) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 8265096213702441074752) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 17181139024) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 76973599227916) (lf 11074084997)) (node (lf 92919873962120) (lf 1008913531800387648) (lf 92919873962120) (lf 92919873962120)) (node (lf 57730333810761) (lf 8265060171711282511912) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960491) (lf 137998104985612) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552966797) (lf 756694358065217564) (lf 8560036937906308562980) (lf 112711552966797)) (node (lf 1466419) (lf 6346436651858344083484) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 9371954890327439704108) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 1130534358420930582) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10256777044239291965458) (lf 1008895937332641822) (lf 1044942872669519940) (lf 10256777044239291965458)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8265042163909842763828) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 17180876856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 918829992434565166) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8265042151815214858270) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 9298113886230101524552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 140754334580840) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 9076536752677232869390) (lf 4764852231)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 127556839309448) (lf 7527055302971760164908) (lf 127556839309448) (lf 127556839309448)) (node (lf 16980484325) (lf 698139315632504846) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 90165859713060) (lf 11745222791)) (node (lf 64324987297813) (lf 8264916049926136627228) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8264961095818015064110) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086115580952630) (lf 1130531060825522212) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118208171532423) (lf 878307491728326696) (lf 127550328864848) (lf 118208171532423)) (node (lf 4362575917) (lf 9297915704756752678942) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 9298023804341949300790) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2105537) (lf 1130534361507938372) (lf 2105537) (lf 2105537))) (node (node (lf 125905692565637) (lf 1144021519413788718) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 9372080983420424912926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 8265105231896812109908) (lf 15906676901) (lf 15906676901)) (node (lf 3211577) (lf 738665109437841416) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1044909887320686600) (lf 1138821)) (node (lf 8486322024707362447522) (lf 900819991971561526) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 9297942731852075089960) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 882790748243132424) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 3277173) (lf 8560027921910960783380) (lf 11342520453)) (node (lf 7449468971) (lf 1008923970718318659) (lf 7449468971) (lf 7449468971)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 140754333843470) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1044926379995103270) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7084369465202851627036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 9371864819434403758126) (lf 135804116164759) (lf 135804116164759)) (node (lf 17181884648) (lf 1044926383417786406) (lf 17181884648) (lf 17181884648))) (node (node (lf 14832345237) (lf 864785697394393132) (lf 14832345237) (lf 14832345237)) (node (lf 4362592311) (lf 8264925058224903012382) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 7527172407557188288576) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 140754334302278) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 8560027917512914272268) (lf 1409359877)) (node (lf 2751766537) (lf 918839882200645667) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852103) (lf 7896071247040891846696) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908965) (lf 140747891343368) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 3473789) (lf 140747555143702) (lf 1155085)) (node (lf 8781505959233624260750) (lf 6346391615862070296604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783528134) (lf 7822338316140471222316) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753462198504) (lf 140754333892628) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 99516339626117) (lf 878301993499017246) (lf 140753461166136) (lf 99516339626117)) (node (lf 35737953542185) (lf 7896107269240841109532) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549291054346960968) (lf 9297978767246163886132) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1153060609606779068) (lf 16844980280) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1581213) (lf 1135014320024813612) (lf 1581213) (lf 1581213)) (node (lf 17114325175) (lf 9297978755151535980574) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 9298122889031309770816) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 138004547862616) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 6051207674188580175886) (lf 13221601413)) (node (lf 127554691580040) (lf 1144019869408149568) (lf 127554691580040) (lf 127554691580040)) (node (lf 99135754527527676485877828) (lf 9298113868637915480104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 1130512367516958732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707914) (lf 774704902311346204) (lf 1044925280483213348) (lf 918828892453707914)) (node (lf 12148170899) (lf 7895963154052764991516) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7379508373079091216430) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 747687708499165220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 1135014319085289502) (lf 1153049061109858372) (lf 12282159251)) (node (lf 1564843) (lf 9371954881531346681884) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 9298077846437966217268) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 1130512371275055172) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414894044227608610) (lf 954858789453594670) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 7896125284738862252062) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9371909869724328706120) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 1130538762373087342) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 891790796914212878) (lf 9597689991)) (node (lf 7315234853) (lf 954875276826345539) (lf 7315234853) (lf 7315234853)) (node (lf 12175328511995280900106) (lf 9297942734051098345516) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16980484269) (lf 738668412469018638) (lf 16980484269) (lf 16980484269))) (node (node (lf 122893) (lf 900827138327379996) (lf 90167738761252) (lf 122893)) (node (lf 846776247694688404) (lf 6715398554930970476572) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 117112082825364) (lf 7527136368864564609070) (lf 117112082825364) (lf 117112082825364)) (node (lf 17114783975) (lf 137999716089892) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659209) (lf 918841537642201128) (lf 135247849783376) (lf 10134659209)) (node (lf 4094074909) (lf 6715389548831227346974) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 7896107283534492270646) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 140750642700356) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 900818892459933748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 7084324435803647606824) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 9298167937122211463254) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 747672310840082440) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 639588116658765836) (lf 1138823)) (node (lf 1384489) (lf 954863182198366262) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 7379508369780556333096) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 85221278613512) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 3228023) (lf 1153029266679037972) (lf 900812293645844612)) (node (lf 7449468943) (lf 1144031961552699459) (lf 7449468943) (lf 7449468943)) (node (lf 990904631520952460) (lf 7527136367765052981292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 1130494775867523092) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981059645083369476) (lf 774706000279396382) (lf 107758045659192) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 8264961085922410414108) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 9371900848231422787630) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 1130534359494672422) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 918828887084204067) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7084360459103108497438) (lf 4228309039) (lf 4228309039)) (node (lf 193520556769360) (lf 9298059838636526469184) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 138004279394384) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 140746884055052) (lf 2483134469)) (node (lf 57727112224777) (lf 954868679756480547) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 7527172394363048755240) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908905) (lf 666609718919331852) (lf 1908905) (lf 1908905))) (node (node (lf 5167751181) (lf 3383707) (lf 1153030366324899862) (lf 5167751181)) (node (lf 4362461225) (lf 7084261378811794538524) (lf 4362461225) (lf 4362461225)) (node (lf 130856783495310) (lf 9371864818334892130348) (lf 130856783495310) (lf 130856783495310)) (node (lf 17181802728) (lf 85222217941014) (lf 17181802728) (lf 17181802728))) (node (node (lf 7822230220957683957892) (lf 900806791725080606) (lf 8560181070686570725444) (lf 7822230220957683957892)) (node (lf 516157) (lf 7822338307344378200092) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 7822284277342989189172) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 138004279394360) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 303139) (lf 810743593928343587) (lf 303139) (lf 303139)) (node (lf 9371810785588483047582) (lf 7822284265248361283614) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 17181139032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 6125057700878335901710) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 918844288233209928) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 9371909852132142661672) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429645) (lf 137998105247756) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2080497675) (lf 783712101566103580) (lf 882795692824231972) (lf 2080497675)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 8264952088618760306734) (lf 48933972369429) (lf 48933972369429)) (node (lf 65428660084791) (lf 1130511269615927332) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14429708439) (lf 774711505823563816) (lf 1062958370958999622) (lf 14429708439)) (node (lf 1466523) (lf 6641584558137745408030) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 9371909858729212428340) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 107762542116932) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413531813) (lf 1008901980485435427) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 8265096195010743402526) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 8265096220299510841420) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 5239505895649074839560) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 78071231807502) (lf 10134610055)) (node (lf 95119232770189) (lf 1135019264605519939) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 7379508371979579588652) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 882790748645785614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 663567) (lf 954848888547205148) (lf 140748494929956) (lf 663567)) (node (lf 846776247694688404) (lf 7822203199355556839452) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426915254355) (lf 9298023799943902789678) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 140748495216676) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 1008898681950724136) (lf 140753058463832) (lf 237595)) (node (lf 8389107741) (lf 7822194193255813709854) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 7822338321638029361206) (lf 15101321431) (lf 15101321431)) (node (lf 3391749) (lf 138001997496390) (lf 3391749) (lf 3391749))) (node (node (lf 88858040197222780681601030) (lf 963877534721294388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 7895981175048344272936) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 137999715434523) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 891787498379329544) (lf 548869)) (node (lf 100617059377319) (lf 1135006070465912884) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 6715398561528040243240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 698136016694919176) (lf 6912794663) (lf 6912794663))) (node (node (lf 13356032135) (lf 3244399) (lf 1153052356020912142) (lf 13356032135)) (node (lf 1062944631225090188) (lf 963886881576763476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 137998239399950) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1225023080049508360) (lf 1008895937198424092) (lf 882796792335859750) (lf 1225023080049508360)) (node (lf 34638441930775) (lf 6715425576528734748700) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 1130511269750145062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269899) (lf 1144021519011135528) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 6641611579735509680158) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 8265096208204882935862) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 1062958374113345606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3293515) (lf 1152999579327774732) (lf 1335435)) (node (lf 3825541159) (lf 1008913531129298998) (lf 3825541159) (lf 3825541159)) (node (lf 15503777927) (lf 7379517376979811090472) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059530792) (lf 1130531058946473992) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5033287691) (lf 3449251) (lf 738672806019235862) (lf 5033287691)) (node (lf 105015105872015) (lf 1144037461594194016) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 9371810775139363586092) (lf 16040681671) (lf 16040681671)) (node (lf 16040911023) (lf 137998642053140) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 783715955963707422) (lf 140750776483896) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 7822284264148849655836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 9371954891426951331886) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 140754334040102) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 954870334929666092) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 9297969747952281223198) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 9298077853035035983936) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 16845275216) (lf 3375389) (lf 3375389)))) (node (node (node (lf 78582687194285503361908741) (lf 3342681) (lf 76971720179724) (lf 78582687194285503361908741)) (node (lf 128104447402149) (lf 963875879145463872) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745221) (lf 9371846801737359360040) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742795) (lf 747682759690207244) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 7305658340891777351716) (lf 95118293049477)) (node (lf 532525) (lf 8264852999531353325596) (lf 532525) (lf 532525)) (node (lf 6510223433) (lf 9298122878036193493036) (lf 6510223433) (lf 6510223433)) (node (lf 1126035163082014898) (lf 137998776336406) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 47832447049751) (lf 954852741804097566) (lf 1062957271447371844) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 8265096193911231774748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 7527172400960118521908) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106302) (lf 16845275192) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368227) (lf 864786790463569966) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 7527172388865490616350) (lf 17248559295) (lf 17248559295)) (node (lf 1925315) (lf 9371864833728054919240) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1130534363923857512) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 738668410120208398) (lf 4764803079)) (node (lf 11745452171) (lf 1008916280780783688) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 6715398563727063498796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 1071941932861472780) (lf 15906726093) (lf 15906726093))) (node (node (lf 11745222795) (lf 819744752848519196) (lf 8560181053094384680996) (lf 11745222795)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 7527091332868290822190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13798732086116386390070) (lf 137999715794980) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171532435) (lf 819747495654899752) (lf 140750776631366) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 7822176178857304195102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 7822284278442500816950) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 1062957274601717828) (lf 17249050849) (lf 17249050849))) (node (node (lf 125905424130181) (lf 1135014320159031342) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115943860034904130) (lf 9371909846634584522782) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 9298167931624653324364) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 639585919782993928) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 74772696924168) (lf 548883)) (node (lf 100617059360903) (lf 864791188308672547) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7822203205952626606120) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 747682759421771784) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205152082650513412) (lf 3342703) (lf 7305649324896429572116) (lf 9740205152082650513412)) (node (lf 1433647) (lf 1144030864524427348) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 7527091331768779194412) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943791) (lf 1062934733740933134) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 1153030367398641702) (lf 10134659219)) (node (lf 65424633258007) (lf 8264952078723155656732) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038389123694614) (lf 7896125293534955274286) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17181884648) (lf 137999850012710) (lf 17181884648) (lf 17181884648))) (node (node (lf 1279055281468424204) (lf 819749693805658147) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 16980091053) (lf 7527055295275178770462) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 9298167919530025418806) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 1130538759688732742) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 6125057699778824273932) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1144021519950659638) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 7379562412976084877352) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257833) (lf 1130534357481406472) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3391869) (lf 738672808166719510) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1144052852273938499) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 8265042159511796252716) (lf 14966907023) (lf 14966907023)) (node (lf 17248936169) (lf 1130533258775068692) (lf 17248936169) (lf 17248936169))) (node (node (lf 12147925125) (lf 810734798842003486) (lf 127550328864824) (lf 12147925125)) (node (lf 35737953558581) (lf 9371810766343270563868) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 7822239241346715402292) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1711436586065690684) (lf 108862053597240) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12953313437) (lf 1008913530458210348) (lf 12953313437) (lf 12953313437)) (node (lf 17114341567) (lf 7527091324072197799966) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 9298113881832055013440) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 17181925456) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 140746884251660) (lf 13221568645)) (node (lf 127554691580068) (lf 1135012670153392192) (lf 127554691580068) (lf 127554691580068)) (node (lf 48933703852041) (lf 9298077839840896450600) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 882790748511567884) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 756690503801831452) (lf 891802890870915108) (lf 774704907278172292)) (node (lf 3691421747) (lf 6420223628153316507676) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 9372080991117006307372) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 137998776565782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777044238822162438) (lf 1008893184392585246) (lf 1062957271447437380) (lf 10256777044238822162438)) (node (lf 1548443) (lf 9298122869240100470812) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9298059832039456702516) (lf 2056403) (lf 2056403)) (node (lf 17249067261) (lf 17181925432) (lf 17249067261) (lf 17249067261))) (node (node (lf 29140078370853) (lf 918829986596020270) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9298059819944828796958) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 9371900862525073948744) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1071986464089030764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 1153012773601722382) (lf 2617434119)) (node (lf 3020251173) (lf 1144024269602144328) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 7822203208151649861676) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 698140415144149006) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745353871) (lf 864776894858919964) (lf 1044925280483409956) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 9297933718055750565916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960574963908) (lf 9297978763947629002798) (lf 120960574963908) (lf 120960574963908)) (node (lf 17114783987) (lf 1062939682415673380) (lf 17114783987) (lf 17114783987))) (node (node (lf 118209782210711) (lf 900812289282998307) (lf 129749620555856) (lf 118209782210711)) (node (lf 4362575901) (lf 9371702681051725103134) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9371810780636921724982) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 138001863573572) (lf 3187075) (lf 3187075))) (node (node (lf 6641602578041397330052) (lf 819754099167117364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 6420241649148895789096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 9298122900026426048596) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 738665111048454152) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 140746615881736) (lf 1204357)) (node (lf 8486285992611741450374) (lf 900827140072210486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9371729708147047514152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130511267736879112) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3342709) (lf 140747420925972) (lf 13490004101)) (node (lf 4228243495) (lf 1008923977362178134) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 9297978762848117375020) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 1130485979774369812) (lf 2089199) (lf 2089199))) (node (node (lf 46731190509587) (lf 756694358199435294) (lf 140748629147686) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 7379517370382741323804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 7896161322331974303790) (lf 135804653068487) (lf 135804653068487)) (node (lf 2097384) (lf 1130531060959739942) (lf 2097384) (lf 2097384))) (node (node (lf 12684861581) (lf 864785690951942188) (lf 12684861581) (lf 12684861581)) (node (lf 4362592303) (lf 9297942726354516951070) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 7822320312737077985344) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 10402594896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 1153011673955860492) (lf 2483101701)) (node (lf 7046766629) (lf 918839888039215168) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 8265006128515753967656) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 140754333794312) (lf 15638241449) (lf 15638241449))) (node (node (lf 1946263563) (lf 3506557) (lf 7305793441184017317910) (lf 1946263563)) (node (lf 3154485289) (lf 6420178592157042720796) (lf 3154485289) (lf 3154485289)) (node (lf 122059348295822) (lf 7896125292435443646508) (lf 122059348295822) (lf 122059348295822)) (node (lf 15973843176) (lf 1130493676490096662) (lf 15973843176) (lf 15973843176))) (node (node (lf 117108525670533) (lf 864780749256523806) (lf 17180819512) (lf 117108525670533)) (node (lf 11511056563710617616424) (lf 8265042150715703230492) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778315) (lf 9371765743541136310324) (lf 778315) (lf 778315)) (node (lf 9445872513899808129212) (lf 10402594872) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843357) (lf 1144008874291871788) (lf 1843357) (lf 1843357)) (node (lf 12819226783) (lf 9371765731446508404766) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 9371909865326282195008) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 8255340632) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 7305586271203111387150) (lf 11074183301)) (node (lf 127554691563656) (lf 1144019866924638272) (lf 127554691563656) (lf 127554691563656)) (node (lf 99135164195684672269221896) (lf 9371900844932887904296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 85221547048972) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 878296495806578716) (lf 140748494667812) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 8264898035527627112476) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 7527082325669036064814) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1130494776941264932) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 1144003926154002462) (lf 140750642643012) (lf 14429642899)) (node (lf 1564827) (lf 9372080982320913285148) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 9371864822732938641460) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105599) (lf 107762542051396) (lf 2105599) (lf 2105599))) (node (node (lf 88255274378863047984037892) (lf 954870335063883822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 8265060166213724373022) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 9298167929425630068808) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 17181925492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 891790797451083790) (lf 10134560903)) (node (lf 7315234829) (lf 963882476215304259) (lf 7315234829) (lf 7315234829)) (node (lf 1679563) (lf 9371729710346070769708) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 747682759824424974) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435940877) (lf 918820090991370268) (lf 1107975676206120996) (lf 5435940877)) (node (lf 103366241173668) (lf 7084333436405832597532) (lf 103366241173668) (lf 103366241173668)) (node (lf 990909030104334484) (lf 7822284274044454305838) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 1130538757407031332) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237129) (lf 954870334661230632) (lf 17180590160) (lf 1237129)) (node (lf 8389107765) (lf 7084324430306089467934) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 8265042165009354391606) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 140754334285892) (lf 3285391) (lf 3285391))) (node (node (lf 8412526040113556504708) (lf 900818886352986164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 7379472340983537303592) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 9371954913417183887446) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 8560036922513145774088) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 7231763265011608305676) (lf 1204359)) (node (lf 2751782949) (lf 954870335600754742) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 7822230227550390878248) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 137997836746760) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 3252619) (lf 891794095985967124) (lf 1006739467)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 7822284272944942678060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 85222083723284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312403) (lf 774708756708950046) (lf 1044942872669356088) (lf 10537312403)) (node (lf 135802505322663) (lf 9297978754052024352796) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 8265105211006091182126) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 137999850307622) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 918828892922937388) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 7379508364282998194206) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 9371846814931498893376) (lf 17248821471) (lf 17248821471)) (node (lf 3227927) (lf 129752774836304) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 882782498147827724) (lf 4630618117)) (node (lf 3825541129) (lf 954868685058244672) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 7822320299542938452008) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 1130484879725854732) (lf 15638012073) (lf 15638012073))) (node (node (lf 42334217805837) (lf 3408255) (lf 82469278318614) (lf 42334217805837)) (node (lf 385065) (lf 7379409283991684235292) (lf 385065) (lf 385065)) (node (lf 1071978770662473870) (lf 8265096202707324796972) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 137998776074262) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 900827138461597726) (lf 8781541999571487998020) (lf 1237015)) (node (lf 499739) (lf 7896125283639350624284) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 7896071253637961613364) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 129752774836280) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 810743601377476654) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7896071241543333707806) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 7822338331533634011208) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 17180876888) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3514795) (lf 738668407972724750) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 954873085252239432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 9298167911833444024360) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 1044920335097200652) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080497671) (lf 878297595318222876) (lf 8560172045895129923620) (lf 2080497671)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9297969756748374245422) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975162455) (lf 891802896575283236) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12282159239) (lf 783718705078321192) (lf 1071965570347958342) (lf 12282159239)) (node (lf 2056371) (lf 6715371534432717832222) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 9371954894725486215220) (lf 15101304989) (lf 15101304989)) (node (lf 17249067201) (lf 107760394633284) (lf 17249067201) (lf 17249067201))) (node (node (lf 95119098552453) (lf 1008901984982138926) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 9298113863140357341214) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 9371900864724097204300) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 630578719991365640) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 1044913185855504398) (lf 11208351879)) (node (lf 130303739125925) (lf 1144026466477916236) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 7527082324569524437036) (lf 1663115) (lf 1663115)) (node (lf 9298226494919463764140) (lf 1130511268139532302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 106505) (lf 954870333855924252) (lf 1044926379994841126) (lf 106505)) (node (lf 103366241058964) (lf 7895990175650529263644) (lf 103366241058964) (lf 103366241058964)) (node (lf 65426915254343) (lf 9371810776238875213870) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 140754334023716) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 1008913530189774888) (lf 140753326932056) (lf 253979)) (node (lf 12953559221) (lf 7895981169550786134046) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 7896125297933001785398) (lf 1843423) (lf 1843423)) (node (lf 3416479) (lf 108862053744710) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952419553314) (lf 1008905283517022260) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 8264916056523206393896) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 16845045787) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 882780299124572168) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p34952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c21487c709b622ba979d0f309624192978c1bf00ca49a63029268a5df0c2c42a87cf25cd4bb635890f8a5d7146485648af89be138c86d88af21214ba63d487b48ddb09a41b346e98dda16bc37452e7837e181c10152e585320802971c7fd103e4992970c3cf0c0613fc20b52df8e1643e295cd2b90fa14aae2fd83092556494496c52dd91521e2404752db90aa1f3a96cc5d10c494b5e9698624a5ab498c969d23b10dd4b4601a92cf82e64242966c29b04014b2e1e685df09be0fb2209c3cf0825491607c906524ea0aa415192870932124c14284b5070215fc0dd452387ae117492245218a42151429152c98ae60e6c90d489382f2021c30d845d07ae10a487a909102ee161427d804f21ee42b4868889321de179c20592c7899a147a449c5f70d7e0bac18686eb113222a43f58339043a0272421d0ed07ae01ec04d861b085213ec10e92c70a62210442188ab1116224c4398179212243d42e982eb0daa16bc31252c7a1ea138c962c17921214b0e27083eca57f4afc22990eca57f22643cd85f7257e1bac2d3862510ea21543c78063029e000c04752c18072023a95fc50321d94af602892bb832649d295cc7fd10ee1882019c037006640c295bc3cf082e052c95ac2ff10354ace3018507082d4ac6946806710ea023c957c8550f1d0cae30b807b08510ca6194835306554ab6024927e808306f402052ab837e4a9a954c1bf061608bc10192510c4d496e0df822d0402496c04752a78bf601bc10152a5837e042c18482032547053c950c7cd05ff222c3d0413b83c604ec17dc2ff06960bea94fc17f0e3a15cc1d3873f231a068294ec5850832146a8e6c08723994a6e0ae85890a3d4a6609692978aca13ca94ac58b0d2e1d128eac3b923a94a4e9488d4306f631ea948c37106d60db4643520f8df2483a947c477096d1f6e44887da816312f425a80b101e14a362fc8624a51717bc0fb528989d6155a943c0ab019d4a161d8832284f31ff443b41d7837a00f413c81d6a50704e417c5281815603c293fc0ab01a549f60e3821b8c32086a93dc8c50ff70d1c40487faa4f30c5c93bc8c10fd3229c3f44263850a0a3413180d0a4eb02ac0685273830e06040685271899e1b1a937c81924db22ac449526b8392098c01752698616080a933c0210b9949963039263879e1052930c3cf00e6105a3e1c7c3112b222c44a525f85a60d9a92ec1c70c2a173292dc8070f1149662bf84b6a4af01d491752558c46494e1009251900e21ba927c8a90fb949364548788a497114421b8e1aa4933d1c1738eb0a48f139c4598833914e20ca922c04f0815490e2e687230d82155a457c05908151dfe457877f248321642cc523f879a0faa91ec3cf082148ee4548816a47306f40eb472b8e361caa91bc3cd0baa110c1f5404185ce175c02081d8a46b17542238624a46706fc0378309040248c619c87c911521faa917c261015e03c2916c15d0b1206aa06cc58f07761d2a06ac0d5002a0362915c56107e21272914c7210b0e1c143a452278c761af2912c37b0cc21cba911c85d10be2012910c71f0ac61ce2286c50d243f1e043db418d82fa1664271818c8e6f159c39b477380b2101a3b8c0110ee61dc290ec7210dde1d242a286c6a437166c3a092199176215a90bc3b90e9948562f38404a42717d431352118bae075a907c3b50e8d48362c881baa417183c10c4777815e0a8c078476f8fd61fbc3b78777113221cc904c6eb0b4e1892903c2db06cd48162b084a0a4071efc3f652018eee210c298483b830220ea3a6c7210e9947fe44587eea3fb0f540e2805b005d47ee2668556892b17ac24a840ca3f315842ab51f5a3ea18923cac8ab0f2947de4548882a3eb1efc43851f38bde016c204481390aa204a1f4c4e1001200041f447bf91561efa3e3c4fb0a611dee3bd87c68167061c05943e98a620fa442088ab01761e5408d51f190e647be44588429077155c1a8819a8f6720ec3d951ed8ab647ae23b849ca3bf477c3d951e98d020ac23c3c7b30f0e215c2cd51e78e42086c30a86190e99479630c8218a3c7071c10d51e181de0ac28efc8bd10ad47760d68af6824f04dc093802ea3b7048c098802ea3b303bc13082b0a3af158427851d58e42162c354874aa3a7071c30d821a8f2f222c3cb487d913e21f28e8c71f0e6d473e455880ca39b186c10c4835917a20d28e5c7a910b147268c98858907722f4456483990be20ea3c0c7811071470e8e18bc5036a2b2a8e1c1b123851f1640988550f89471e1c091ae87d3002c00083e9238b14c440688ab1081470e0d68b2e8e8f1c843a351c18c4a46fe40688ab10e146f63f288a7116546ee13082aca3731e0c45b51b7816a195c8d751b582760ffc27c51b3865a0ad61ad82b4a36307240e58366a35f098414451ad869a0ab28d5c71f071e19f439c472d8e361cb28ccd199078946a640087a991621ea23e9c76f0fa6097a8d3c1dd070e0a0a3f1c8b10fc546961ec83db0aad468e06581e90515468608a84f2a33f0b4c8cec261070e0d9a8cdc17d031946668c98800a32f1ef4403c8a90f911e163c2880690c71dbc43185b8a32b13342795193916222ba8c8c7ff231f22f43d9518d91861ee642f87b8917722f445d518b816a0a228c4c3870509461e45d88bd0ffd1e0e3c187aea30b05f41b7818ca30705fc2ba83990341) (ReplayFast.packedGroup 6 0x43bc25e860d07ae065c2158ee71dc610a427d81a90b0a43d43cc90f70a321444876844921b6179c0bd8059081610242769306854306fc30082a10c8a080c3d086888f3308b403286052601086686890ef097a18341eb81970856071c04384291132092410c86ff21ee43d435f817921220bac449909121ea43b486d92ef112e058c3fe90ad0f3243e2964c8a11116222244cc4bd1fde2264258931a86771ba4964833aa43715cc90d4899a1de12f48688fef25be2264180863d2609226687b90f30bfa43d435f90ef21da065c22490db0bce12f4043860d08560f5c21484fb0dd622943fe87a511321334289840b215a01640319320913343dc87985fd097a43bc306819708560f5c043842909f643d435f86eb113222a43f585850a3e08fc19c82eb259d00362fe800c897b43449848fef21da12f403c90c900ee42b497290e2a613438c0cb843d21d921ee455887a897b438c0cb90ed085e436c877842b087a3fbc86884bd219201cc303822725be43dc27f830b05461f443fe88a50dd61afc87a52dfa5be43ba983c4770aad12f60278249013912e625c854709794bbe2ef84e50da94bb61169231861648c41514887913e221a975c2770bb6122495952a38622141c95192e6a5cb089c30380730a02223e95292c48feb1a1c3d0c7d10ffa223a3c6c8bd0fea0d1a006c6450dd6226c45288ab0ffa21943d285b9001a053a27cc7a111161e320cbc19709f20204832807b01f23fba27cc4f9032d43e608584e100860472420c1bf04524b922d5c57f0b4513e687184f900f201dc02f90c90c0e434485683cf108113e67f790e300be13e404190c902e643441169091006a4c1a27ccfef21a2438c02f90ad21da14042d584f9219116ae1e785aa89f313e47f7480da122434487a82fb05d6139460f45ab845a181c87c83e889f301fc98d43e986124b9a0cbd0ef032e3fbc2d581770c1a0f5c22f842909f642b4876863d21a2027427c804f0096012486d909120620f341f4880c8b57065c7f790ef02ee434487185ab013642b427c90ed0a0201c423090db079e203496244f986020c2427c480da5da13aa2d5c80d21a201c42d5809d0032013c02590db21224bac87690c90a02183c10c830125dd16ae03885aaa60b071c8e6530185461afc37592fb0fa1482e37f832889f343240e3920a89eb13d429e84f88a6b01cc29a52e380e64b8c15152ef821613840a785310f4a1ff442352eba1a20c243038071079e43b428084171036222c3d092db829e042c96252698dfe1482927c3d5081543e69228416915f15342a3851a90830c248768501082e207442a87cf044e4b9a2d5c3cf043a092486481bf0c0e0c242d58202901b05dc856479ba49e1f222d5c7d10ffa207c20b850121d913ae02184e102160fb40a7880b040b22a43cd4197a1de4c8c868823f09d6081430683d7032e16ac2d2880d21920194047878f10aa1f3c10181a9085243d422d85df21b520362758197038e4c6c7738ee3015612bc254931d26011f1e18686ea8f1716ac2d286398612080a2d3c54d0a3513ae868823f21a243b487181970b4e169496f84eb21ed180e1ea8055262d14d69709245054513ae03392e109fe207440b88551152228c3c486eb011e0c349844197915e065a1f5c47709750a8e0df9268840b13ac01941a986160c2497590f6832f18e407f903101f241940558ee71dc6434496f90f7040a0a3c0d490e30c1a13ac15190c9038e08640cb8301077e0cec3f688ab101a43b41f584af09524c7486d42a380ca181492d41978352438c30682050c724b7c07c9065038e086415382a3038e03fc81884eb01f241940cb90ad00c6023c3c588ab101a4b6a0cbc1c701fe40c407c906501563b9c77181a5063643b41b384af0952065c98e81bb21b605cc2c883eb2122203427088ab108214d20d4d2df21ee434403381a90c064324977881c840b18e496f90f721a203fc81880f920ca4a040d290ad00c60c3410290e309d6023c3c788550fe20cec160863b1815081603180ff206203e483281a9040a432231cd0f9011609340e386330c8218e407f903101f241940558ee71dc61c2c87690f721ea06a487187c7095212bc420931d11564c1486d532381fe40c2959c6450cc5081630383cf037e0c4428392b3103a206c42a888b0f9e1e841028151051e06749405321a1224c7e085814e89d718341eb8ee71dc600c401c803521b642442f3845b0812102c24b8493085213ac985531d87ae179c02a845b0812102c24b802f09a2155a98dc0f920c94b6e055860d07ae43b41f590db00aa116c0178429095e135428f5245a5b620720d4c1c700ce103c7738ee301f203fc83290310156180c40b88a90f124c6c0188039006a436c84883d52576064c0178497092604442ab81a9248a4a0298dc067011d180e3019262a6330f5c2f2805508b64c5e24c8408a62b018c047531381fe40c401c803521b64244988c49925754c3e24b84930aad4c362888556a61716142ab5309a5a242b2971d2e30fa14c1e93292dd102d4c1640683eb80720f3407f903107d60fb424084e121224aee02880f925764192981c19300a20342976c5db25da43c2980d0db0bbe43d297fc6ef0b994bf603392e0863f0c7418f8366a5f71ff445252f9915621942dc52f7838e086297ac8a9113122be11f90d08f8f)) (q (ReplayFast.packedGroup 6 0x1d2a10bc1c7042d08560e38214833706040cd41f7838a07da0fac1c503e907c60e281f083e707140f94213838e084a203c3d5080d10361ea840c8cab1c9432a47358e3e1cd2399c71f0e651cc638f873088530f5c21442dd83960b7226cc3db09b107be0e281ee8357060c0d547398e3e1ce2441c37d0e5910261ea8408880b0f5420247c981061f2243bc58b1125102e30b840a90cb0ed491440d98e420362421c08723a5205e1ea91f28fe3159c8d547efa18e43642fd82028fa301b4039905c8f4b0d6c1aa8324882317e41e792d708210a360a9802e8407111c44b4035806605dc01a41978bf606fc3f78202806b065c86890ad006a01c487190ed00d2419425890f30bea090400480010f4a424442190f50c42138c17588710f2a0472143c287069a0a32249c53f097500d68768033258a00cc40b803508561f4430d807907ae10a40cb844721b643d4249804f21a213ec856931f05d61e8c42a87f110ca087419c48658066211e03c809c892700cc24992c48c871a6c35b4493822a124c8568817006a10ac3e8861b006601e41eb84290b0a065c22390db21a20c3487b85110602474c02788650d0212ec29f847709e6101a249c7d10066205c18093050c3601e41eb8035085610a486890ad061a43dc28891d3051e08740cb844721b6013c0e38ee30552039c879802f0bea044c36188430c4221bc45488830d0e190c32284930b99210e0cb85d321e9203603781bf263e4a8495347d1806642b4864806f102e065c2fd90d1006a08bc21590ed111e0f5c4068032806b43b4856881707ae00cc0cb90d1006a43240df85fb045e0c2495387d10ffa211c43b92350c4a436c2e7845d0a46136c298880d89f6140c19590f68f4b05e40194035902e186c85690d1032e00cc03d83d70482203421484fb108643dc18680350ffa1e9496d48438c3600cc03d83d70852065c86886ff10864c12406c8170066026c22e90db032e4344120803302f213d440644f9808613e2772c22b1dc9467e02784628c0717ac30150f18762467a3d7c7af068e217c3fc50ef8ffa1f4210dc22f0435205e0198179102d40c611581bf24260a6c9294fef88ee1282772c1bf0536495241fc587242d205e871819721da10ec84885f9079e3b948568501082e205c454883f0a62138c87a4ee582ee00ca44bc043246a46fc27c4831a5f61e923f7d2510c491f260e3832123c91e463b888188f1f153429247898b1a1dbe23b84b48c7322c441844f9879a175496144ed879e4b32249c5eb21e110562769288806b17dc01a43ed879a0fb219dc1bf0405086e0df85fb0c7106a604181c70642086a088c5f924c500d643b88a5241100ce7f790ed006613ec08890e3032e114c121861d1dca434412b8035215a146487b8415260a432403281a905461f443fe833a882b434401a816321590cee2fb876f108e21dc452853324260cea01ac4fb0222438c0cb84530486018c01a90c9037e17ec0d492ab040643c43e4931325b900d603184fb0222438c0cb84530486071c8e68301006a424420a808f092600e486d44158602065c27d845304863b943c8878f0ffa21544238877114a1fc4299921306761bfc87b403580c600d427c931e8223065c22983cf0bf2019c3c48416806b00d40474033882a0f5c0cb8fef21da114c30e90d104ae4a9423687ef00b200cc8568085021e04440328061219241940e3861b042e2106073802e8223043c0428197022243dc2fb884125524322420c05907ae071c30d8217005e039c98d4111832e090c87790c902224b440474111832e090c3c8878f0ffa215443b87cf242621049794033832e114c1218063112e43240e391cd010e044418090f70066493495f4897832e114c12192ab21e203fc98890308223185c0cb8243038e021c10b80330f221ff443b921310c900ce02c83d7032e090c04780f90066419405584af005e044444b47ef832e18748768fef21a2095c20a8453048642440bd808525aa019403090c920ca071c8e6861b042e0aa418090f3242621cc44587ef06720bac87a52d5810a00d40cb8243011e1e443c787fd10aa21dc3e7921321e6184c258906510824324967c1c70d36085a952d0ed1fde065c30e8257082a0f5c229824318824b3c856808502e610a4848861b006a432403292a4a59f0f5c28190f70c2e10a4040931aa59b140420b52bb837e4b32952c3d7032e090c04787910f1e1ff442a88770f9e484c95290f30c2610a2952c197010e0204864884120c943be0e38321239921062fd88409dcf17542fa8622882b105487148998bf24b5220acfef00ce065c21f85f9079e1e2420a449380b20f540e38ee71dc603e407f9065206201fc05592bb005e125c24981112615225e7738ee301fe40c498792ba84f309e43c848938d52485a3c4c197087e17e4121881d102e215445488750f12023c98992d921e1219634d90f28a2f145c98646898fa216e43fe886c897b12bc2ab440b87ae021428c842884331a1c2dc8885115621920cbd0d104324324113821921924b7c87b860521a212f4877860d032e10ac1eb840b00f610a40d484fb037e43d435f86eb1142222c3e686888f4301bc95247998ac213ca344c20303fe01ac14d92f28817086486490d1097a3fbc2058085215a0c2496f90f721da140c3cc90f488173fbc10c90c921a2) (ReplayFast.packedGroup 6 0x13e61548ee489d7479c84442ff821605220a5c14b0856489417f906308be1174833906920c205e4829905f0482423a17fd22509f2052c215809b20ce13ac83585ff02ee4154038850109da206c17f807902f2414c82f931f06020c3497b861920d913ae833809b079e01e4215861525ee0c040bc817720a641540388501263e0bfc40d84ed0b4a17e4275906908c24182276c07109d9438e42b8598a1bf0ea41e550dd8b3243563f08858a1a70b4c17a50cf8c32085a866c19305f5431e13485cca0bb15142a684ba903f0a7434347d18b1a06aa27cd22520ce48940bb905520ba052c27c90630c0e1f442158501082e207c877905f044e0fa227cc42b08be1174833906920c217ec11591b510e2473c27c817920a542ce2419236a16311dc24d50af912216aa855c5d10c3d086e037821aa1531fe43d350a78ab213c2852d1e52399423e27c91cf211b21c4313508b8d361ae2312c5d30c49422601f90f4a067177c1f648a78b1a0ecc0d5488b809e13762f384088827201c0fe414ba06613740a5804902ee104c912905520ce418c280807102f2414c423905f20ba0c24303931f256a105a209d03309ba052c0248177082601e4912905520d2419c83185f90a0201c420b923b10de027410e8626901b498c9698626882740cc26e814b02ee05e4209905520a6417c834905d20ce203483147ef8a021e82209c4b90826429c867908d21a6431430385010216222c070869b1a09104e84480690fde431c866908b219614042fc810b0826206c17f931f0602222c070869b114d1fbe03483090fde485411790e7212a3b8c280881b05fe4c7a3f7c30921ee439c872908f10a643a43f75089a15e42ac84490b1214a08bc2fd8ee3040648ec854886f0c064b64859503380f6228444f814b0092484a818c4bb08ee39d605680d0914f33940a38d0489bb00d426e814b009200d40bc8e75114e179c92790310811211e1248846a063158487984f29ceb052c024803500f6227c871809c9ce7071c0174a61a062435411590c48297052c0bb803509ba489480d906120aa419c24291f320c614046e0817920a613846e485610c5313c42a6849c8b27185496744dd917a01ec44f90df21ba110c87d414b82ee489480d9033009e00d4833814b0c5241a2183c607044e1e820a5d0551ce639d48f99063079e01c428085f914c2105c40c881b05fe47bc299859302f2414c82f810b00764c7c0a58771060e14c405181a309ba48a63dd8538a3e7415403d832b114241b482e83110a060ca46ba46298bce1024927921123e5189e31485a50c4d489607e8034901b08bc18485011019485e2f58feea42b434c87d822f2195484e127809ca42301ec44f5033a42201ec02790330bce493c204856109721aac250854d02f213ca908d033113e013c2f3840923e6493a904c58f035521560858854a3e7158425c84770d561282770c47b01653b7e76f8ee10aad46ce1d891b2865b0d6c1965033806a40cc081901aa06703dc81951e7a37e46d28f2d2512369437e226844121bd474e8da85d5008621c48e783eca1d3180c874503588fe12ea819d035089a40ca8e6c06b053217ec10051b58baa188a8d5c613085143de771924521a143d62429236a1b3436477150f38a8a153425b50ed88fe00ba871c24f1142229a86dcee30c0e0a6486c48a7914e439421b90faa1b3207c8778200a063090411390cc9dcb185410b48bd917a439421690dc917b110421a90d8912314ec44848b18afe4a3a008c797002122ae32287f49153221c34348a7889a10d487348a18c3610a244fc60d0851224629f84b6854301ac150488b80e24ada436c5fb255121ae032925a90d310fc95848678bf63b9242fc5fb2061217603292ec90ab01cc9514853845e4aaa428c1c723cd1e2e037878a87d301cc1f441bd837a4842427c71b244920262b091b4833f05fc0cf41a382fe068a0eac1bd03a9076e0de81da83b306f40ec418f82fa063a0c8c17d0321062e0be818a87cf0f341f343ef879a0fba0d0c17f034107f60df81fc882f0f3c20b4201837e08020ffc1bf03fd1cf638e873c8e871c743a1473f8e3a1cfa39dc71d0e751cbe38d872e8e831c743a044f9888e13e23ddc8090f751ec640487b08fef217c3fb482d90be21723fec85f10591dd63fe87748fe71ff43f947d990aa1f623bcc8550ef1211642a8844903b215440e47a390aa1e8a415c8911055208644888208f2722443c947e5914e1f923f0c8b10fc11f5e45887d6808f22c402347f9917a1fe23f3c8bd0fcd1f5644587d4909b222c4504475913e11d212fc89f04bd0b4645582d08efb22ac3be47df91521f7a2dcc86d0b71212e43585b8909321a42dc482790ce16e229cc8530a71209642685389047213c29c47f9909214e23fbc8510a711f86425853888eb209423a47df904611d23ecc82708e90d1e3fc83468faf1fdc1a342d18fbe0b423eac7e105a1097e3eb825e8efb1f5412f47758fb2097a023c77d008d00463ba80108ef31de400850d180e64b9a195c3d70655432621e92fca15b071494550918e4649c20ebc5dd03ad419639092949dc701cc9324897830648b239bc71f0e6d010611d80408ee70f543b9449587aa1252447c3d524291dde03f87768227061408946c78e461b1a135c1c904d51d1639087448e931c843a4474b8e42))) (q (q (ReplayFast.packedGroup 6 0x393c729806b21b610c42198e5f0496380a9edc27727ba4f127e1c357069e0d8414493c927b20aac7c38555030a150c0c393db04ee3f0c9e2802f07aa128c9eec99f09123c1414c8e7ca7b7391c71c8e43053209d49e24fc39f0e09dc1a7836105123e1c9ec93c9246e25742e085550a96150c25084b7133e3f0c9e65237a79215542a1923709424f6a9eac185030e4f5291bc21d1c8e087c1158e43246e397a9edc185030e09dc4cf93cd090e47f4786821f00694f660c3818327af1a6c07853d583e607142df802e93470e641e2499f830a061c4cf89a3005d4f369e684870906393a9e6ce5709123d5a7c3c34f06c20a240c281871f0e00bc73181c51dde09cc0c088d3254602ec4cf52a38aaa150c2504fc38aaa150c7e184a108113f0e22e845b04a13e1e1a7836105124f2473185550a860f542518f671f0e4f347774f878b7e07cc7c38fc304964f427c3c21d1e320f5c7c380730c0e0f547b384310baa4a8c303887525163e7a9e7c61d04a94f262aa81850a86061c0e3802f07aa16fc25193c91cc64f3c77781f327a709149e8c0ff1c514f3e1ea8f67279b09cc4d193cb890a3e7a9e4c5430aaa0f5425192d10a8615541ea84a304ea268c9e48e4f0906395a9e4c3d527914b462df83d707aa4b4413b89a3279312242438f56a5a3393c7298e430bb607cc10e8245048e380c9688e5ea78f399c73185d1069e0d84144818506ae061c72382ad05364f1413a8e43038a47f40178e4f07ae394c039843110cd4f160c281871316262401753c384ea390a9e0c563277f0e2c39a481b89fe206c97053bd817e063a9ddc20704a94ee6099817aa76f18f40bd805704ad4ed6333866f0b994ece1ed83d70a394ec62f584eea75f466439751d18ec247429d6c5890dfe05bc28f53ab8ec24e162b5938490071fa440146518e4a19442ab416d87ea11b20b3c16702da00ba9d4c5730e3a05f43f053a784ce0ac29d2c3d507b2126a9d1c66d0cca17329d0c5710ae636da9cfc67309454e769c591cb0b314e6e9c59399a396166a316c62d083e118a9cbc0c90335151e2a685470a3d4e560d19393a3be16629c8c8bb231e0e9c9aa81a30d02036c25f478f8b0a1e3c25f538f899a161420c929d0a3a4e3636b813f253d4e2e1bc80b9031d4e262b9857517894e1e10382aea70b0e4439a538382560bea9c0c61d0e254dfe31e8714a6fb0824126537b8b0a109425f42b38dee161c3a442af85660d5415753798b0a055c28f53778d360ac29bac75726e71bdc83253718dee21da9b7c08108514db6339849aa6d7081c19453698eba4d7e34c935ea6cf04b42785365840e4d8e3d282aca6c31e1429c535f87721d2a9aec8c10e7d085630c8214a6b71354089535980fe084a9abd30509714d561d3857b0e814d4e23f80b2a6a317b40f9534f822a0be29a6c6c109b147a606d91e883e317b40f851bda37a0bba9a5c6610e5547461c891d085e31b3c17853498eae1a6490753478ec61cd29a2c6810e814d0e1079284a68319c433485cca67f0e6c39f533d86ee1b3c3964767871e1d9a99dc4f906514ce60ee82f4a66f0b4c17c53358a8e1282999c6d7027e0ca2998c4f30a9a128293bd2770e7d4cbe09984f285e30ddc178872ca65b1fa43db47678aba1d9a995c61504294ca645d8740a64f134408947678ece4c3a992c37d2647195c397532182560be298fc1dd05ed4c76266851ca637108c2e6531783f60c52989c07f005d4c460488256a61f19d48e8530d874e1cfc8c681a285e346f4178530b85fa4c261ad8284a6030d5414252fd8fee230a97dc83309cd4bce1d582b0a5df1b8c39f42e585ca1e32976c2cf0f194b9e973848a83230dcc05f811903214b9e41587ac907320e446147fd8ffa22da246c8b5105612320f7c05703dd4b9609f92df8dae0c9a96ec20705554b6e2f481f0a4e3178c93852d984664b4a8e2c4e1008647141f652d78bd201340f9521188be484296ad2ab05d24a92969c04525561f1496545a580fe1692819c4e520654b4601c886889f301fc27c52358bf648d295bc5ef256d4b3e2f7805b21e920de41b8508a59b015420352c58bae49c2961c5ef00b61032329c8750c4d09ae329826aa57f05cc19352bb8bae17d48fa9270a56f016c92752b59056208a8f2c24723c94ac62f392a0897b12a425e52ad8c024aea955c2e90bc20762954c13305f111e623c8654a54f0b4c19352a5a4060ce2951c81d24c54a8622d8408a52b186c10b528b886e188a944c485093e2fe28e0d1c1247d49c601e82732471499602182e703b10cee03783090675496e16983b1064d495629d851ea4a70e1c8d7525182ae044a926c24b009a01e48f252378bd207ca916c4cd261548962b08feea42b01142f1921505ce20543bd81d8a42b13841f6521385b20c9a900c61d0d6d47ce2808435082d479e2f192390f8a0fb28f2c60f0bd243d697b821703ea43c40f950e98bde07d2873c35505111cf693d873ca14b17bc0f9508f89da140440dd20110351e46085809f00760f3c3c884eca0db01340f7506b8b0a0faa834c5850a35419e03d845f0139418e02784610139418619483091851417e02285d70c4621c48e787bf247e48e4240826d255912962fd90a4893f127c29f84a4a0ab181c039829b21b1414e33b86b69dcb47ac23b853b09691696154861523c5) (ReplayFast.packedGroup 6 0xd841a78181030e034406a8053050938a6024809c81f706140c381c7010e00ba035c0fb00d6398c1b0834f050a15540c08543030e03540678055093503ee0358e630aaa06142a1818700a6397c07d85550a9612dc03a81051c5103ee03d80811c5203ec7474e5fa3fa126c939406b80d60404714406b81ee3a3c05a806a9caf15ec0d1406b80ea01aa729c61f237e4222723c37d0e5d390e8c883c49c83021c94a4e3b8646089c1848c068023004408e4e398dee146a183cef30b2601dc03c807b00ea390471c8e430a0205e471d80f51cf239dc1838e6c9c77392c72383071c75390e72980f51d01390672080f51cdd38e672d80f51d1127462df85c1005d164e2c98e571f8601aa3e2c5f92369164e7798e85038e4b440c281871c72164c10e8249048a1f141eb8095005d1f164e88f631dd63e0c242803f04e6178c91c842d0f8a48fa4e8c5550a96150c2a88e431cbe422427588150bf21dec4e88ede9cbf3d4c76d85f913a2175c8fa4e43886e110c7a945939d0a164c72b4e399d0a395c72184f91c71393e1eb84b69c873bcc74281c725a2393c10e8249048a397c7258e43012a01142ea8443030a06040c3802f07ae394c2fc928b10e2473c3df83ed03b2010426d82df027a38ea72bcef31d0a071c968818503024f0c7c3821d048a395c7548e431cbe399c7278e4b008a175c2218ee710e2473c3df83ed03b2010426d82df1c76012c09e4ea99de63a140e392d127863e1c10e82450206395e72b8f571f463e6c01a92710bea17547544f87a78615542a18ef31d0a071c968849d06c206141a78181030e3e1c9628e571f363a941eb802f009a0a0c01a8237159a4f1605d8bf8a58b3bcc74281c70aaa06142a58187278a013496253c59de63a149e181c725a24f1402581031cbe393c22193c6a78b15540c2854b030e4b160178fcf87ae12d27c3c26d1f9e3e1c9e24fcf809a4f527c3c1c725a23f3c7c384431cbe09cc7754f87838e4b447e78185030e3e1c96283d7005e012c08193c79c86397c7338e3b046e17d48e984e11cb54f0e2aa8ef31d0a152c124860f25ee4f0c25a53c59cae09cc01a4fcf9f9e393a9e1c35706ba4844986c1630dfe0c9a742c36106ae061c0c18e85261a0ab4078530da7b23a12962c5550a96150c2a88e5304e63b7a742ce8502064b12968c185030e0f54027802ea58b3a1471cc0fd1c714a8e3a78734a5131a6c1564fcf84e63b6a742cfcf1ef6395c91b80f51d0948de1b08357030e060c07884b105593f3e72b85550a96061c0c1840f01ea3a14078869b09693f0e3568fac9f0f103c7524f6b85d22fc27b3c6b11f593d0e2bd930c9e7f102c0bd4f198d623bea71ac6b11c693bce78c92a29ddf08fc79d4ea98f7e21c431047f588961fd2752c5550a9612d2701c07310cd274611b92c4894738b43568e3488d3193c92e422d87aa0f5c234408f80ce08e404741db845a023a04ccae5017632a2035c09900d6128c714804d1dde0d3c1b0828903b63d9c73189d11f0e3e7c04a928893a308cc79f44a3813203fc73141db9cc6013c9e8409980d60d3c1b082890aaa150c0ed8f1913a23bcc02784a31c0602647a1827709122fe415f869b18d9380e2a88543009e012c2788555094601344e882771ed612246548cb51c063aa42208ea49c070604573834f06ba380a7b5c04f1e87040c7ab4ef3869e0d84144806b1e3248dc4e84e0382320bd463f49d18aaa150c701804f009a012c2518f87279a38ec72785430aa2396c27884e1196921fe218928c902712c43e0c0f91d09076e3e081db047e392c07f81da87df21fc409923e83b74a8c035804f0f8227440ed8fc304663caa0edc36100d601347c385430aaa013c251804b0f8200c41a7828903b6390c081803483b708cc0ed84891c95076e2ed864503022b9c331887f1102204c3bd83ef03b6046474f49d19de608cc7a147c180d600c478c89d11f8609d42ee92390f8221f47e78e2d009e3daa7e7cfc30bba09d432286632546013c9e649d1869e0d8414485550a860f7425189d11f9e4a8e7019237820638727e7c5430aaa0f74251804d1f0e3f3c7214ef39c5a013477949d18bb600c413a92390f8221f44e88e671c5a3f3e244809517f127462ed83dd0c8a27427e1cfc300b6013c7054fc39c2a013476d4f19820a03fc72b4e738aea4e524e8d3cd0cc5267e30782168feb114c7ae42018fea0802035c34f06c20a242aa818506ae150c0c3806b246e07140e691fd27aa00bc25183d7133e274413b92d11cce393c7298e47278e0ab414d8e5f049618fc7018433139527462a1855509460d840c083571cc63f3c9e982ad1e320a6c4e880bf11bd267e1a78361051248dc0c381850a8615548fe84a3133e4f0c1a783610512150c2aa8187030a48dc8fe84a3133e071401781cd00d60d5c96882ad1ce63f0a91bc06b069e0d84144818506ae061c9518f87133e48dc15681c7005e0f549e683d52787398c9e58f66a46f3e1c4cf818703064f147e18e731f9e0a740788e8e9ce74f144cf8555030a152c0c384871f4612d414d83d71ce63c3286dc3d7097d3f0e9e28185030e398c733829b1c8e071c01783d527993e1e7c393c31cc53e1e13982771ddd01ae1a78361051215540c283570a86061c9e48f8727b20aac91b8fc3038a47f49ea802f09460f5c9ed8e471c72)) (q (ReplayFast.packedGroup 6 0x129622184a49e7715947a9455588ee3cea07dc0fb0aa94aee26a9378a54313349b352958ace4e7a938c389264148d61179234a4cf0e1c98f5265846e4aea8f9c07123e5479e02291e68fab070c3ea42d183860b423bac1c10ee91f4e0e087d284bf070412f477d83821df223ac3d108e91f661e887d88fbf0f443ef524586f24ef27d1c57b1f453e0e1d08f82a46f15fc1f552178afe3caa904c38b0e6547d61be818e9d4b162c75251eb8ab63fba8e8c56b23a140ce0219032a39b0dec9a551ad845647327aec58d1eb903ee1eb80faa14b016c85248a184964b5a445c4611115021e04388a0a15b016c8565191874e463c45d857b1f46068436b813f0a3d43661dc86a5041646ea82dc8170c060a0a09bc1370335416616992829f87068c14e93549f470e9c39f4f9f86fa1ea49a7919a9f0f081c9424f838aee4bba7bfc6f30dfa4ed27bdc581076a1d227b3c57b231e22ec7b1c1a1061a1cfa7aec3b701de06aa7abc5730b313d4e09c84f29e77485c24e4f2f9e5e3cde2e6872305ae4672799c2d51d793cbe1058695237539762b885989cb71a643ab80d8914f397472d855682df05bc4534f2b8ab6168a286c50d03413c661a48284813f163c1dd874d02b64cec704403b897614fc2d14011813e00ec0084f15a35a0f2a788c0db03453c362cc8f09a4321cfa782c3b125b93c062c783bb0e913bce29d8545265d3bbe0ad83b306453bae34b80d89db70d6c1a58ed583ba0a1275ec2ad056202ac9894eb9870e4c2417b4ea9870e0774984931e9d4b1a8c37a87449d3f0d541a48e9b8cee0a22747d05b09fe416273bce8f075e39dc3ae8d9a9d1f0ebc7478e771b3616042d14e8f875e39dc6cd8581077233cc1dd8bb901c20e4c29e855f0ab615745918d951b3a02ec1be818f0f4e463c0d1819f0af204fc6cc86f70a3d3a260c78e858f6222e43974e8180fe49f271ace35097539de1d783bb06ae0d2439085911d0a162c7408e77098a365423b856923d612840cd85eb082a04a49274e8587760ebc9064e818b220ebc1dd8d9b177215d41c983b919e6038473ec787034539e605d818e9cef0ebc5dc8393077233cc0708d9b0aea068c8c788570b360ebc1dc84c51b2a1a5c1f584771c6b4a0404084b49c5b0ee434c87469c331bd497f4e158776163c06c87490d224bfa707c2f51c1704949354e0987764822703c0390baa21a2433c0370bae21a23c8c61925ed117e908858508be179c291888b0ac2133498345558bce116c9508087249e227c2a5c56108ee48b2251c4ed248a0cea154c0790c324b3a030c185030e0182035c309032d00ce03e8170806300cc4338e1d006203f470340318066219c01880811c32388403f8e0f0f2201ac70e843520aa128a018c03310ce3884183879103064a041478e1d0062383c91b8e19086a1f02018c2a910ce00cc7168e21060e1e4403585550a96387425a83d701f600c402a805100a638547048e0b088213842f183ed239e21c47738e349cdf39bc7bf8f7b08823d4a737ce6f1eba10d47ab4e6f885e10b47cb4867860e39bc4334e6d82ee147a71ace351c49219e433806a8f8301cc3e04e4b808a178c91c48678302061c06788198cee0342409c081246d0aa60c38183055201fc07847f58046499a3e0c60721b100ce019806b020a3d9a0dec5e324c900ce0358307006610ac30187f500660c1c035842b0c063d8c2248fb080c30714029802e806700cc0828f9a80670c1c045806b0302061c0828061006200e401b8e4b01ae0a040194061820a0184409830700c204140de83d70f8203ec02a8f568f83018408281bd0f8206140c3886723fa00d47d18f0d0bae2062433d23701f239f20dec10500c206f43e0c0810f8106f60828061102606f42ea810500c248dc07c8e771f4620660328866837b0414030830710260f5c07d80530f2201ac0c08e6d10e2473c3df881901aa09b40de80349cdb3b9c7d14e638bf6188a030c3071d4a01840188039006e0414731806a80c3022c3c8806b0302061c030810501a2033c40c826d050220547368032903312046e48e4a80c301ac00988191cf2120403091cf1b920414725481980a6004c045879104da01843df81bd020a00ca030c061103204140888f7a80c3061c0c1806700ca01847848e81055203c273cc18101a939b63bd81bc9cc7392c0c0818701ae0a0401a4e4b89323d5a6e4c5d5247d1e460358e4b1b921e4410e83071c4a2a1411b8e0a9c9737241218eee9b9308746e48307150b014c5424dc98f2238d411a8f18950b17b414081f28f2305dc0bc8e6d1cde08743c88e4b08c2117c54280790302061c2c98e6324e52a162a585510a3a372411385510a8613c40c281871d363c447848a851e09392e10e8e6f0f22211c11385e5043a08cc76a81f305020c1a6e4c2271d711e466e488470f223c026e4cf371d3e3af40c2854b0a8615440c3846108be13c4795851d1e5e2a162708501150e2a14049802e8f233af403781bf1e6e3a7c2a58551013a01d403d8e790a3a3cbc28086071b92180c7998e4b086a1e426e4cf371d3e150c2a884f11e5613842178dc89cdb39b4737c0130092164a736ce6f1e76087473682271e2939be10e8e6d048208ac7804e6d830a061c0e3807925a200bc1eb8e6788c602724e8c185030e2742731c677019d01ae0358f9e9cbf) (q (ReplayFast.packedGroup 6 0x3854a584ed582660bea70ace1504c20e1c0508aa515420b2462f8ed503ba18f412b91a709020a1404a92730cd219c499d54c38dae1a043a154c18ad64e0c0cd82810e7152f63b094bca97f18ec23554bd8cea4822a57c1e505f5385605094ae81b303643458e1488cb106c232426984d250d2a11d4230a3952ee0d68be8a97321dca108619055952de0f182f4a96b078c17d54458dae21da428c851288a4fdaa59c6d720c951ce34b9472a9630b1c66554af85823492a56c75123a952ae2c583ea9dab0e1c6f38c5f0cee3b5239bc6730e6d52a61b78e78a933036c1f553cd8cee15849e6531182e205ea555d491037526be320871681432aac050931129320b1c34d89af135649c49c1835306b60b540f188410561529e9f588c4a93f106425c442182c210842904f3389860f7c2484eef86a60d6c7994aab81424c44a4f839b15560b4c1d882c72822081c7c383251dde04fc36b8b810af652967d194a3a31a0682972cfa325ca0682555c1bb01424c44a4f82c7192a0edca5187a711763e0c5558cc4a9474c4405082c715da0dc473c8cb9292f163434d9496a93f0284a4f94a1858e3332a4fd3111cb606eaa4ec63d0d69526e09982d502a552660509410a92f03bc1f5549585ea03040639493839650caa41c26107721a6471694210c3246ea7b1c69901b12aae077889681432aac98882c901423d8c9e1c2d324e13d8e095947b06e230ac0d68b6b21ea3d8c8f4c35324e143d61cd94829ec70e1c095942712f61cbc32b92ef24e20d7c16b90f481430e6c1c3837101420b4c7b181dd040e3e1c17a817504993d8e1d8826115ae4f0c45f87b5289a2dac3c1d35523d2395a050c39b04c20e1c1b880a103ba469c14280b50cae19dc334867100621cbc45688b711721e0c3c291f528b60f1448589071ece3cbc1db8ac681430e6c147837115ae30ac05093c3078a22fc3da8f8318b252445b5857b1ec552460ae8f5ca1eb51ec4bf872f259e195c87a5323a3264c8aa47c0b51d114f0e8c987a923ea1cbc05a865724a54cd629d9334a3b31aa48ec4aaba6220e1ca47818102564fbc5538aab05924f0c63086690ce20774797835305e9523e1b8948f16aa4f0c32b86770e5e37a445b87831cf1523e9f79310a91b04aca135311a8324c44169926727f5522e392826506cd52261c381eb05ed4c469889418a80b15eca0254878d021adaa42c0e117d5520e45688b929033d9c9f5547f8dae4e02a37c63b0e250a360ac828ca6234fec98886498c7a1c4a050c38704da2004a3787a9232647d473c88830e5e02842ec8648a8fb01d404e547b83ba0beaa13c0cd284d51e656380e1160151de31a8716a8eb07ac17d54738b161d2aa38c757241d054e0a993269c1303ac70453118c7a0774440931124f9220631e81dd049d1dd626692988c9319243ba88810cc551be40087ff0e3605f47cf82cd0f1951b61d181a2908303b4420546b830a0b548ce40e986fa517c8cd40e381d2038aa34c1e9025e0beaa33d11321820c248965397826a4e5aa32c1cd05e9518e07083a327cd518615f8cfaa8bf46e4441545d8cee1acaa2dcb1d1cf23602a2ccb011cf23442a2bc1e924e95156940801324fd514e1c3867103d60a2aa28c083042d513e0928135005d43d697790f4a89b056c7ae53f98ac24fe29f9c63f27e5512e1f8849ea893429427a528387124a0aa23c13f02f53826072802e90a306a4428807f1c1151162d28851010606aaa21c0b523e951062c58748a87f0d6c1a68361218d50f61ad834d05ed038e071802ea1b70f6486d543ba8420d6c1a69436a8730b5c363543785ee0be402b81f2a3b30ee48ec483f8dee20faa1ac47d0ca943d6130838723760ac49298285038e02ac03f8e5f03ba07a487a919d0b8650ce16a802e944f289c199897ea86306040dd542f870e46748d882d70b994f4e2b083f127a613baa16cca3057633eaa15d42b0f4d3a161bd8e85271550ae8c781a2a8530b1461b54278ad2066aa12c7a92715508e2a684b4a8430ab4a0982b0a83f0154236541d82560bf2863d1b1218e0d9aa0dc399072a2ecaa0cc2c1282f0b1c639541580a64a1aa09c07f25ed504616482c717fd503e67d82bf186d50369179281234d502e31d87570d75502616b8366a80f0f541eb8462a80b03840d15403828e067aa00c2d705f94d2e9a582fc9f9f0f647e753ff989a39e456b53fd80aa10329fdc2c90582304a9fcc3f109354fde2c783bb0e994fd609c819a8d4b1a942e653f3840e4fc604d8254a7df1d5c8ea53ed84ca11e28ccc39523314fae3c283c4a7d30b1c64253e78af2068a9f2c2c918414f8e3d48e78a7c30e340668288a7bf0e3406691aea7bb1a6435a53db8d3612ea989c63f26254f660a3857903414f561f893d0a7a7153424d53d1826613d29e6c0b51fdd4f2e0f28256a7931bcc96753c785a6056c19353c385920b041638c611a4e33340ee826123114ebe1f985f0a73f0fc427a53798b9a1bf41088324a6970d6c14546fd8de61bf42e6533ba4ce0d4c797531f8d1a1a4c2e6531381364c260ee8256a5ff161425d52ef870e07ac96ec26105094b5e20c8520a59f1a3c34a85cc913310b444c521b8e3a486a962c57f00753c561d58f148947181c25142a9848a0aa2945c371275d076e03281da811f10f40474f538bf24a2a275c44309d5) (ReplayFast.packedGroup 6 0x5066a0c942c827304e48ca43478f720d1aa9fc2f70bda50daa9ec24f04ae01e48f1553b81c23d0aa89c12f296953aea759512aa73195c912553780aa4a1aa89c18b2a2650b2a9ac2bb194554ce37c8326aa6318ec38b551383161db4a659512aa5f4a040099286a7ef163c34b847727ee102c25a552d8ac2126aa95c58d07d5517ea2f938aa9f30ebca7c55298c7a1af2a8dc3af2a35548e0be87aeaa3b153c2a084f0aa371d7ca3955178f4e0e948c79404aa27544c15d82bf17fd544e60982c518e554160ee9382a9ff19d496e54f189aa1472a76d1a90789143626585790a1953a6940801324e9529620c851ca94701d403c82aaa81f16348d2534382be4d0a9fdd3fb281d4c0698083caa91b0e1c0f494dea8c30eaca2dc76907954de63aa83caa6b31b5c09f94a4a6071da433a86b4831752f40c54791a60a05ec29080790f211a3e1be8e788317062c34783ab076e47a40dd5071847e090c11490fe9c1f18ec35d4a498d360aba0c5c68f06a6499ca75868f03160ebc61b94eb0d1e062c1d7946083171a3c1a9926729d6062ca0746a786fa466a188c41b0971084e315871483171a3c1d4831106aa0d4c1c3818b03ba469c14282f50cee4c0c00e91e302f2183c12b418b8d1e0ea4188884303160e1c995821526b2084c04183a9075a29241c983550d4d292667682bf18551a9e0da86a7057e2dac63093791c1d1a9e6938b9520e215ec3d3918f0342051ca8d43118d1e0d4c1c38a490d1e0eb41d4839306aa062c1c3831119da2ecc6c894050f6a1ea40da8b1d06fa47d4353945aa90b19dc35c547989a61bc4a1c5459a6824ffea1a85cca0e32c041be91f50d4e5162707cad706fa47d49ff86a7816a3a6a188c68f075a0f1c1c9835303160e1c70786a720e20c44a428d2686231a3c1e383ad0726062c1889101057e2e547b381b52a2e51e2188c68f075a0e4c1a9818b070e07ec5ca8311036a2c02188c57b2a0a3e7c188951ca0e341bc11390708d4f1a9c15f8d268d4f036c34783ad0726062c15f81b50d4d383e6098b6b18c250143da8f9f036a2b5a524c1dd29ee0932353cb951602548c72b468fa9d253aca898a49149a383ca7f951329d61a9c5248a4d1c1e1a3ca748e0f29d6544c5248a4d29e20984a1086190c1e1c4a353ce0f04c2544ca7594ed0d4e0ac2a18c38729191a3ea18868e9e6f0e9c2bd94a326a91a9e5248a4d03063d7435086a702e651d479b552782f2095aa78c261070e07741428657006253c2a92c6a910ee1864a105523a31e545aa83c8bf0e7d53b60778e0ea9d3383c34d91baa9b70e9ca74548f85a60c8a744c37d1d11206640c8282a81b22b445d8f829c1f53aca89940f1c1e3a3e16992669c1f53aca898e0f281e07745248a4d070e50340dd818902563a3c17a825705ae3b6c3079340a81b53aca898e0f281e0774a4795069c1f53aca898a49149a50340ee824d29b6523c0dd809103ba0e1c707548f83ba53ac0c5838702f206b417a948f16555036a759513281d415e70487d09d1f210c0ee81c7070e53b403c94db23c650342e18e8f1c1f53d48d3835b1c1d3a3ea3c8ac7163a05dc2908b4d028e3a3c82b550784ae183ca8391e2aa43384c1208e26aa3f1abc25c551d8f6a0682a8dc78f1a3d541e03f9506a91f0df41ad8edb234e195ca4755198c5e1732a8bc37d070e1e9c456919b23ea1cbc08a80b505f2195c1ad8288aa2b48bc9408288aa270e1ca7d55118832543e2c284b4aa1b1ea48fa54db83ba0e1c025804929b5508e2c29422aa1701d404e801501e1542626c8556a1db15e41d38f83028e528a3f3c7e70f4d05662c68e09035612ec0ac90ecaa0f020c3e855058e7e3e7c45f550385a61be419254f5818e53d2a80c6d70e8553fe107821129fe1c8c39292ef0b9953fe878946b030e00c4183802f0cae032c72f54cf80fa48ba0c5c18b29d636e41c394cf29fb0eaca7dc76d079553a613082ab2376036c34094e91cad53ce06d9376a99f317c15f8d24a85f0ac41558615257f01e497b468fa5de1a3c34a942f259d062ea7d8dfb03ba0e1c0c582d305ea53ac6dc83a929e62fa4a678d2501c23d0c36b92bea9f7062ca758db907520e1ca7cc75f079553de0bc82f4831753cc5f494eb1b72363c1cf876d031550be391942ea9eb0e1c0c980c128660bd25a9d32d0631062e5f481dd29d636e41c383cb06a60d541d783ab05ea469c6fd8d25022a02d40c9940516a61ed43d4818aa9e753ac0d88db8a9e34bbc3348f2ea9df095c12794ed80f249f2a75c3bf014153a68c69354a9cf1be478054e589c61cb2a71c4df2241538613091e0a33b0edc8ce52ef8ce24bba8f0c3b723c1537e0638282a9bb47dc43c54db85fa469a9fac56527e91d3634b94708e0b16141da87050e9953661da9472a9af121c39754d5819a15a47f754d3a1e61472a68c2151086084c041852087770eeca44c75728e549ce169948921e21c8c93954cf876209841c381dd040e0a148dd86ab049d4cc62b093308f871f0c36a48518b1e0eec42842fd86b60bf2a62c3710e591d3634b874ca98304ac1c594c081430284a629411299b1d84a65c63d0e2d53261c587610e6d478634d91e0a98f1b5c7d154c5a97a0282a4cc681293152c60b98f5ca6f34ba4a02533b8cea3b6a939c2d321e20ec439293789c2b0b2462f40a18142))))) (q (q (q (ReplayFast.packedGroup 6 0x3052604cb7705762e2a5facbef18120afc5fa54d58cee5352b0ec53f0969586e058961980fa01d40bd4b5bac320b041648b5aac332e2c15f8b60ac2f2d845c582b716ed58562628b7aac270b04b005611898a32eab07c2c705822dc2b06c575073239f2b05cb61058a2ddab04c4c516c9581e5ad8333171158161d18e72ac0718043d04bf585762fd2b00c4c7098a340298bc4c51879302660482c518d10e761ce9316abff13146d142bd857a2d6c15c8b58857b0af41618b70a72b15d41cc9394abfb153425f4bef858e0b041648beeabf715c428455f998d20dec67e55f793920aec4cc55f5aace57ce97493d8abe3007c009813cabdf158c39855b786fa1ea48c991f50e5e02d4adb55ed899a4642af5c2cf2b9157a60af820f0651579e096819aa8830ebca2052a18aca4a823fad5bd0fea17323d2c2070f4a3c120fbc5ed03ed579685681f70bda126a019d5e10065557eaaf8c2b18420cbc61b54df83be537aaf1c56509e10b760fa801f0b7a0b72af0c025003e03c23fac7f5005203c2aefc4b108c51b0e36182dc862f0b3c1cf8316abbb158c27742a582aa0a9293cc14724f1576e1c69426aaff195cabf41378aca0e340638136aa9f0e84aa75405874a5012abac3b12ae907c60f88732a8b70e141d4945aabb30e14aca55d78a060682344c1bf0d1207faaeaccdd065e33b2ae9c3710e5d574637884d30a35573e37886fb2681490e30b92429493081c52455cd8a9e044aae5c39f074e3642ae4c25b06e61f5a9f0c67727c11cae1bb872aab8f031c0cd535984921c528d9c0db23653e1e1d88207074e15ec7c393590649200e16783952aca200c18a55c58d0256baae1c38f06cd57060f0824eaa3318dca8c55bf8c7a0952adec027004203c2addc15b065156e61c083caab6f195c14352ed873a4bb2362c6c509aa0b72adac32f2ac956ce33a8732aae70eac1c09572ab63081c1d894da85df0b3c17744938a76124aad7c207076246eaa53c39b294d56b6acd87409fc356b408181051fc156b682780ff202556ae012801701a11e0e8c788bb0f05553e2bb954e82a338d47f7414d81ea5492004c15100120532ad4c6d70e21569eab391b9267956960ad87d0ab370df4acd55a383be568604a8256ab3f1b2c97c559da3721a3aacdc8bf118a4fae99693eaab3307140e3824eab2f1bfc38a55958ac61cd2ac9c1df01960a1aac8c04901a1563e1ca839b1b21096612c87a68cf3159c33c527b809205ea8d9c13f0dae1a048d9427184e249ea33cc6790e61563630685ccab17159c3398fee9dd71d4477553bd859e1ebc9de54f3aa4a53cc1a6955ca6c70ec4103958b0f72230c7d193550dae1a049b1558b874e15eca9281a101b604fcac4cf0506b63e1aa73c75729cd561e1978d90a65b0df49965539816a54e2152c2d91f0d02be15280aeab0b09bc3c65583840e1e949b581a51e0949e61d086e324f23e0a12cc78d04b2478204fc6f9013d560610782aa86370c6c155557f84c246bcabec2852af7014cabcc5e903e955de16d9090aaeb463c45d92e506b61e0aab9c261236e22fc3da8782aae3195c35e4e57874e1e9c8c78e56a4171bfc0b1920b1c821482ab7c5e9050d55b636b8714aad7058c2c292c69caf53cc72b55698c1e504aab3c3750232466a178c11905e155961ca83c4a36f0df43d49193236d1e0e1d38782a7b30e7c9ec51b7a3ea46dc3975563a3221e9a041c3b7010555863d4919aa1d3016c874532d8f52464c8cd82eb11050c5e0a38579062e4cb40d0555faabe34cc19a8d6aaabf0cc41998d40aabb0eac1e55549804e00640684eef94c23bbc11b82351ff13bbe1198a608d4b014c02882f48d3f1a7c352418ba59e3bba050c18b0ec202829abc2d32ab5062ea65818b2a924d5aaadc19305f1556600e801301a5555e014801b019d55561d08f670f4d552e2bd83a70341550e1d38f66aa4b0e9c72b51a58b0a4692a75c69b07d5163e2c780ef08ee1aa425d426784ce030c77054d38dae51baa5ac5e905f5511e20c94298b0a534a524c0ef14914d5ea0891d7a852328a75ec68101b60aba526c07914911e469ab82ae824b0fc48eb40a1aa964f0ca5a95432aaa511ca5a954b29d6028452687910d320d6c15682d703960494a924791a96a0284aa5818b1946555416a835b0396511ca758dbb0d364e0c6b581ad17820e7c526812b07121e443da9193109e36942b493971d7a066aaaad2712a95529ea538740a88f47a4aa547918af635ac72b81a101b604fc0a39447055e36cc1228790aaa7099c9a954b78392071c15653a790824e9aa5ac1b52a950c4e99683128ddb0e240c09409055a082c2e64125824a0d6c16a82b1108204d4a5a412587120604a5b86ed05f20bdc09281e510821734aa8c20b055d553e37187428ddb1c94376554da5ee4a1a0b2c16b02ca00ba041c0ef1eba4a8c04182aaaa9755240dd80a11656062c0508ca31b724e2c3d888b929d6213ca4b8da4a74f0abc9d3820f005d0c3e1d0857b1f460c3c0d0554986fe53f4a7554098e46502297bc05100a60bea951c2b10556185497b51fb87164a8a135c56123f502be057826aaa8f1d3c9c253978ad20e249cb483990721422aa2c4d50aad52de1c48135296d550e0508db8a63712ec25c847d263504e62b28138a5cb15ec1d3918f11764b92aa0c6d70a49) (ReplayFast.packedGroup 6 0x166a825d3110c7a09549e582a70ec206b43b6858d005a1d5c35b86430d0200cc94780d50e2606a43e883932696486ca1b84af1b7a329c6d4866120950a9e235822d0d6e190c346925d054e210aa49d32910ad515e15d8ca6a8ab15cc99f54378582509e1638c76a82b0b1c600532b87665692988c76d005a4c44995864317e94cae2c6870b0d5e4cac25d84b9069215343e880852536227a9ddc47f096d4cae31a86af286e436c16b9650a62300b431d846d214a47f617d896d02e61f424b6c35306920bda0b5d32b042e0ecc0b587d08b8b0e240cc85c52ab50c7e16b931e8067210c0b78086804b009400b80d2805b1db44b6802d0d5e00cc98484f91fe61ab41c384ab09621a043ab859103760394075846b0b4a0894a34831e8b4b25cc26385a492db00b401986ad070e1a6c0d6812b2c3254522d2c96d034a261a255c1c527750bf61c3828528ae0a22057c38705f900ce057802d0d3616443b6963500650c7ea4982f8854f1bcc38940af805a1a3434984b109561a6c35786ad0b221db415381bb025611ac0579415270502be1c48181015e51540cd853d0a822fd412a93cb0b4a1fd418f9438854f1db415341a58736486a016c02d034a16443b691fd0eda4c4401653f58a92154c25a51fd81da039c0dd813325324e0c27a84d123f94c460d28591006706ec9dc838920b21dd401951a5a14a127224ac5851f9d09fe1ad82d3284109f61be8ca484a313142638b30834b58d4016416d87124fd2028c0d103d2014209ac44b228503c6164891a80bb548411f82431e7900b60b68251070e1db42c88135037604aca139475080a0604016805d05ea58640bd835306b60d7c16982d5050605c40cc91a504f900b63b68591026a06ec095818104a206940148023005a3f3c07885490b0a43c498841a584a207741c3876d0b2204d40dd812b02da069435b8a8503363fe40d3c1a708161c4a0d3c12b02f506961c3862b0d620be4b0c835305ae589ca8a413584a204d42c68fcf2bee414a09ac1a5034e163412883871f9e57dc35b81ad026a12540e49549050504d62c68fcf01d603940c181c503d209fc704961d2926573202ec135018e0172111c223262e403c8a1916d089658daafbc6b11d72071424a554d8f0e5492a1ac36f031d1bb6376914d0866458a9ddc1c905091dde21890088ddb10fc225913a8b93582c1649622854f03bc118960f2c620894b2195f684a31d843b6816d0b9211dca1a86b10cde199c32b82510b2206ec09583890ad2066c055847702f65864940954d2c6209549dd87772cae0a9c37684b5005a16140b8554d82560e242b4819b272e49c49ab835306b6524c2e1942084a311dc2c681ad1f9e12d42c882509ddf09545fa4251892a07141288eeea86b1adca0a863527060becaa6812f2c5917260b694350ec21724358876d0b2206ec095817b07125954389819b08163fe22e4c5c92c3a08c2a1dc5ed0cfd50d63b686b70c7a18ac31a85912c1e06ec938835306b60b4c16b943528761fd2a0ad2b72c8e505424f565787ae186c04394790b99595697b927eaca73fe40cd56518c5618d4358943703960d6c9ff525189aa4942b27d64f15c60b0456e564f858e0aec57b564ba56e0beab24c61b276958762c68fcf04494c5e2639316aa13205c3b982faa6971314b0084c7057632a293bc5e7249d0c661d09277063112be59780bb1b511256112823082db05b431f846b02da18fc12b81e503c658c435b8657006212a425783d708da1254961866724861c4a0b6c16d297d016e02d934a9e1b15cc7868599074a0e8442c8cef1f3e2bd2838c95d058e25aa7fcc53b2c393fde2b98f0c82db12bc25485912c921db43b0863b08da1adc2f58657006205b4206905303e63bbe1eb81bb01de08c472082251dde23344c08e8512b93fce8388ff7045609047f94ff7a0e23fdc1138ff88b8b0b54a84416d8832005c31d876108da05b42f5856d2c960d441c385c50aad592e3b0863b2c95593633686730819592e00b816d00b2016c2b682f52a130d7c16b9508ac9310640958389010218ec35b964908da17ac24a840d0932066ab24c1ad02560e2400b846d02f6016c8698170a89f0e24a4982f905ee0714a2756478ad2126ab22c1a90a3509460e281c704a1590e16082c7131558c60e29630ac8302ec55a45c98b82172433f525185aa4942b1fc81709dd58f667a8e7915ed58ee00a801301e158e62628d94ac6f58dc16482bf19e558de60582c1185d58d60998230ac67257c15c895cac63071c1265433a2b245b421f900ea6170e1c98545a78b4e12d213fc38704fe07a4a1956178bd610129fec5eb27f9171633f85c509b10af615e9616ac1f03bc5fa436d86de0db41b88aeea72701ec8efc04d013944568ef81a0a1f715d49c981a0a19702f405c8ac09feb0c2496a4ff1809a51f2118c1a502f50896097960e8447088c1188225047a3fd2118cff10462432a111d0fb202a088c88a560f82423822233c09b08cd4d2e1c3805500b24d2a604d60f181158be0f58eb8ac5b493c24f42fd84c60a1c028c28500a20bf2b15c511097958a60ae851cac4f098497794b728b1523e03e807f291d588e1638b58a9eb02ec571427d81820e240c091b12c4609f4a7a5625857633e26e2c4c71b89588e1c48181236250cea198366ac4320b42cd561f8592)) (q (ReplayFast.packedGroup 6 0x444c001924d255600d22efc2df03ea57321f7c5df07de1c2c898877b1ff6113c896477b9e963d3c22f9127086a44b22efc70b0bbe3fec3bd817721691dee3858f4f07de3d2c2ef8ffb08be449c31a9131226e11843bd83d50c1640f484780791029423e84786070bfe440489a81c7257e4f24867503d849220568808607211d177e38585de8ef7136c271924f00b2425a1f7c70b07de3fec2efc10522590fbe385912d07de040c81e45b38c0e49821f7c70b2c5a4484898804907de44cc31e91370b66435c02292cb102a1dec40887970bbe479c0ec821f22021f240bc90b521f2425a8f3d1370b6657dc86b45b384962a121f7c70b225a58b489b91210bbe44c4a71848307ce203c408887d112a0fbc33185b30daa0b7c8f390d7049655e28f3c70b2262538c89b91210bbe58b4896848307ce203c43e83ef0cc616b4405923b0c16479c10e821f22021f2495f90b50dfe47ccb1043ef84da09d445090d6807f122401f83ef25d558b63859121226211048965627a24610bc88d5173a29610bc8b045af8daa16bc19d4ff5806a45cc85f8ff52221588e13a8e4aac434844893561d8a4e3972b07d16708164c148618309222d538ea719136a69715cc9a5933eac17156427756058a9a14fc27755fd8a8a168a714d04b1c5157de1768179212d57661d093118ae64c42ae6c03522f60ba489655a5810e1bfc982555ba26243f411c9016a6030e049805559870a1ccaaa9c559232954563b69530a9db1a9c97481a0a92b15cc2cd8857292722eca36d33f28b31b5c389544985a64aa20c5c2d70315500e1c287690e6d50063b295d8a7ff19cc9fec7612bdd4ee63188462933f0dd48cd407f80fe267a9b3c3a51fed219e2b29366847b08f4433408f806e023a252c22b094909f61b7827ca76f0e7ca0141538246054a82cc38920b11a86073955284d31a84134539186c200c432b834f05114d5e2bd9390a0c304fc830530b812a4eda934c3a119c51f461b787d0a4a315cca4985988b4f16142d3518b87360e5c1ca8cf0a1b70f5c0e39648a19b400422190149fe70dec3964e4f82c649a202dc1331de6393c02d4fdf8266512476a4e4f87b2393a13ec37904f937be5d58f831789374e6f78dd30a4e37326f7c52b0a5a37ba7eeceef14c6149c52f4eef8a5614b454347d1a9da063a090c12124a117162b985750ae22f9a2d2c549096d12b60709604863f46e442742a79f3e47d41ad918a845b338c67f90ed19f1069e070946c810b03e407a80fd1fbd00ce2a48553097500b62c2851c804b1db40d38025006600b43ab8591037604ac984817b010a1a04356869b0d2608b402d80230b4a085c7f9422d8d5a08b402d4085870e12e424986b707ae02140cd82812929069e0128033005a164435784b907ae18343b681a6835304140818fdc834f1ac435781bb2c5e043c93841718a8a57f2012c025026605ec019802d0b2205c4357869b0eda1c4c0dd938309ea06a412a90a482e304cc249905d09e50096019802d0b220c7c0d386ad0d361a4c3b681bb025605ec25682a7004a05840b191e31ddd009609583890d261714448819b004a55649ab81708b8b021421444ad82560604235846d083212b425387d10ad21714250504b803a004c0674eb9a22a166a0d3ceb9063e00cc01685910d1a069c25c4f0d8c36173275cc31f00661644346802d092611b41c4812b0336088c35b4e0b9a36149c6904c53991643b465047d1a5860bea18fc033005a164418f868d8eda06ea18fc6af09720f5c82e8389063d125e2ba87a70f52463c42c841d834603f42cd410f8396043a18fc63d0e1650e4b28431180aa1022153c4770ad2126c7f792b72199088e24c93fc821f0d6c16b93fe815f1f2428d405b870e12ac75c82f903d60c7a019c033054e1ab4357858d005a016c05787131d724ee4947889121e658fa057c02d054e00cc02d876d070e1ab425586930d361abc2c6930902d63fcc057928f096e54241ec85f12ab64c7ca3c8222815f00cc357802d0d361a4c153930902d63fcc02d87610eda0e1c35684ab0d1a16340c1875707ae129c3898eb90dae102c0f587d1263e1bf4921835328f20be411181951e1a0c4202dc3870d5a12ac34686af0b1a060ca5f846d083a08b4253805b0e263ae40f5931f24861c8c16b82f9082a02bc24b828906aa49ac08787d0815f016c1c392c3015e0a14705930a806700b4a0082a7005a163486d930920961db41f595090065088e1118c3f0a4e3102111c52d0a56314a019d4e10b1a0fac25c86b700663fcc11196370a5a303c1608c3284474c5ca8a82810445436e86d83870c5618d438586b1097612ac2a6943904c947f602d84068be307ac2f842658b9a0994a2c504b8b1a0fac31d84bb08da412c8fe555bac6e1dde37690010eee4052188cc17058230ea153c2a7062200b4aad86af0e264ee444890f3265d556e188802d28014ee620593b8aa4316ec21454018b1a12ec825c13308f90a9e188858d005a18ec23683f7026611f425d86ad05f64294153825488fb153429f84f2862300b482583110d5a163425d847d07d612e435887610cfe17b4389896d08161f42188c6ad0b1a12ec23e83eb21b61ac4188846d0bd619fc1c5964d2586006402c940127455456823907d01e6403a8fed2c323f94f2e1c58738a697588446153119e12) (q (ReplayFast.packedGroup 6 0x43dc70d842d1c3d27be392872307ae56324b3c3d7248522864508f2d10fe21cc3178f3c914301c412a80711c26228479884331e0608744b390551e89259e3578f4e91431c9439181c507ae21cc79e85e92b1921ce03893ce9017112c960473da47604421e1cfb3087e388a0fec6e31e923c841848ed080e301c40fe873d0786185c43f86058c0a3d842218f9887870f0c7c0844d1ef91f0679c843b1e611cf612587128c0b111c2268f58878710ec181c4371f310a46148843108763d82148cf81088e3d520fec1770496091478b8f3d1d9208740fe8f850c0e05e47d987ef1d5907f612582451e2e01c410e817703fa3c5c79e8ec908560a442588fc70c0205e47d98ead0f4213ec281832b1f950a4678b8f3d1d920c241af835906460d8c155803307ae1c943918541038a184c43f85cd1f3a3d942f690b11f8a120c67341fd85360c0a038c24b048a01c410e8291100e3cf478b81fd02ee3b220fec06f07d20c249568f8503fa0c0e4f78fc680e30a4491d8807048a08741ac835f0c4e21c48e78177064601c42fd91ad060601bc19d92ad1cf63d1479c84ed09623cc2181c7230a921c842a78ebf1ce23b1c1818ed107863b0c28e80730e124ab43088ecc87871c942a983650a9215040e283d70c2e490c43f85ed1d823b2c76786891d890c0e763830b0a6a07fc761829b09623b32038c24502ee0a4491d8ebb06062054785807124c50c0e0bb82451d763c0c1af835906460874148862710e647bc97a85490a9e0c0c30b8f211e26147c281830d013635d2181c3c310fe3c1c78f83031e420c3435f86eb0a063c4a181c7230e420c0c38443c38e461c842f985f710fe3c8478387091e3e0c0e27d8f1309be14c214bcf0f00e63df2148c86f10160914125821d0c4e3cf478b86051f0a4b8c1258245043a21bc3138f17101618147c287c104963f2c3028f85048a3c5c7008f3d043a1c94391835106b2071414d829705223f1c30890f71f3a0c0ca7d8fb310fe3d9423183c30b9a17b47e286891f910f0e38c8721146629bc1e1873c90ff1c9439181c507aa17bc2e646898bb2137c24183e68c0b092c12287250aa60d942a48541038a0f5c43f8f650c0a3f2c92185cf0bda3ecc7e28fc909be0f9c2418f9c8c0b092c122887f1eca0f341eb8f171e7a0874392872306b20d7c0e286d70c0a0c2c19288a10b9a173c2f68fc51f921afc3448fc712ce27be14c84b11d19259e78b830b0c0a01ec10e81ff0f9a213437584fb013646aa344c29b0c8a1a22450cf1706160d8c1ac8613055a3f1c14d809b19c921fe1eb8f171e7a1c941b185530e460d942a483590a820d7c0e285ef08ba490c2e68fcb064a184c18582ad1f8e0a6c67248158bf217ec785479b8d5a3dda3c5cf13235a3a2a2efc5d50ba63dba2edc5d510fd16be21684830bb6498c000923e86370d6c18d44a3871615749a344138f52464c41682fb831a220a154c47723f1053e11084a2800718f4001410186120ce43f58101100e1e2a080c7ed0fd649b440385ae80bf0c244f7405b80b2012e027817a80071c2c001804b00b2013c2158f3f00be040402d9166820310f4227916080bf405c80984352019012e001842b07de1c2c080804b009a004490895a50dfe10ac008840b05f613d402f82a9082644248708227029d104e21584412302428c87e960f05d2139469742a9806a5734a3382331831004602f8010829f13d48a99157213a0ba407dc4e3183d000e385800301f604060809005202e110480941018202113c224914a8203454c222917681f71c2c31a8003029e10ac20480fb202e459c08086b9096203e48424101893245dc080905081f710ac31a84090e16000c0a782a9089e03ec24c8fe081f718d41f7870b22c23ebc2ef86b9081603ec11f84b12182519c88983392102018c3f5829908250aa6385900d0e160aa498c8fe085531c2c35c84b11fd603f4809414f829e10d421e9012829f405c02dc43922ed000e385800300be016a085c07305364ab43cd82ca80bf017c8a9842d22ed017e207843522e5016e001870b20ce00468a09167088245ca001c42b0006016c31a924f07de1c2c833884720c651f4887907b22d6411402f8077217a0c2400888a1055200f411092d480230fbc18481bf0e16411431a822722d600440fa82a9007a4b52008c4db05be0e1c09994492142259c085801080b7000c21586350812493c3858499029e0aa445095790d7251f402d414f8856000c0a78635081212641f7870b102a09b4833884720c6443c8b5916900ee176417490bd03aa0c249524815885618d4927906728fa38a487992988ef725944b5832f12c1053e1f7870b029d0aa677f8efb08be43aa0a7d067108e089c8874003885618d41f7870b029e1dec21a8faf1f5a45ec2ef8815006a0aa48898227000520561198003908e418c03b90c128ce1404001477b8c6a102424c83ef0e1646048bf85d90ef643f41748275108e418c88b80770442430c0ea919707d11dee7de8fc1055255e488b82df20c651f4303822700ee421486182992465053e385842b029e4144a3e80f52109053e21a8177029d081682780f52101053e305870b218214040a78301257e519a0a7c70b0c6a177c860917b1f5a3ebc1f78003046600d415482272225000e0388fad1f5e0ce43f687eb0f7e201c10283e9029e) (ReplayFast.packedGroup 6 0x19c0388043037e3a8c02b8291089609b413b93511ed1112e1b183511eee21cc4358bf70d5a0a220dfc043037e3da43cd886a837f0454021843f052201c439287230e3e1c840e2865700ce3d942fc85d10c4621bc2ed8973188a30f43308bf70d6e13dc225925d1ee206fc78344f7852201c42a0871f0a9e07ac27b83c31edd176e03388728b6713e425b41bfa476201c1e781bf21a216cc36e86e310c6318c32c8c5080cf010c03343018c124fd2033c40f1eee1abc9fa4043887e0a4403887250e46071418080430bd2226402185e900ce0a4403881c5022a1c9439185410a9e13dc7d3886909ca25dc31840438602019c0218115087e0a4403885410a9e13dc2ed85f9187e42cc8df87c48bb73e747e4848309ca3122180c0670522176c7d083011f3a17e461fd1d309c23e624f7cfb5150a229a2edc067022a5474207829100e2176c30e8463187e13842728fb88bb7019c08a951d087e103c148807113de22742728c3f12ee118c2ed80710e4a1c8c0e28a850bda18c473049ef80e2121462484e51fa621ac3558fc8915349749fa40678a82153c2778066913b01c47e98a851cd522662418c3d12ea18c2434cc3f09be3e62033c06700e23e9c20782911f32137c61f881d8c76118a180c6b11f5d019e180840f103a120c03385db0d564fd22edc5e9052201c43928723038a3f4c2ed85cd0c1e182478d90551fa1176e4bb84df1f69019e242848300e20a444398c3f07c20f8c0bc88691cc2381403388990bb521a60388a851f8a21a47154873881e118a435c40f27e92076038843f12ea0a4461e840f0e4a1c8c0e284630bd218c631885cc8f9f01c424184851d5e2a1471f43019d563a84207829100e20d4438f835f038a547418085e905f23ac423183c28603103c39287230a92153c180851b1d6613fc4bc8c4127721732180c7cf0a020c0474b86070f923a723e7d51d081e1c9439185490a9e1f3c28e87c91d3a21ac2d98ead103a21d491a486b8e4a1c8c30585cd12ee137c75847cf92f231042e6860b08c50c06391872109f6140474b87c91d3a01cc93190f7103a0c0443a8709246a182c75647cd8c76501a3e0c1791d5912fe8fb8686889748ec392872312e6173430c8ee31e0d0f0e6228c3f0d9e3072148c42b05220f0c40b844b097e10e42198f58897f387c2168e1688970a4421583c3102e112c70d88731ea90f0e21583c3256e10fa1e1c4bf078601c402b81332af110fe038843f150a154c2a0849a887f01c42a98541087e469225fc5410a9e13ca21fc36306a23a6a1e1c43f0522112c7138f85087a0f0a21fc2910896492c70f843f1ef90a462258071009a12fcabc90e90f820a447c247c180e212fc874804d2af2112c3e082911ec91f06218886a897f1f3c03a85490046112c39285530e4607143e684bf1f0a17a44f785cc897f1f3c03b844b1d8601e478580751d0601c42a9854906b20d7c3e081ab045e0c241918b5f01c2301c34d84be8f9b1f3c16f835900ea01dc03c807106c60d7c44e843b0f820c8c789822f1d8e0fa418487cd23fe0aac19b82c1180d1f0622587c0913b1f3c03a854900ee01e422580710aa6227445489ef8c1212fa454c35906c60aac7468f1705323b2478b835906be38ec79e489d8f9e008c3928723038a21fc2e685e91eca21ae2178fb28f9f10ac03891de8b5f16bc3e78f81085a3e623e7c441085e3df22d7cf551eb210d47b0444b8856112c2d7862f80e24e4a225c44b048e18ca225c44b08a2114c3e782430c5d2036454889c8c5f07147b085ef18323c3c43f85f30c4201944378807081e21aa2d7c2471142389a0f3ce2f1c220d8c1ac82ad0456079a225c44b07ba1812225c24705033e742208fb2848f07142f489ee83cf0a6c603407180e218bc12381e70502186c43f85af0896389c2248fb28897112c2238e228b5f385c7b284531ec10a060f382810c5e091c0388e1b1f0a114c7c041e78502079c4068f7c83cf34bc40685af0c5e071460c85ed03c2079c6ba480b80c6202a6bac5530a8203fc07c849b1cb249fc7434d2f901a0a0431781c50bde3df460cc7250e460f5c786480d820a16be140862f048e01c43928723038a389c70d83d70c3621fc2e685ed1c560874718862710e2473c70b8e230d12387a140c62f048e01c410e880d1c4e17e46978e230c4e21bc91d82811c2e21fc30c8e3309fe48f2140c071101a387c317824700e2203471385d51a5e17e410e8f5309d621c44378e05239e48ec2d782810bda38aa140c5f90e4a1c7c08885af000238ac6e48281183134be317824700e22034713843b1c4520363178247101a18ca60cc4810cfd203621f85f900ce087440643218e461c8430c83210e11228670f844d1c4521ae8d692ad1f4a3df42588e868f9f174c7d34633820a3e72317c07104aa18bc0e285e913de18cc45087250e4621fc2e6886b1eaa00e43e78873888a3df23e7c21d0f9e1c2c7ca47cf9e163e3c97887cf255e076a435c54906b21c841af854f10e600e42198c19064a21ac3208a6f142e1b8c28d8a6290d73c84303886b1fb60a6c3578fd4983321cc21985410a9e1c2c32084ef14be3f0426f8fd690e721cc7b8870b1eed21ce783821d25e21f3c40e90c91ec118ce43988a100e2071471385e90c6621fc70b89ef183238cc3858e369833386c708821d0616)))) (q (q (ReplayFast.packedGroup 6 0x79e54581e714f5090e1cd83c4837f0284501411186fa1ea48c994d723e903a61eb80e914ce0444262830b14ba22fc42c81e70486297c7fc961d0d021a5c34d8a6314de272c0df83a50e8104460748a6707ae04442ce859b048e15bc2ba857114be24fc531815d263904461ea88590f520444353811509ea297c14b914286170df41ea87a9232647d472380b529ae195c24f8a5c860312142418e88852f1ea48c986a709ca220a074c0e914ba156c12140e98312006c1ea8029090202ec068829714be1dac82080e920a10a5e1ea83db2c150a4634b84b4848f136c0888fdd10b2166c2b785752766057449f424387b20f549d2849d0cae08ae05a8e8881d3137c27080e883cf0f541ed856109dd06fe2b785750ae64ecc49f93f714dd04468c987a907aa220c353811509c613d452f407187ae0f54227843d22710176024941e808758c44b5403f84ea08cc91c4005838a1c8c3928071052200141ea90a50bde43a443f82df00863e6479a805d09b64b0c01f8f9d02224974829411187aa1c942a983650a92150478781110a46490c70f885d1f51044678782411efa0a5c29a885f1f5218447d2405d80863e64002887f052201747ce82470c16183c7be829710363ea202ec0431e6a001443f85f305223e9c02e82410c4901760218291000a21fc03890e905be3e647d385d300ba3e94438926d0daa1afc7d486170c323df47018f0e80bb184c30a86111efa0a5c02e8fa8807f00fc00240fb8df6146a036c4ed1d7d010e002887f0086185c30893f480874e04021406784560904781405d8d7e4b8493786d48087010c002806d08c23ecc02e8f8510fe17bc1ea82910e4a1c8c79e806711523c5a036c00500e243a495b813306a20d7c17c4067844e14d482a8fcb0c223f1a02ec00508ba18ba021c043000a21fc2f783d500e21c942a983650a920d642a0835f038a041470d8e13048e306492186131c4e38441928e330616079a021c40f0e4a00141ea87230bde22a4002887f0086041420783011c4d010e1488043020a3844717822b20a9010e082800510fe18441488e111c6601cc4368e12807f21fc1238300800b00fc0828004807f010c01f824727ea1abc7ca403f8086017470d800500863d547c281111f12120c026843f052201c41af854f038a00fc72a80671e1608ac25289751d0601d40364067a7ea01c4033403f8baa00fc07a80fb1f1613e4741411180863d542ea8005052201c45428e552112473c43880f51d0603ec27c8f8b0bea187a07dcf0b102a107a02ec00500e2071402e80fb022238ac70b8a850bda112c7028c190bea107c708411187ae001421f807106be153c0e2804d00f604441f3844b1fa2090c732806d1d2212940df8f1a848704441f3844b1fa217540029089239e21c4148861f0bf6090c78d444b87ae001403887250e46071454285ed183217342f986131cd23c7420fc22b09d50f9e1eb87250e4607147b48f6d0bda184c2e64111800a01c40888f69150a040c72841118bea001414885d50c3e21c48e7908907ce044444e43e780e2154c2a485410a9e27ba088c2910bea00142ea861f10e2473c81984df07ce05e43e740fb80ba00140388fc5150a040c730405d800a0a4402b805d01f63d947e48fb30d1220443cb817702f23b247568f3d05d643e207dc1111eda3dbc14880710a82153c7b084ef083e3c1c796822f10a63b040ba8f2d06a20d7c75182f905d603ea20fc00500e213e407e8e7e8223044432b86b7048701c40dfc69b1c81044600284830ba2195c21f829100e215042a786b702223c7c78984ef0d12137c0df880f189216b443e86bd0eda198c1618da0822308ac08841bf8d12473c43890aa822317ec2e8862310e221bc8e7880709621e2c34480fd1d250176002843f052201c470b848300ba11b461e406d815649d4017811f02ee044a02bc657290d0016021829100e21c941b185530e460d942a483590a821c840e28f7d1eb20f5c1238f9d00ae00147d085ed2682306492185f30c263c3c1568fa91f4a08ac14d8ee7182e302c437841f100e304437181fe800b010c7be82470cae1adc02b81c50e461c940218f7d07ae184c2e681eb048e3e7479a82411f4e3d6414880710c4e21c443a91cf255e40cc75380050bf617dc7878fa90f923b1440581791c3d00167d38f59239e3e742ea83cd0a821c7c2a78f9909de4b2c26f800507ce315460f86592b3d015e0218f7d048e3e7421f807100da015c7d0406d8e4a1c7ca1d405782223e9c7ac85410e3e153c7cc84ef09be31245fd866118a9010e02b806d1f3a010c088c2411e6901b620793f500ae1abc7d74057808601c443580570d5e03f474a84f91e4e089c7a7405780ae01c40368483090a04447e28a851cc10446435805700da1214088406d90d6010c207807100da03f474684f91e2e08a471384631fe101b6435806d0223103c2a98549096e010c207807109f20444029844b048606fc708444b8456010a0dfc0751ccd04461158e4880db044402b843f052202d41b183510512103c0368fc504ee118c654411180ae21ac14886ad1f9a01b62fc85d51ca5019e2a985490b65015e435805700e213e47838043044e3cb202bc40f0aa61692021c43f0522010c0df8ea300ce3d942fc85df00ae3944311886f247601b495e8e7e80db01b40884057816a) (ReplayFast.packedGroup 6 0x52a311d2230789184e3a894d88c1318244654611a31e4f62304c0e912a90a461eb83d90b160a42300c765270917fe1d993c68ba304b42e845f78cea474229ac67323a10f6e1eb83db0a6917a61c795b28bc70e3c987421b8ace086a2efc0110f9a299a2eec12d2bb5176e16985a48ba30f541ed95e28b5f0e440cd45ad86fe4cda2d2c38b05f1167e16983b52a6514d62c4962889ef46a48cd44eb87520c8a252c8f514ba02fc4cd448987363fda0dec13f0dae1482078c0110f9a06f400880f10f9a06d451943e791d624547c1890483e70dfc1d783ca81e303c40f980110f9a27e20f9c7cd03ae00441ea83db14ce03a40f988f510ce0f9c52f848590b2464c99e4337894a16620dfc3d707aa207447a40f183e603a40eb83d501e2242c4828571037e201441685990a4e4f4447f41bf81e203a400888f5048e23441b8833706665592078c011035a06fc49f824701e106fe0f981bf07b63cec24284891fba149c12382c912ed12963e68fdc89130e6487d8147066d12160088a63048e0b244bc41bf85be075c0df43e794c63f7472e4337866e0b4c3e680e9002249c447a433b876a540a19bc011066d07ce00883d71c9e07cc19bca17048e0b244b441f387ae393c1f3837101d200442df801b07aa0f6c19d833714de24541238867130e2a4c1999565100220148c9882d267a28340959383035a07cc4ad95db0aea0fa4541433b86e203a40eb801107aa0f6c533890b048e219c5138a8b2aca20048c9933d037d0cde008833706760cbc19989f9048e258a19dc57306e20cea19bc57306e200441eb83db066e55943ff918f11764cfc36b929b0a421c4c09f91830c7624fa19bc37101d20cdc3978657072a00441ec83d50666121412388f5270607744cd86612c8e2972242c5730b7e006c468812b270606b40f9891b2bb63d9c4ba885707d313142cd433787ae393c1f38011115a22e43c283e9090a0ccc19b8a6f048e261a19bc8bb0ae60cda242c8bb231e0f5c72783e711d628bc2b9933f035a1b5c49a8521027e460a1f4d565078a0e6c517433baaca1ffc45d8337a67e1b5c244424b80221f34519421b87b20f549b6420181d224520f3c55d0b021d4c2d141d787ae0f642bf84b70402008c01481b327ad06f607488f480e30b3c178403f8afa1472008c011037a092c21a803f03ae0f5435791490bfe06f41258435007e075c1ea83d7085601c4b1381e70046006c04e8847043a05dc0bc91052172426c10d87a084970f5401f83d7085601c400881bd03ae44640f3802300361abc89f809d108e08740bb8179220642dc84c821b2c0500fe0de80710856008c00d842f088200fc04e421b837a14ac27d83d507b6129425f84f1154a1594074848480230f5c1ea801083af0f5c1ea81d7227a113489c41d7887610d48a241bd80e20f5c1ea85ad043a06f427b82490436441c00884f70d5e1ac427581d7229d086e0de842d043645bc1ea84f707ae167a10dc1bd00e216b41ea84f7049210b4888821b049614d410e96230f7a201c1f48177217d086e88e842d2251075e32285ff03ad06f61eb83d5227601c42d681bd221a09242d241bd87ae449410d85ad00e20f5c87281f907aa44ec10e824f037a0b1c8b38e4b0d5e05dc3de91652176201c300833a837b05dc0bc90bb213e0c240de82e724060cda10dc3d707aa44ec2d680710496458c2fd85d5224a08740bb90bb2572086a2d6c0710856008c00d809c8b4b458c22191588b3f1ac4008453587ae0f5445e803489ef13dc8a1843122d913de21b842d229913ae8b8842d22a11386376843d08a6112489e4461885e10ec801407180e2118225fc3d507b65772252ceef152e14a4545448987ae0f6c83443e78b160f9a230c3d707aa11848009009085a403a230c3d707aa11841eb83d5228610cc8ac448587aa0f6c29585291216429c47f430b87520f2ca2d837f121e4cf447243018aea0e7c75c42018afe3f3a074c0e90222079e1eb83d907aa0f6c00885a10b3e16bc737855683af01cc14d820082230f541eb811103ce075c074803f0882113431e913c807f01c41eb83d5002244e4223915b049609248918035221601142f1830122be0a6c30086b122ba191401f84bf0f790c061eb83d52272111c8ad86af0021075e074807107ae0f54008821d086a10bc21d91450496092401a910500e6075c357914883af06241ea81d70d62451a0ebd2ad0f961efc43d801b07aa00a42ee82750c8a075c331903f09020342038c07107ae0f5424241e781d21224263830b09120c040f395a7037d1226185811101d20f5c8ac8433201e10c48b6824b006a01148948249043a05dc7fa430b87aa450c1eb83d5227604440748437087208741eb83d5002240048a68249220e01cc30386af0d6245448a7829b11564ab2088c0e90856008c00d809d01d20f5c1ea8111061612162338ffd086a3ffa233c441085e401a185d00f07ae0c2c216900886170f54800411181d20f5c1ea830b02222164038859d08c3111421c913a80e31124038411181d20f543d49193022247d472380b50cae127c0468974861703a4046897e822303a41ea8111061601c48a1431f863e4912225c2970d1d10fe0e081c30fad107e1bf94fc87cf0f5c1ed8e3886171ea48c991f50912391a14bc0bb25cd091e1eb83d50c82119a074c7cd01d1)) (q (ReplayFast.packedGroup 6 0x3bb403a8bf104ea09cc100421b8c66389a100ce610c063f120ebc0050bae174c77a414f914211442298f98822f3c3c2268f1280ef001470682751c5501ae002807700d63bc203bc27504e6399203ac00506c60d441418603061501ae13b8e4480c7001477f8f4f00ea38dc11c80771f9a175c08b814f1f2a102c7e08ed308a6018c0358f2704ae56920a7c005047a3bfa08bc71500ef1c440088f4f000a3bfc392872306a20d7c3058635000617347eb82f705d227d203acf4f000a3bfc1b1854906b20d7c2a78233029e01d403c807b00ee3a541558f271f2a3b4c19182990612045c7ed85250a0e33aa0a7c14f1e4e071c0eb94771831075e7e085490a9e3e540eb82010436146c3e482490e2d086e7e08f9503ae08040028eff1e9e08cc1908fdb09fe4d6462042019f2a3f047a780051dfe0d442a4835f0a9e3b4c28e850102f23ad417a82e71a95075e00881c70e4a1c8c21d842f1f9a3ddc30785e70b99053e7e080051dfe3d3c0bb8ed304023e540eb814e840300447698f4f06120d641af81f906461c9439182010c2e1c5c0018635142a1732100ced303f23f040028eff1e9e08cc2a4854f1fb6147c281889f049e41820ebc4351f5d045e0028c0719ca000ca77411187320dbc24b818e81e300441d8826105a643c4a35818727221a94017948f2b0103a6211878e81470d6c1a682f480c300442f68468804700440308592803704ac99c401185221f3400d88570022075c2ef80a30f2e008c47a85d104c60cda011c01b10ae00440eb85df01461e5c074859914d612fc1318fdc8037006c0eb85df01e2463c088839b01461e5c0d180db0045044600880a30f9a24fa078c7cd0c61028e0d680a3022203c425f890e8223004407487cf0146060c38f8563281d028e00d81b30bbe0f6c0518fdd048e0b244bc852712ed028e00d81ad03660a441ed82010736177c7ab8ff710ae218436b88bb0f0a028c1f383b302b64a9c472836b078a0cd416088d126d6237a051c1ad03660a441ed82010bbe006c7ab88590f52215c45d85d5030603a40889567014627f454d939d05820b2438f89a913b625e499d919c8223175400d81110f364e7416082c9134e275cad78976814706b40d9829107b608042ef801b07363fdc36c8f5710ae22ec7c185d510c21e1408588590f520dbc0c7918524a21c742659567022e4ea432580a300360dbc0be939d05820b2419c87ed0efa0b443c642018bbe2a7c54985270bbe08048e58e5c8403245400d836f0402063a00dc01b0495080605a818907b20f541488201252a086a0ded18f1176460c0de933e87af472c7ab426382221252085c36f048501461d492a680530ebc3a9402382220f5c25c401b803612941c0826d077e04442e385c30b7e0f5c01185cb0eda437c0da81b1101e478c32087f50c120384843907b20de0afc085401b894a0e0408885bf003600a40da93030cea500c3b482630702014440842638c7a07d41314811a1ce0f2a407c4a507025572405c57307d11f2e3b292088f8b29841198237043e43fa3d0c76d0c761c523cdca93150e3e0c50f45d58ae615c454f44a582220f5425283d7036a555c77244a583ae177c3e685d50222129433fc76d0d71129633f87cd0d6206d4008801b0052035c252904e8e7b15cc9ce467f8222171c2df86bb0d6e1da433f44df800a3ba476e84df1de91bb63bf872e86170d8c3e54229a18a08a47f6421b950602ec48a41118222075c2ef41118d020c2c37681a50d02044418586ed04361cf451d88f10ae6486c2cd833d0f411cf610d86ed06161a040d6873c84371bb418581110d02086a39ec1a524360e9c49d46ed82221f342eac4c5098e2972185c2910baa2964376876906151bb614881111506131414885d514b2044400d80290dda413c0da80d08ddb0a442ea8a5902222a0c011802901ea02ec8408915035e4f5a318c01114dd175634d8291058227b2185c1b50401086e0d881b50dd906fe13a90368223044424083d707b20f5410d86310ad2591c24e86ad229645848bc87c50bf217540df8035150a08748da91c110de000439e421b84360444148868104020c2c074921b0f360e9c0d8860886170a44100857302221a041ec83d5121e486c2cd833d07360e8442c88f111d6464c39786572a5a23fc3b6830a837f17540228237238104461ec83d504360444b23880b098e03a40df480b898e1f3e3e68a6a8223044435586770cae086c14883d707aa1f3c263846314dd1f3e3e788c30f72202c4aa94050d36279a405c7cf11861ee445f91930e5e0dec49194050d36262a3e7c5730d024d543a083a50d3624aa088c21b0cae19dc08887cf035e203c40589b5058e294a405c80b0e5d203e10d86570cee04443e781af052222b445d880f1376296415c949713d9203e34085730e820e6c1d2869b1391202e1b8837b13311f3e1488681122a243c46b857306f61a6c39788df115a0e9499441118d56086c2c8811107ae0f54263846314d51f2e00282848f8b0f5c1ea914b22c210c48bc47bd86f209dc0c747a1a7c62162100c20115611e6e52981a515611e5e2b9857512b51e2e002836306a20a123a9c38526f11bb62b9921b0b360cf41d3885911964f8c4a246dd86fe0f2a344c1470a19190646f80e913cd18c61ec83d50d56591a317c5970c4b20ac42d414b839e) (q (ReplayFast.packedGroup 6 0x1940e38001183200141af835105ee17ac043803900ce152438f87210a9e1b5c20580371a9e354437f88431eba4b745cf8c7d23223d0c45680db109e53ac6a340378816021c01e862710ea4abc01b8ecf05d23afa01bc263006e010417481791c61010613181791c2500de01b9314807b098c002835f06a20bdc27d861d0e3e3bd401e8531108a194a01ec4db2a4e0f0a000c06b0c3a51640088065007200042a78553000a15242a08edf007a01ac03381c70e4a1c8c77b86190b9a173c208403d800a13ec27f85011dee0c8475b4001802201ac0328033038e18743928723000217ac2e686190e25000603585d700ca00e4033861d007a3d047c48fd30bf24a34174887110de1efc91d871303b213b40008ecb082e13ec190403d80d6175c01c8067007a01bc13185f9251a21bc43a923b255e13b402081731d7d0106174808f1d9e05d4718403d800a0d7c1a882f700ce09d41858c7c807300cc033806b000a154c2a485410a9e3ba479c85d7047601047c0928d10e21efc7dc80772556075401e88a70c0600e2020c06b000a3ba479c8dff0066019c03281c70c3a0d4438c871f0e420d7c60c80870bd63ed417b8fb900ee35446a787290e261bfc36b840b108634b47638f5d25ba0e841828b9f18fa09c47d1403380ce01ac00280331dd23ce47b0823b211a001477480451e7208ec2eb87bf00ee076201cc2751f6900ce033806b006600e42eb80631e5a3d5411d85f9251a21c443788750f7e48ec957804109da023c7518ec102ea385a031c0631e6208dc2fc85d71c0e4a341018e1310de3a840ba923b00d9018e11d92d300c638c47038f8c80c708ec90a92d300e900e600285530a9215042a78edd1dbe17e40028ed90482381c1018e0d02f23a62019c06700ca071c03580051832021c2e784fb00663b748e28e99000a3b641208edd038e30643138871239e018c01c81791c19018e0028edd0b9e137c1f6403380ce01ac0318073032e3cb40a78f4500664994726414f9e5a00141b1855306a215043568f351e820a1424d8275090632a2019c2371e8a00cc2fa905e80e70194043806b0c3a00140398257260a1bfc389407380d608ec03380731ede485403ac1791d6101ce00283510a820d7c2a782e925a60bdc2778d4909c605e4751406780d61814031806b00ca019c002835f06a20bdc0e3861d06b21c840398ee900ee053c60c85eb1f6a01d413a8c890e2653ec3b586d718f632141e08ff6829f0c0c7c04073887611347be844d0c3a021c0398fa50e261bfc34d884280e71a040e38c190bd64802033cf39089a3cd2032c06b00e6053c035861d000a01cc129806706a2150438f872106be153c4b78971188a311c17b81d70e26307436b837703b60f0c36586cf09de01d45fb819705d201947748ed70aee15cc73191f10a5d065e70981051e690196002871905d20b8c6fe8e0d1dae17ec0328e6310be065c438873b07424be4462825d0ff5076e0eb8067000a3d1c7188ef51e3e00dc731827903b501ce0bb8201000a01ac30e824f00ce018c1a883590e3e1c841af83230ed601cc6138c45188e07f46218c2f0dae51541b882f7118a307408bc7852b6901ce03182010ed60d641af8323000a01ac30e824f00ce0d443908605022e01d42fd93810dae0bdc0eb862110de201c0ff821b00e6308c60d8c2107423fdc22694948437001476c83091d6d07fe5f98c25057207fa100c76d00c507f63908c4706b20d7c1918c270a92153c28f81fd188101ce03b844d00e501de79c82e91f7101be7c682e91e6101ae100806b00dd01ce79a82e91f4d01be391806300de0014392836306a2092c10d85e70bca0a142a7854109de001438f823300ee01cc11a8ee91dea3b7422483c280e7153c2a084ef0e3e3d1c03983c2846b08d413a8fb51ed23f4c22492d8846b2fdc5f882e91ede11247dc4077846600147098e0d00ee3dac7184233800a08d470982331c19086e3918725049600141b1835106b21abc11f81c7296e1ac43b682850502086c11a8e0c850358cc021423f80221c8c392862b0b9908d60028235047e3b62125c0112c625462039cf391e5a1124709406f800a0d441af82f680d7080403185490a9e05dc0bc806b0092211c385851f2422098c2a785490a3e00141af835105ea01bc14080731dd23e047638f1304963eea140c0051db23afc7818f491e62092e10d885480e70d641af8323000a092c75b8ec31d763b4410d80732461092e002824b1e423bdc7c7821b0c0e1fba125c30d0a0634c2037c0051d423a7474c8e971d6608cc037923080d700141af835105ea018c1b185530a82153c14186b100d61284125888b09e2098c63e8c8107be3d847b784e31d45098e00282631db23bd41758e9884c7492417482ed1d41092e2a0854f0a92154c41d836306a20014141835f05ea1c7c03584a1111632ec63f8ae709e2569c65a42499bb62cec6a895a71b9d091e5e78abf173e08f6ad38bc88473183c12492be843708cc10f8f028403001410d82012b32093c03c823900220d7c2a78177012a044c017823d1cc2040c7ce423d81563a3407e8f9c847305e410d4201843600147768f3d0466080411c823d183908e611c821a8403086c0028eed1e7a08e4100823d85ce1f0211cc00506a20d7ca7b4201800a3bb479e823304020a047b24201800a) (ReplayFast.packedGroup 6 0x22e47f9402780420eb401383ab124e247c496825b06e60ea44988393059e0ebc4ab871d036a231c015c17d0f5e4e2a013c02107560ebc01389b7057627a2013c17f004e00841d481b500be00ac15d899080bf0aec4c6402b8e3a05fc16781bf00420ea41c981912b92500402f402780420eac013871d07520e4c00c802b038a26244f189bf13820dcc1679401036a275409e88db019e4e2c05c81190451064651489b12bd6281206bc02107560ea41d783ad0726035c0c889b1155a28144a88a29044e278a0c8c19100420eac1d483af07261c6c13a817f04ee28244db8a2d13d20ddc12d82cf0fae1ed419b427784ea064401083ab072609dc4c481b511b6125c9c5427784ea09dc01083ab075a071c17293552b7a0a7414d906e85cb09d446187b9280909d613b81910e3600841d583a9075e0eb41c981c7038a247c49689571262249c1bd8573059e096c17288ad0e5e195c1738741117e572413a8ef885cf1a0435c42e591761e343a0829b1e4509de1e380208323035c021802107560ea41d783ad072626ac553894d1446277c4ff8aa104b60b3c1bb817f0e3a1e343d3938b036a241a06bc765270a0064013802106921cd42b380d70056500409e83ab07520ebc1d6839300be09dc5048a2d12ae27a453f8911151e0dcc167817f04b6064405f81190f4e38f43c642778056006409e8277057626fa13bc71d06e609dc4a089471262249c4638191059e096ca91427786e61c740bf827711f6275450d8a7304b64ef213bc17f06e61c740e2827713822864473825b032202fc08c87a705ca40a213bc17f06e61c740e282cf044e236c4e69567023202fc114c7a72b0a40a2113c2cf02fe1c74ae481bf8f6a501202fc02107560ebc1d689b7131a247c4c489a511a6545cab3402180420d44a7d40218392072c0108385062d0086113805f037e18f431d8020837f071c0e2849c80bf017c27540218032008404e405f87920e0c02f8229038a09dc0df42298032009c067422780be13acb18822709be2572113c37f008658c41c18019004e0b9c13b80cf038e071413a8229044e40ba173c383038e0724466897b27161e9c8c781b1122e15d40d382e689d707240e583178a920d9a02fc0312362017cb1884df038e07244ae82bb05cf4a244af405f87060dfc2808019004e033c0bc8177037206c427584df062e23344c0896512f6245c02f91f5073e15d407e942a80bf071c0e28035207240ec816902b05ce017a2a4c0190042009c0c080cf0b25141e1c08019039207140138819095513fe2be95ec89db1564126c76b0b55010e27b81c70396071428381b902f205cc12684ed149e010c15f82c5138a2654942876b290613fa276c1b909ee13b42a44507837213dc2838a4f0a930b2428089808a0f13b4283852f8a0225aa283c4ed036606dc28381c703920afc4e2876b0a5e13fc1d8928889db06dc2a481c7038a0b1c16082c90a0223344af895d0ed613b44c194db2b6e0ec4400877b0215152616481b30a87140448b44ff94aa06cc49b81b711da1dac2838a11059e15044b584ff05e228fc2ac85a30afa49e452245418ed6532a298c57d0ab2168a297c93711da00640e280270b024d7c79589c52b7a034451b80e10176406c80c82e72039141e0dc89f1059214044b044eb838e072c27545018c7a566227fc331066a284227bc7630aba16aa277c951076e278a276c58126bd13860e381c92b321aac15644df858a071c0e482c9057e26544c483ab25110c5e4ae80b91199077e37a86ef00c64ff20d4c32f062d01861d88261056206041c6836705b20b6c03080c1018e00ba07fc09503be0932042c08503523f9407f902088cf02f405d8af088c313843bb846708c23ff225fc37f29f5129615894b701c5127612787c512b9125600e801301a1120e2c28419251d11a672181a0882f4f4440b8ed4848b091495f441181761f42205c71b0fc10fd6974819e829b0dbc45f88c30f521ee40a6818e87db14ac1f3c4c70b390f6e1ef845687b346442a6935687ab50a425c813f0d023cda1e1c7030e0200e219bc575034d0c8e33e93de864315cc3bf933c86171064016406184c20aac8d7806105050c1613080c101ce4d4a181c36f09ee042a14cc5870e890a463d491a10d4d0a36351869d00710a0604b8093005d09e639a853b0a861d248d8807484e31be47bd426584c23c648dd4263ab2a4ff41a58349243a1d1c348806284bb1dac31e86ba846f15ec11b423f8f4e22b411f424b87ea032424e423fa3ea391c05a865723d508de1d3918f117654943a0823581b61a0491b42238aea44542cb418b84461ce2008c011031508ce008944e844b0044132410f8022043a10dc0110449059600881648407004414642018022573a0ffc011274d07f6008869e82b300440ac41db80224c6a0ebc011263d07560089056832f0044420416780223822071c01101c5053e00890c6824f0044a1f40d980220362047c01124e501de0088f2e80eb004470c407380223dfa037c011268101b600892ce80d7004437e40678022059a032c01123b5018e00893a2808b00449da40418022049a01ec01124d500e600885cc805f00440174037809e01ec22e84290a46152c20440338ae61bb2000c001043a0194035861d0e26569410e85530a9216cc9fa400180d61874389806b0066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6430c8aaf0c5215fc2d5921723aa14f453e89e51cf203843d3918f28c6067c54c813f294918a630c875d155d18661cc817f07a60f4438e857b0c52068c30c85388c5315ec38e817f07a60f4491440f782fe0f4c1e885390f761ec40d180f7031d168612683cd079e16848bb915322ce117408290168c4711ec03246218e3605fc1e983d10372182c29c87f90f6208fc3478a388c3b06e452043d588320f5230cc7b101ea50d2307c3d3079e051c285883d0f764f62305c1b7037223ba304c1b711ed181e97d88248bf7162498e40378c2e00da0f0c1e10c6e095a0d5c0e3035517e6130834b05b20a148d78053005d0ab61d88207055a0d6c7c345f59b8a379a297c52f1571179e40585dfa3960b9a010c5650302106401045d78b0a15940c084cd0a364a74010c425000248b423f80208bab0f441e987e08ba70ec49b2446587e215840968867024a18a426884cf008a030c14084648ba318ec23645cf8102227a151c221054517362b9857517c1172e33b91c68b8f1a5c33a86b88b8702846a642b586a60ad2299c57f0edd076629988451145010617687c303b10086010804083bf00840ef43c180420f02140c02105010a36010828c80c3008403040f1804203c2008c0210021089601082248437008410d45c18042259a0b2c02102c9080e01082028403008410041fd804207f20acc02102b1076e01081da83af00840eb41d5804207520cbc021032d059e010816681c7008407140d980420362047c021011d01de010807680eb008403a4073804201ca037c02100dd01b6010806c80d7008403545b380424b42033c02100cd0196010806480c7008403140458042011201cc021007100be010802e824b4fe42a681248927157c12644158afa09d2201c6972955071645d918f0af607140d04363a31e0cda1b0c13f2a810c6e8c788bb2a9607169998fa282eb078496e414f8c76000207dc4150806274200cc4930d36010c2c28019099a0abc07d9305015e4c7207dc6ff07624b1c158831b069a0d841b1814e808713342c2842301f5006607680e7003213b424994910d3616140ba86ff008601040dd876d1e2905d607680e7003213b424994910d3613342c292c70a3655ac05788130082170c0ba942106b60d340a7d091029e18d4389417586b20d8ca104043899a4c1407d94128033524434d94b706ae0d641d5854b02ea071476a8043003105d62c284190c7611ac98e8ff902ea465200cc5c10032102495081ba892718f4321863d0c921a6c37895990b66133424993b103b5170e1d581ba8b6718f434d85b30d7516fe6f58e7916ad16ce07680e70c7a56642d980418aca01048ca45b38ed61db455540afa60a02ba2d7c63d04ab0954026824e8b270b649ad45498de60b6c1934543899e0aa2001c71100061c5a297cac9267a2b0a283c39b0ae656b2280c28721d2127a27cc0db027e50a2277c119060513ae36b84e18ec21c42131c6ff2ad5077e3a781df04c50f261b583c883ff0ec40ff44df8ed6383a125c56904950c6e1a9831a82d713e40b544b3800a4792255c5590b55049e1aa812684e31d64138449d8cd64fb203bd2ef00ed0f26197880283ff52dc0ff41db8b0a076a1e1d61723f905ae30a816a844b075c112427f86a609fa093c363024d03663ab80d88783161c1e1874886a3133418543178b0a53aa155c3910ea21cda132c391025a48849cf84f50c06009a0e5c3af0eb60aca0e4c26127c1017e3118598804300841a8805e819f1314180405f80be033c16082c90a02257a0e3c71f2b8503be05d8e88819f017c4e282bf0a5d017e010805f0782071c00c81c9038a0c5c52780cf04ca12ac1438349071a02d4155927511da47d43d386a901de11dc25984b114aa4d5c49b40cf862e293c0e381c9038a195c067867714aa28dc1e482832a92072c456918f117606448f089368397072c0e2872f06ee50744f843c9862e293c1b4838d0e5e567447643c180420d460da850680bf00841a881c7038a017c33b83ad8d36099202fc1c503925524141834900bd0d4616481c7038a0eb41b8836b06a226044408a04875b07141c684ab0cae0b241a880cf075a017c1d883c10a0226044b283c7a1ea574a1e0c50113050eb6067865703920eb41e0839b078a20048c995d323c225421e0c1ad12ad0eb60678657051e0f041e383c9075a22fc8c995d3130213bc27043c9819e0f1c2b983c9036e25321e4c1c923c10f1e4c18957076e13821d6c1c703921d0434082ad076e150a13bc27713450e0e167927886a30e3ca7f431780420e3c33a84aa85cf0dd473c40218a02008483882c9058a2652172c41902e10ade29390fa837f16040df429b8b024da213bc7ff231e22ec0c842758ed63caa114c32f044f0dc48cc872c837f1d747954191aa4a3af49aa413d822a554a06bc5730e81033e1dc805f838e072494440278ad616ba010c1cb038a00841a4802705ea017c01083ab09be257c15d895c80bf05e4b184027804e1c6c06b802107560ebc1d68393019e017c4db898d123e26241bb82cf02fe15ec39688ad11761e3414a874080bf009c1bd80cf0a02035c01083ab00be26fc4af82cf039e0cc48de8ff280bf0adc067850100420eb448b805f12c1033e280802107560ea44c889c1056e259202fc0d7004e05fc38d837700420e4c167825b0ff6) (ReplayFast.packedGroup 6 0x23a40ad83b3254e238c1b583c5066a0b04467936b11b9079e0f38493089603cc53c8607231e03cc0d6894f02fe15e4a31850913c1181e2b583cd07a220a441786070cfa123c32b91d08c0f03cc1e683d3022a04b42748a888a1303cc1e983cf106a08d428494451551112e0f38493089606b44a1817f0ae20f4c1e7859910ae20d411a95fb15021b5c2f5c75120c9112e0f3857109261314225812d00b20f341e983d10b2e3d7c7ad90d488970f341e8844b004d124e2f581b5092615c438d8149147213141e983d1035a165c49c885702fe1fe20a4c5710b6e003c00583d30b6216a42da83cf06e2194c1638599067e215c42c8835232657ec285872f05820c340a4879d0f3e1e8c43d88871146198c37384c50d0e0692249c1b5092617ac0798a79149603cc0d686190142253c33e817f0af21594303461981e61c6c1e683d307a206b44a7817f0af2183c4118a2510561d342458619155119f607980b5017a066c1c689ac8c3303cc2618a6506e21c6c1e983d10aee18ec0d6894f02fe0b043fc89e1115a1cbc304c6570c8516562bb83d3079e1b8c41c8f82892717ac095812d01e61654544849314011656096812b0c3204542b886530c1215c41e683d309d218e442c84c50b29186653a849313f517ae53e80f3154615c426283d3079e165c42b88352bf61b5c0d685eb12a5181e0798a890c0e28020f3c5350c3215c433e865303ce17744d981b5058e294233ec1e70bba06d40d6867d1271079e0f3860903ce18bc0da81ad1272124c49794310cfb0b1c490462f835a254a0f3c6190ae218bc3078a2b02fe15c42f586d703ce1c7437c8aae8bd705fc2b885eb0e3a2abc2cc8857231e0cdc43b89e48c5f05fc2b8862e8ca705fc317c3d107a61c6c86e461981e62a8c30c81ad129e05fc3178a890c0e182a317c0f3036a17745258629858e26b230cc0f30af2185a303c71b079a0f4c1e886cf0c0d185e0d6894e8c1306b44a445eb8ae21822206c3d307a205fc86e43918ae20f4c1e795fb03ce1e041a1935c867f0f4c1e885990722215c1a0833f0ff1062e0c582a887230f4c1e8805f06860d1486e418b89a2059a02cc3910ad6062c0138059081a17ac8e8460b81422802304c3d307a24372225c0b50c5e122a11ac3d307a21c742bb87f883cf0f4c1e78652835f06bc4a541bf82fa1c741e983d10fc222fc0cfd5a90e7d03ce0dc80f3037e28e40cf823514ae182c22581e714a106fe0dc80f3046a06fc52b419f837203cc11a8a57033e06fc51c419f837203cc0cf84c3146108d60dc80f3046a28e438e80f3033e28c430581b31272130c2bd8608846b03cc0dc871d07a60f4430581b302fa24e42bd87f70a72230c3dd9355046a5492304c3cd07a60f440be80bb0c51112e1e683d1089513c685486a6847f06c44a142378362256209ec7a9027a1a9a0c3c477245a13340c38185046e0584212931c846f019401783ff09e1053611b823e81e705343b5921701e5157630e82978a063e8a079c297033e296c53b824d0aba157c2ac8a7d11ee29d4294869d02fa0dc438d83cd07a60f3c1e883990af203dc41187f90fc220843d387b508ae47d407981a2829b0a5c2be86090c2e053413a84f714f9185e2be829704ea4dd454046098afa09d4304414d852e06cc2be84fb04ea05f41b8871b07a616c42da83d112860b042bd814d0fc24d544068618852f0a5c9ba8297033e16063ae85810d2e419401d85a31ff2185c9b74493879a0f4c99e86cf248d0a5e0d9867d09260f4c38e83d1052e05fc2bd87f90fc21ed43d3876b2a4a036c2bd94a9034e237434d92c4852f067c4648297127919f60cf8a6d036e0a5c48946538baa20da14bc4c3052d10162bd87f88027101c20280132a4119060bf83d307a24d8425546318e3a0f4c1e8857725fa3e0a2c1c6ff1265067e2c1819f036613dc4a945838e3618c40cf864102fa194c163863b0ed6160c33e869d8366250a33ec0bb2ae23a222c1c76b0c7618c41cd819f07a60f4413a856f0b061f8449088bf268a5172335c7a92885194e0cf86530c62067c0d9829b058224a2329c1b312b119060d9819f0c8108ae1f893d32c0a195c115922a8c8306dc46443fb883200b4a11942909a6135435795df03ae0fec0b346338e5e195c9e946318372067c0d98938852f0f341e882972951067e27b819e8c534ad4245461d82fe0f4c1e885390f7606822d0c8af2a2112ae1b889a287eb552c0d0839914ad067e2d0819f09560fd430e875d0b020e6438d817f07a60f443f087b50346036c34b803a8c3b16840cf83f5036e12ac21585910ed618740ecc3990e3605fc1e983d103b1187638d817f07a60f4448987f90f4e1a3c90b8a8083b31f840ec88bf0f6a575c99f41d986e21c6c0bf83d307a21f840ec861887eb12ac2b7857b0af2187454e8399036e244c3b584190b56485c29e88911502147406d868f027e0fd230ec57909561d742d591d50a7a1874310c2c113b1187637b929c895712ac38d817f07a60f440dc860b0c3a295c2c086210c521fe43d3868f1e5628e2314c579148e10642d586971ff118860dc860b0c52187638d817f07a60f442bd87f90f4e22b435384e3110512ae30e8621095606e4314c75d14ad18862bd86208c330e642db85b1117e1ed44008fa303421f1c4d1419f836e06e44868a5106de)) (q (ReplayFast.packedGroup 6 0xbac32b87bd140226b42cf8ea9144a0ccc4be41af8362253a0c3c561030d052620c84772a1d01660798059029208d44a781af15461c6c0ef8a950af207642ae8aa883b31d5c079805912120764544814903be2a540da8a4b046a253c0bf83d107a606bc551871b0af21fe4456852914ca0f341e7933d298a2804271812b0e2e427422d90a083bf03cc02c81d9151206bc5518235129e077c55483f3115a4cf430541df8eae03cc02c81df01e601640d78aa3046a253c0bf83d307a215ec20588bf07ef56a47d143f382fe0f4c1e8871d080908d60798059035a24220ecc0f300b2242430b805907e601640798909036a292c0bf8235035e2a8c38d856502920f341e983d107ee29e433e87f90fc220a43da848b034e130c4f093ef03b22aa21fbc0f300b224240da8a4b046a576c31443f381e615e42bd81df152908d60798059025a24220efd375155106be02c80f32756242208dc14727b2487c287405980b2052408d88f30a56240c9ba89130a5a23f400c88dd0ae61c7426681af0baa05fc46481b1058223ba0d7c3a50ae6016445f87b50e7e0cdc36b929b1191046e02c8149079a06bc481852711fa174408d81df0136117446793d11ee6238c3b688ef066a3ca20efc05902fe23240a4852711fa18ec11a846d11ee0fdc26280d91f56244c3b6949511dd046e02c81af1206052429385d1023608d447b857111fa077c1f4411b8c7610ac1e6800f000e16c42d4845d07e6455430f887102f21e5408d909c87e701643ab87610eda244c48683f311dd174602c8149035e240c29388fd0ae218ec1e7846307e223dc2628f7903be166a0d7c059079e10649ba8e4f122623a438e8573074216840d788bf119217540ae83fb1f2108d602c81490a4e23f41f885d083bf216442b83d307a21f8411a871b1226077c486462f929214b449e45d781b6079e2a392fe835f15cc38e817f074e18742ea813f117e531c29040598292079c02c81af27562a34296852714d22a642b9871d07a60f4420c8e4f14560e842d088bf0bae1f822d0c4190e821cfc34086d70b41175e0bf862e80b3079c0d781490bae194c548852d0a4e29b454e84190a6a18ec02c84628ca705240d781e72a8e175a064c0c3019200ba303c4250059175e55785b5951a149c30341e7835e16d49d58aaf03ce4dd43a68757153228ac0d683d3079e254c9ec81470f6e1e04a59850e8b6b06bc0a493ab0c5e15cc38e85950aba2a622cac4cd0bae00849c6802c835f06bc38d814907a60f440da85950ca605fc2ba87f910ae1a742cd84c70b6a18b234ec5750e3605fc2ea87b507a20f4c3fc88570839194e2ca81ad12b21dd44a5852b127a190634b940a8b2b06b40da864112b224e42ca83908c8315d438d817f0baa1ed41e883d30ff2215c20e82670aea1c6c0bf85d50f6a0f441e987f910ae0cdc20e8a5726e2271a20ec5750732107230cca9d0a4e2a422dac465146115761e983d102fe4bf42ae41af835a06ba20dc41b008906be0d781490b6a1864295864102fe24f40da812d12724e7c31d8943098a5252320c5730e360f4c1e887e1117e15740da83f3127115761d3855c8c3306bc4a58619036a291a30cc17f07e516d61c8817f036a0fcc13343919296149c4a44267948e149c52041af8ae61c6c0a483d307a206d40d68775035e290449c852d02fe0e9c30e8a310ff21f841c8813f10ae1ed4095812102f6166c19b9525050218b44e380db04cd06be1e683cf07e605fc4a4852d127a18eca4a84c51286161420c84772a223d44ae881ae87e70dc41cd85730e360f4c2d885a90b6a0f443fc87e110ae22b445f82c110161cbc3a082c70d0e537495943918ae61c6c1e983d10ff21f8445688bf267a27cc4fb94d328a90d0eae88463035f0fcc0eb414982920e440d783430c3118b62628a38868719042b9871d079a0f4c1e8850921ba0d0c7fb86d7035a18b43ba82c1058e24a4490946f03923d6c44787128c831c7428481ad129513a61e683d309d118b638e81b5035a142449c4619835e0e440a486188c431bec1094619836a03cc5258617073618642bd817f0e3a16dc2d885b50baa187445f87b5267e1d04a92830d103e4b2437546198e3a03cc0d6894f0af606d452593ab0c822a8a249c54b08ee1c8c00093f9008a0fc431641e78aea18ba0d7c391029203cc9d5849303ce18640d78a950396292a0d7c71b26ea291c28481ae8c332a640e58a5083cf079c303d3751531079e0799375152a079c3ab894b1ec618822cac2c10dee161c44987571e0224a2249c3912756124c557450987a60f440bf857521b9124e0798aa903ce06b44ac440d8eca1d3c52b4391872223bc0798909081a15cc38e83d307a243740bf8492872303cc484840d0ae60e4446482c705822354a7088dc881b244c0a493751205079e2ba86528293079c0a488ef081a124e0d888c8881b079c07989090ae205fc2068913046a438a206c17f03ce052447780f3121215c41e983cf07a2166486e88570e3620d448695fb0eaa1b5c0f38149288223ba0a4c1e701e624242b881490722244c329890d081a112e3a78fbe87231c74206414981e6079c48488c90292244c1c88805105a3d5a0a4c1e701e624240a4890d0ae20f4c1e7859910ae20d4afd86d70e9e3c021c8c1e7119203cc48489130e3a0e6c1c885950dae) (q (ReplayFast.packedGroup 6 0x14e43dd80f30e42001c27a80f7067a0dbc1ba837d0c3a2944503813f0b5a28ac9ec8a99099a161c963817b1daa147403d85b30bde00da07bc4f500b205f41e883d3023615d43fb88b7000e03dc32b8e47054629f41f8879914d213342958a98854701640be83d107a6046c2ba87f7116e195c72385d510b2166c07980070982079e3208a6881ef016408d857507a20f4c0be85390f62063c05a84f508fa175442c859b0fee22dc0798007240a03dc7238a7d098229a42c586970d6e116c25a40f780b2046c2ba83d107a605f429c87b1031e02d42ea88590b36121c0ef8a3901ee0e8c4e791c72716268207bc059023615d40be85d510b203dc2cd41df80b205f41e883d3023615d42ea88590a721eec20e40f3800e046c2ba81bf00b205f41e983d1155e1c6c1be81d90a721fdc2ea81150f6222dc42c818f11061cbc2cd80b529ae063432b8a8126622a42003c00701e613342b1876103be57bc9d887350b0e0d241a7874b0ca20f020efc761037e03cc26d80070e4e077a079c1e7033a01640c480f308ba06fc206426781ea39ca0f3c11b03ce3efc28441e7800e046c2ba805902fa0f4c1e881e70a721eec13382a3067a187427c81a28547046c2ba805902fa175442c859b07a20f4c29c87b10206063a0f3c007079e3e4c0df811b03ce0f3c7c983cd1eea13ec0df85b7001616c415986f710ca0d241dc8fd910861cdc3728f252586229477e90ef05463d32133c007033a01640c480f30376072c0df811b03cf2a44296841914d9001e08d800703ce112c274951b04cd13a60ce8059031203cc22ec3bf0375112e0df86190235079e0ce800e823b1d84a0081bf14ae56544d7838f130a0b0c4dc400fa80201640c480f30375001e08d81bf0a12079c00384db023614242ba859910ae20d439381bf0b6e0f4c2d885a9079e183cafd86e7113649b43688fb6800f016408d8509068215d42cc88590f52466c31c8857106a1c9c0df85b707a616c41e7844b0c1e57ec373889b0f2a49b400395671522184c50e40078b6e0f34007800707a616a408e86d309cd112e0df81e788962a720dfc1bf03ce046c2b9805907a60f449d488590b361c740be90dd036213a422e862f074e03da22ec1e7036211740df83d307a2046c02c93a9117e1c740be857321ba1b5c7d1873f07220e842c1445d8f42079a11fc7652ab106fe0f3811b0ae601641e983d1275221642cd871d02fa1fdc45b845d0f625004274919b031e045405a84f10e5e535c32b847d037e481411f41bf80b2046c2b981e7074e1db40df44f18aba254c1d384f08abb06c40f344f180b2046c2b983d307a24ea442c859b0e3a03da274c1e700b2046c1e983d10ae64ea445f833d0e7e1b5c3b68710891f18ac03141e7823615cc02c83d307a24ea442c859b08ba1ec4247849b023615cc02c83d307a24ea438e817d21ba1ed445f893926aa1574a92954b1f461a0452380db027e1b5c0f3448f891e046c2b9805907a60f449d488590b361c740be90dd08ba1ec445f84e90c5a131c9c58a31132e513423b8677138e4fe41d285a104cd13a608d857300b20f4c1e893a910b2166c22e87b10935123e08d857300b20f4c1e893a910b2166c22e87b1091e126e0819434891f046c2b9805907a60f449d488590b3605f445f8a13074218c42638a470b4228c2245c11b0ae215cc54e445d80b2046c0be83d307a21c742b9853888171c3c31a9577007109e6a3c92090c42018a03ac71f23f648241c5853d0a7619b4332827900ea0d4c36387450d22018a1fac11b15222a7429385e913720fd454085670ce61cc21fac059079a0f4405f92450f5a1eac4158833091e13a432b81192412282a146d3d11daa17bc38895310e2e01d420b863d0d16127485241df95222abcaf784e10cda19940d7c6fb0de200e208dc0f3035e292c08d82c113c1046e07981df07a20f4c08d8aa90e3a01640be87f90ffe06bc525836f07360f1430580f3051a253c0d78a4b03be046c554805902fa0f441e9871d0fee230c99f86d7065e0cd4512958312f90a3607981af1496077c08d8aa900b205f41e883d30e3a1fdc461933f0dae14e43dd87f90ffe042c14683f52a4a278409f830d01b628943d2925b12fa0cd450041df81e6046c554857b0aee253c54a949103be27821f9c71f030611dc33c958b0ace19cc39b855709360d2426984d500aa05660eb8158851b016407981af1496046c554839b0e3a05f41e983d10fee14e446187bb1f85077e07981af03bd076602c817d07a60f4427841af81e606bc1e883d301e6046c554871d00b205f40ec87f90f4e02845008375031e02d41738a79271626b429c87bb280a172c4f041d981e6046c554857b035d046e08d80f303b217ac551411b81e60a3454a83f3129e15e41e983cf0dae1be408d8a2487e703cc0ec8eeb15450ebe1b781470af211a214cc47724550a3607981d915461d4437b858701e61d2414c835306920ebc1dc8a4b13c203cc0ec8aa30e6a14f4363873301e6076455182b9135a19ec14642358cf61ce20ecc0f303b20fcc53c858f046a2782202c18b07d50fce0ec805901e60fcc4f091d9063e26b21f9c0f3046b546c0efc2c114950766079894f03b215e49ba8a9483b30164079951b14960f441e9871b02fa1fe43d386a70732187409f88ad0ffe0df4a6289a30e5e) (ReplayFast.packedGroup 6 0x6fc0d8951b079a0d0428e82bf078d147656a82cb18b90d061a08b92879b1db4a6543c795fe348c165c575074e125c8fa810301ea55320ecc1b5037f0f340dd83cd0baa06fc34d93ef03b20dc416382c916fe33245fe82ad192643d4ae9865704ef18f432141d9851e36cc5218ca1177e4e846db837b058a08641d38c35098e03f46cc81a30c7e1ed49918642837f17541e681d905920b2c62c8be3014235640e48371071a1a6cad78d8b065e4fbc6fb90f504ee574c99e81f90cae37b41e492dd025a06fa165c1d90baa0f349f781c904c20b24165851d06e22da462e8c4b1016215c43087830f0a0ec41e2954318510b2e34d85c506e2072431e95af0596166c262864317aa37946bf8657078d0b2e42c91930c12574a0ecc5d504c207241e68db3177e368c2ba84c50b36215c9f7918f117636dca9293550f06036c34083b103b208743c841d984c21e0c1d88d6911764d547d185fd231e5494136828f186a0b2ca8287dd1a7e47dc1bb881f0c9a07622eac391079e175416082c91a3e3044a6a8d0f098a18f42fc94951a4517e631e87570bf117561e68db319f22efc19b87b5231e464c42b85d48bf33a9483286970dde01bc35a45d59b662efc2ba85d52bfe166a1e6c1ad079a53842fc82c715d6331472d8cc90c5e525c65b46318bb218622fccca116520c7c2fc43cd87220f341e7cc71058232821e6c3cd05820b2457f8d1f18220eec691862f1a1e347c69183cf0cee15cc31e90530d02141c3a08cdb117e0e1c76d8f9e879b36cc67c8b29057e30d41dd93a11b6e18bc6d186770f1616340c1863d2b460f342da932b1a7e062cad38daa8c5f1a3c1a7d1cb101507161d881c50a920d3c86d93348c5b0dd40c7462990161d046f186810eda5212310c337231e215c2ba83e88c3f0ffc27a461d9baa4f4c6ae86cf1be1027e0ad809f0df24daa1e7c39b079d186600b92b28c2f06c45a68be303ce55cc6fb41e78ebe079a309cb350d36383a307cac515d6240410c8b508c1715bc2e2875f26bd14263ec8508894b129428445f9a92e368a2ead4310bba17522f5c59b2392213a2eacd3f267a36aa153c7a9054d172e1c08677036a0f2ca7c8b4d06aa37dc243c289090e50121b1c5cb098e0d8a2e8d51b0b89172e2dc83370f6a1ea49c59515195916e6a8a8bca86c7166c9cd885706c62dfa2dbc4c7273516d61c3932b04364cda1e6d4d516520df433b8cf9074a11dc31e86b70d021a4c90d87412a7a131c45f81dd1b32464c1e68d3e84bf076412f850a8b67545c34745b18b6202f405d8aea8b6332dc05c8b3e8b5b15d43c383368b531daca94458f8d3609722c3c687110e142a2c1c6d5112a13a22aec723240d14e60ee91888a3b0e6c1cc8be6802f21f4285400d802e493a003c0070019142e00388268a13001c42544f9800e4be2278c0070b7113a60038848894b001c3bc448b800e1dc2243c66b0f691176081950c88b70e0402c444b8d9e1caa206c3b7030619dc1c3826125de494ca04878b019601b4a3584a487eb040c81343d38d82578426c43d18eba51ca069d05d09a2065a02ec05d01a649fc81a43cf872e348a1e6c72f267a195c9fc8daa873b0b3c1ce43c18fce0e7214ec4c5292e378a083c29d020d0866003837b074e166c90d885710b222ec8c98fa31fe61cbc35f85fd0bb2196c10c42678eae099a088c11101ea040cb064391858e58921a7c8bb1f461b5c8c7954b027e0ca410792e505b203221a2c2d31f3d0d0615f8b68867f19dc913433daa36348a187cb7f05762e4a17fc06f0bf1005e00b84d885ef0b4c17b40578066015c92842b380da0ac2151c5cf0d65099e83286970dde3a9403782250c6a1aca11bc06f235d079e1dc95b883bf463c788840283b30e9c38e817f231e22ec187878c837f1b5c27a946f102d06361c2946082371e9c45687bd1c8d03de1d387d12aaa50d2079c35525c901463da88bf1f46552c36b813f00a101663b690de801701bc35b4007801606fc02c811b02fa0f4c1e88007091603cc22590dd0e362abc3b083f481e7002c0df8007153a122c02c811b02fa0f4c1e880f314da14ac86e871b1f7e1d8455740f38016001c24581bf00b203cc52b836f023605f41e983d101ee1fe43d3811d90ae063c081859a81ef002c0df871b023a2aba003c1bf0016001c0798a5729220b044f540758e9e01d2007c7a710ae22b48fa94d70b35002e1dd8007800e016408d817d07a60f4400580f712960e442b8818d0ffe1fe438d800f12a50636003811b001603dc4a5852b127a0e4402c80f312720dbc0df8959031a24ccab2832f066624bc48c8ed503ba26bc9ea89210e9e250c18f8952831b001c0df874d12b103de00380f68017001c005894b01ef06fc9ba89588017016400380f3127206fc08d85b700160f4c2d883cf0ae2397419f885710b220d43d4850b2bf6461418682ff0f46228c37340f3aa36001c0df8236800f016408d80070a120d042ba859910b21ea40c7834504cd001e079811b0aea01640be83d307a203dc003871b06fa14e43fb85d50f6222dc42c8883031a077ca8d8a40800f03dc07980070b6a046a07bc0f70e3607640038a9926ea03ca0ecc0f70e3603cc003811b0a56079a07bc0f700b205f408d857507a20f4c29c87b1000e04540ec899f0266281a07bc059023615d41e883d302fa)))) (q (q (ReplayFast.packedGroup 6 0xabc8c788bb0f0a313c10391831f460f141868d8287b31a6c2c28573098a202cb06885701b606f48c88783055e109426a851307624c14985802e823f13ec08f83d9058217dc66f43d98582001c2628cd6823f09b427d82c1002e17dc68d839b0ae60b0468984c51016583442b885b01f222ec0de88210b42103c1ed8d08802f001c262801681c7535403081ad071a038c182811f17422e8c262880b10ae22eca2a86d705ca2e7c29683d90bee2e9a1ecc3710066183ca4a42e5a5760e3420c8421253a1484017853d02e6571a08fc2e5023e0b245e984e516cd0b962e584c50c11047e1cd8573267a1b3c16488ad116e08a42e888bb105a1d0440586812b5e2eba071c1ad0a39033606080e280c303342ca811f019a0e9c87d813f1fee1b5c2a385210ae6166442b88bb231e49443408e7301c2036c1ec82e500c233da1ecc5470a42334c030d2bb26f610641828001005e0644030930b26090b961d390fb027e3fdc36b854724a21a0473980e101b615cc2cc8857071a0c842c280e925764dec8c885f709a633f4037825f860a038c8d7411fa9aa033408f8d3d1a7614b440585851a720f6442b411f819a047c1d3838d0b0a120c182825f1b421314405921b10ae1a048c788bb23225494aa58fa30a9a134c26a80db027e1b5c9bd80e9005e01bc06391ae84bf0334136852d04be215c42c918f2326549499e80db0bee0b9212fc80b1b2a10649d58e4f04be369a241c58519ea33dc405852d10ae0f64679411f8ae6069c2fb8616819b06b45ce8775035a2ef40668bb90a5a0c842dc40cd835a137c2b480cd2bb604a40b9811f0b0a052420c84831fde1484ae881970aaa193c37d87f489bf137c2dc46398832393a314c2d9038d18962c2802d271a146a311c0c1005d1876a3c85f10df61a4c07445f180de089431a85f087b714b41ed401781fa54947a187b50f72464c46194c52ba64cf49aa86bf0d9a19149598a710bfa005a003c575034a166cb06885710b2218406f91930f0a22ec7d1918f23065314ae984ab0d7e1764aa1800685cb0e9c6d38daf098a202c29685852436215c6ce868105ca464212fc6172a9604fca9280dd066e097c6d08d3b0b0a14b499e8d95115a0f6620c83d884bf0e9c262880b2436215c42c88bb23263e8c36b85fd0a42097c69e852d083234e212fc377267a1cb43978a3d1ace1b34365865904bd12ce67e8cd319ee12cc67a46178f6a463c8c988571016184e6d38da1267a34ea307c63d2afd182e42c91932ba60b0432b8b5b1d522e1a304c80b10c21e14304811d174d18261cd921b0d020dac1e282c9065e1824ad785f71769182608e8b6c8ba358245b384850b35147628e85b9058217422eac5f717d917462fb8b968b9717dc5ec45b98bee2f0a28ecb5b0a3a2e741608b868a3b14745e285b185822e6228ec4df05822e3c272c4c50c7a525226fcbbd177612ce99e91c91015125e2668561265d12460ab802e881b00f41b340b181620584a11401b871a006a1e7c1b1022d0f1e62c82c519890e4682380f520f90d8ea9b90b0822f00ec27b8116869f413481f84e520550d0600f8428822f0d3c0dd81171b660b0468f94e106810d3e08b8db3007617dc1a0c2c71989018ea3990651d4a0d2437780630e650a7625982ae837f18ac359411b8a5a0f7c2cb86250921045e14e81bb037e046c08b4125a8964fe4092904b0c45046ea4b811a853b00ec29a8116837f00ec3f88117822e0a740df80ff0b620d044058859058e1ea4a1a8aea86830b1c65b41bf822e0a741b18341058206fc687834f29510d8e2fb803a853b045c0f3803b023652b41638cc883cf00ec08ec7610bd1045e01d81171b46159c33987610e61045e07f8b290076131408b8db72742179c9cd8d3f297a328208bc03b01fe3bac0dd40ffa75600ea071c0c7005d00ee01d80e301fe331c08b81b5169e4e2ca8d8df903622f941d3849681ff038c0dc803b01c603fc20f8d5b04c20eac6fa81e71bf215cc0da81b1169e2f941ba8783074e125c08e40ff81fe045e0dc8df481ff34840d88be507460e04a7c8df90af60cdc8c787b910ae230c31440e3807636d416082c91a42316c2c7803b1b6a0b1c66382c11a4209841648c5b06c637e408b8d8d054a3c1410395b101fe038c5f24117807636d41b18df9073637d42b982c918b60b0469082c7198e045c5a781bb06de0a742cd885910c21ea43c28e79078a378c197840d1ab5045e0e48de32a0a202c6ad886106d6045a1b1c03b1b6a0b049f78d20868353840dd433da1b21a641dc863d0eae4f743a386ef00dd046e1c883ce8077046c0dc803a8413082404895be83b318f4ad1403b823607643b5857f0d36093426f803b0d760c3e2e78ff883b3046c2a081d9186a0b0460841d985920afc67c41bf96520b0457f411b823606fc0ec830f075633140da8b4d29fa546c0d8834d1bee4e2c72b8be2823706fc0ec830f083e1db40da81b10c16546c19e83412736517c08d831f1d0a131c07e918f0cae16e4a8a95250c3a37021a0c28f0c1e131c309433d95d62dfc1658cc8861f0c3c66282bb1a3d0c3e0da834103620c3c165833d036a0d040d885d106c50d0657582bb15fd07660df81d906822d341e386171a3d0f1e1c081b129f22f8c6fb940501421ed46ac87a905ce37843b685ca868306fc1c094fd03b2) (ReplayFast.packedGroup 6 0x260048183068600042a58009068613349d6804300324dd42c2800702ba08bc94d931d0dae1bc442182252b820f2408f83c10ae612421e0cda91a8a2cbc6b78cff18760b9c167833107810f261e48573267e230c41696130b350f268c583f907b20f2420882c1066a305a1e4cd151b0a0f2462843f9960a2c4c56d8b21079307ec1e44343883218ec03383f908c500260038591001206ea0a4c585083218ec1a18148801736846d7862f164d0026005815d094e109430486ff0dae0feca708761000e00242b984b30b2a131c248c59b09223c22304c67702ba4aec28e827f01963fba2cacd97164634e4280d5a71b3912ce003800b001208bc28084c7096514060ae84a7084a08bc21083fb29c21c4c37f86f124fa0894ae0963689bf131c1608d0289670694254c68120a500263b09375001207b66d88d4503da2cba004d37502ba0fec3b08249098e129ca70859d0a5a0022253c6770b0a4a3c01680eb01ca1354280802e801344a4117916d02ba42fc21094e126ea1094004853d0a3a4eb4378927d044a4444ae0859509bd0c3615f8c3285433654591862f1b3907b6ad38dbc80171d84117815d07f61084a7081ed0ae60a8408f84b30b360e9442b921b11761a0439f86d72536134c00542a18ae653841cd96130b36215c45d94590e7d08be0ae84210e1618d494d84d3044907b600387610b2215b40ae83fb00021084a70818326ea161412484590b6214b400495d10a4250a403782250e160394241943303da5644143400982ba42fc1fd800129c206740c184fb225200248ba870b045e45b2004c30d0dd220c4004422fa252109410086ff0a2e49f48b784a7095244442ca917120fa08bc15045018196564c2804067883216141fd806701ca4eea2ead18f11765494a4c93548ba31e9c456918516722c2c99e8b328b97158c23f806509e509fe0b3827e86930d24873438f830a551211ac38f046916e62f38bc680e30cbc03845b19b6216761608d1c84ff09fc062802e8b2b4444184912882530e3401780cd0252066a003d375000d15562ba8e7c8163106405845238736215ca40886080af0dc402b451d8a7a495213fc27f005d144e07e80f5209d139616482bf19fd137e1178c2c897b0e6c248c3a524d1120e0b384d5097a00b222cc4c7098a371a210c4230df614820d5c3b703550f6e269851e85cb14b42ce428b800a0a2a13fc03d1dc1047e263963880430984010408d89a61b1a010c38d29bd001e0d680072862023408f85750242060413f8da9098a166c42b918f066e33fc010808f1ade0e7c172830084ff06b40039431011a047c13f95050842583407083da884313141608d1487b70b2460b427f835a001ca18808d023e0484182827f098e13141058dc684ff048401085752c1a166c06d8857231e460c09f827e85cb068c09f80db04ff098434d948d055e07fc98281bd82e200b208fcbc50b622f14090802101d30b245b7408d800e04ac04684cd252d02362b98007025650c408f808d074e06f407488571016166c67a84c7034e09fc6ca424191861682074d47528f2463c45d95252a963e8c9aa80db027e1b5c340878f02f603a429185f0837b001c08f808d0ae60484a188181004206f442b880b0b36131c1828d950417106414094be837b023c0c8d18f1176552c7d1813f0dae0644290408d8ae604ac0d694311776202c42b885b11762084a3c9475011a2e2c1d2873f0dae089431584230e2a14840bb8024811b06b4a188bbb098a2ef42b981210302023c0108bab16c20e8439f86d7060a0b945dc95090a5a0f7c046911d0482116208fc573000e04ac0d69431023e51e4a3a820b037a166c2c282c12c020f5420c81d72c3509fe8c685a0837b51d42b98857231e06f48c19525027e036c0bd85230c39082e095947528f20484130806d03b652340cb4191a60a064208fc007035a50c416f94c10416047c40582c1171d047e305811e84170484010820b10160b245b2420b873615cc42b88bb28aa1d0436b868124e21c4c315827e80430984010411f85822e5a010d1a70042523431140e3884a1482010c1dd01224df2003c38d0042001c0d680e327122f146a28db1041633fc0d3811f0f69082e0e48db1035a4e246d484c50b36216408fd193267a17dc6de40e3800e038c08f820b07b30b04670420b858234742fb820b1a51047e0e4811e84170f1499e411f84c2038c2ba8007071a047c6ab84c52c1a166c06d885710b2463c8c99183027e17dc6b095d30cae0b2434d91af050a308c15781930415047e130838d060a17dc34d811f078a574c99e86571bbe46bc14284c50326031cb0682c9002e036c62b82af04173c14105824502f50f1645688b7231e20b420e411f86d615d46f584c52c1a166c16480db10c2318c3c28f0513460cbc6c940e3800e06b407181c90b61038e00381ad175214740d68be1071a0604130830501c61b3c1148bb70dfe393c1d895e9261a157421182fe81c706b42ea406186d656d2003c38d000e00862b2812d026e066c0608017099a0084016401782c21242003c06101c6535408f8017000e0c1413085f707b23552003c30509f6001c26384c51a8e0b9431d869b04021ada00bc26d09f60dac00b85f7060a09842c8869b07b20f142fa841905ca189428a9422878b0e6c2b9960d0b36036c42b88610592)) (q (ReplayFast.packedGroup 6 0x1acc98986e515ea2be437184c726951b961c382a7117e21647c183ed19c91ace1c38c07159e1acc7c142f7870e34a41cd82c9182a07749898ed51ba63fdc17b86e319dd1b761dd866f0dba00eca13837107360b1c3728c670bfe1b5ca2a934b1fee22fc26384c50a4e464c6358c6d0c6631ba372c39b0dc64d2c7fb84c7098a149c6358c6d27aa31ba36ec1ad284e1b561df82c72c9e2fbc317863d18da5254263814918d519be1638c748b834aa4a2487110e2e0b5c3158708884f16340c181331daa526c2b0880909e6150ca3a800504fe062c87984270449118e2938dde843751e40ae8183084254ac022821b090649ec7f743f18c7615841f893f90e1a118c333866f0b811b4e2b9839506e24a2cab28227294e17643ff86451176515435f86e10b0d0c662bd81470dc60c62368c63d2a5201cc3874313828e0c4c9db46c582aa484a250c4a108031b1420086288d8b1104226844f200514a680894330876401a250d0cd201d0b660a386e30a51048e16c8123264d095e23690ad04ad0cb61d3918f11765494aa580db027e4e1ca61832c88f7051c5a993d887ff127c25083ff08f600ba196c3b1065919ce3b08664837b1d840b8d3fd0ce61c42057d30502e2161405781bc81e70d6c07941c3ab0e357a0e0c1c103861e32361d40d109d16fe315806f0b7d1b0634c8e2d0dea50820f5c76b0d3607aa327c57b02fe1c7432791908d471a8c9ec46b58dc606a2359c2a7117d0ebe19783ae8c5345148b684492021178613083b10c5114a6294850c8083178402044e98e3a0e949b387fb0db21b7c2744609a71632ea19dd20f067618242cf466d870253e20ffc69b03fd19961c5920905a619b4332953f00d64dfa351c7b91186553a19ec7570d320cf4a3894828d3f4f64645469d970a0ae45cc469586b60d3417c44e98faa13a2348c76127811a2e638924515fd19ee33d8d208cfb1b8c7fb467ba802345a33ccf83157519ce336866500d50c9638a8327064a18f43159450811f023c1b280f08ce30b1c64746538eca4efa328c7a909bd193e26487f88bd713142f5464d8d2a554231fc3b124bd18de05e8ae0865b081c1968f048047001401146238d361e42007c37d001d187e9a794ec8c3b51dc0eb4617817a590230acd29109e31da307c41906c1182e3b691768c131854a2845fb8ed20e1490494bd0dba0d4ca9f43619176463c2c293572a963e8c2a683608be318f402b400988320022059c03d01650ebe1cf83ae878319c41e041318262187a19fc76d067d09e63b082788baf1daca98428d8eae0a322a1c7230a85018e3a8806283cf001c0f34469873211a2078c38701e1169e34986fb0846169a29bc39707360e645cc452586e2017a26fc8bf0f6a3e8c9aa954b2a4a1b5c340813f0bad12961d384190b0a463c45d81a30342036c09f949f21e61a04a80852487c71bfc26f43e187c60f84252448d8bd6213c33085370919179623784ba8967515c67f436d86da12cc949427d84fa063a004c63b001252fa011c26100450b7616e92a287eb161442183f50059164e42c82a7a3260a9a289d20b29a10a9e99282a6881b1b0c20643f5908659121b3c81720b60a1216dc1610c0d081628983f50409008e10782db00460d9a17fc2110b2500c601883070cae397a16dc2db04220bfa2b1c71f0ac648b22e8c5e52add0c2618483008b271c1c19441878b0a061a2a8c17b0c0e01920b4c0cd032605a42c940078aa2001c1c085d10c5618d41e58353044a1bc404645d18aa21c5a2dfd57d051115463b680068a9f15442a742fb8f6a463c3d4919310ae0bea2d8c1dd287a469a2cec84324fa14822cad28100fb01f40714553851217b4141454f8a9e1b141b344e38aa6544400040b3805e033405944df835e1b0ca4544b386ee0dd459644138c7a5702200c453088e3ffa1e1cb2f1b7a12bc8fa42fd86fa0bf21afc281046106ae2c4815d03550bf645f841311850a76231804f08d507a6130838724a60a1417e86b5092a07a414e41eb8d761ae4315806e80cf0e1c8d14037871e065a004d19f00cd001e0048591000e06ec01b835f0242057437d9479078617c40f5840112da07521afc0370b22001c00481bb02ba048428e85210cee3fbc21280cb04fd00de2c88007037600dc1af44a78832508a1e1c42104490d7e0048591000e06ec0ae9479084208942f8863507860fec38b40378012060c266838702664f440ae92a9253651d42fd817b06be00da248c4cd27590fe61ff80cb093d0f66905863d2b2d0f266cb8b232ace34e21e0c6370d6d0d0e99e8b38801719d49fe40098016010c2668009000e483494d82e58de207b6a3b82248017001c2c881bb001217a40058149000e53849ba83430d020b940f68595098e486c8bb83a50a5a33da172c00705ca15cc1cd921b0e82494426388bf1176137c8c985d109c60b04a628d08868719dc2c283eb093a1acc0758635035e1822172c59d04920a862638342837f08940eb81be8017001c004937505ca07b4005815d0782047c15083438a5a45da172d4e10012001c172815d07820574210857329c2584c2cd88571176515436b929b0e2a134c31a822485cb4dd41ec85b106d605741a1885905ca0f0620c830b288e52fc26a809702cd0b96124845905c90d0e3d49193267a16fa004c00700124832117c63d16b5) (q (ReplayFast.packedGroup 6 0x15d43e59401025e09e433286572a2a0f0c1d381f30cf6340c295816a83e704e40b5c5752c02088c2cb88590f524e2c102814718cd04e6293852d1a09046e0da8b030eda180413c8665160a006ca8a8aff15ea0e9c16c8af8817f2e5c5b88b990c021f2ca00812f0ae62adc32b8b91171e02fc08d810faa2a2e32067c00f0eb607ca00dcb0328022bf2007c0250546043c10d800f003604e41c38727019e05ac16992a902222bf20b5c00705ee079a067c38702564cdc0f3812b2bb6033c6788ce719d213144058ef327a211f409b949510ae4ac49ab40cfa1da051c0678d148273079c0fb852705a608c4933927105922b3a00dc21b004a0a8c087800f0a6e0dc41c38925173215cc00d8b9102663b54954847d28ea0774a24835b05ae2e24b03928b044e090ca5386570c8a17643ff86810caa22ec01c94550be61b6c2c1401b8ae60dc40f3852702d600cc5ad8ab70cae3b6c00d400f870e2e2c9c48cff043a33dc7799449045a04e424b84cd15ee33d48c8800e843b0e1c0f380072c3a08b442c82d3068a49c457b421b84ce043a0fbc1e70732149c11890fb028e2bd4164812b28f6301a0b5c3870435043e15180250676043c9e88ed5214a05ac21386490dae18f4a1b949501fa3d0a087c2a3004a05ac19d842707320dc42ba81f7021e045c293961d0a4a50dc019848924a2148c5fa86df0c8a087434383fb0671043ea3c8427286e0f1436a95d302562fd432b863d295e49c438981d70df6043a213c72718d233fcafc89c30aea17ac67a8219098e33cc0a48117076a4f5467b43b58aea17ac1d3817f0e36149c26580331fee39cc86e865f0cb61b6436f80dd0a110cee0128c0882d70a340b543258eae0b4c37c83b5064905ae604833b0eae4dcc08b816b0a4e14aca988d0282d70e6487d813f028e167c0b5433b86760a3467b433b98d21d5c9b98cf92c3a215c42c918f23264f644278ce319ea1b4419d43fba3ee1faa1e1cc771a3a345468580bf0237130408d42d5960a43b457a42a3804a164415182d5037604cca3d94c12c3e33f216ac025241a0a8c0f38007070e009409594c12bb62e5c67e8e0b1a260e642628223028e4cdc67742a3804a16440dd93ab0cde33f213fc575273909562b9951b1731093e012920c84630e1c2ba821b8b261662102c68b1a1d07de1638c6e82d70b1c633415986a653ea02bc14706010096012805702b206c466941598362056467a84c5077633fc0b580070b6a045c67184bd0dcd05ae1dd8cff0ae6056467a84c518d24e6c8ee4159836206b457b83bb19fe15cca648cfd06fa056463485b503ce338c25e86e31f064c4445f82fd098e464c67b863319e505669cd939d02b2131c67b8cf30a4e052467c415983061634102412f8ace194a012c3bb025e001c01280570362351469f8159023a350a0acc1ad161218bc0518d3b0a4e13a469e412f8362009402b82bb18f5025e127825503ed024e2c68e4102d61dba033c8592c3900961dd81b100490136293939c804b015c2138025096652f46de81e7070e062404b8db12c3a21643d48f9f23ea0f0c1a9835b05ae0b5405a867728a6019c0ac402580ae109c0268007022e025ca5e85b5070e04bc012821b0c5e028c293852b0125025e1c3813329364aa4a3a946906a60b5c0ac4093870e36846b38d971f06024c04b88bf04fe0b547cf412f8b8204bc10dcd6d1b5e1b8c2939366825f028c293852b2a62365a051c3a51fee494436c86df0d0618c2026c0570b1a0e940c1804d022e04bc3b082bb194a18bc0518c9d193e081623b86930dde12ea097c04d022e0e9415d812f194a0e2c39b86732a62322c08f86e6825f18bc64e80a3193e4f4415193d50dde180c10240a38ae6149c17e8ff71f061b5c2ff8c8a809b0e940ae8279009a0fec00082bb194a326c31784c7193a4c4490d86d70d02147410d404d82ba108413c9479024251dc0eb8039057632943178c9d0e0254ac0228479025e08c402680a2884f06c40d68b2f2c9e001c2da8b29162a3e0c461882d084e202c59244278b6a2c547c188c3105a109cb0e8b268e03059ca9546fd8306124a37ac38706890fc62638596854711dc2c681830d260fc4a9582a30f111bce262939a8c6315cc2cc88590f524e7434785730b3221648c992510e3a05f41be80330e5a10fc31846ed88ee1a4c9fc83eb0ede173c35b44e98cee16340c1869304560fe437683ea821b0e9438e825b06f205f472e925126ce00cc42b885910c21a0c371865f0f1a1ea421f84e9021a466a377c58d030608ac40486ed8002062a374c8bf10b23e0cb0e8ce88dbb0e1c2e046938d2611dc2a181d7008a0ff4a9645c7858e2ba2233c049250d0f5e42c83ec80af119c0f38057058252f436e800b0ec21fc466c85c719ae149c67083d729511b9e371931088cf015c160846709370b1c6324467835a119c1638adc88cf06b41df8279022e19cc03a94c90ec24f0490486570ae20b1c233849b18cd119e65e8cc32a621314233811b19651b965788f8315c11ace5ab938b199d015e16086b319be0b1c3728c650dba0b24602863d03ce52543178cd70736131c02b8cd50a4e08ac66c449b9f061b8c45f934b0f52126a372c3bb19c11b760d68af28d671b742da81ad000e079c1dd82f7870e0bdc3598b0505920a9c60b885926260fb468546b38592) (ReplayFast.packedGroup 6 0x4840cb819083b7078cad04191a8f204aca57806d03b505066de85eb1b51049e2ba811f146a0862034c2a105be11a403480ff2786049c9f783990aea050464b898f192232641e28371298a574c293848924a2017c2ec86c90dbe191427887f305920ce20a0d0ed028e0fec87d412780d24fbc1ae406988d20a840958121278606d4a3c81fd00d205040938c91193214b4646869b08321894253851528dd049e150812b08d204849e181b503fa01a41c48127084e15d414782450322166c2628cbb17f2267419986d2848b0b246014127854211a4a3c812b03fa04849e181b500d20e642ba863d295e107c036812701b658340d187b50d6e464c32b95d32c21049e150812b295e193409391e9056505061cc93c30aea04ac1c48599272a43ec42b80db027e05ec0a0826b048a0b245f942458666550c6014141a95e1934093806d05660abc1a9824505e901a664f8c8b194e01a42968c9b0c76106414e819707a901a62c2839f132615d42cc90fb1ce63fdc928885710b604fc034814101ba1b5c37086db0c9e0d842ea882102f64b5c325840f193a047c0458c9b07c2115a234d3ab05410d7615080ff036a329c1f883a71fee43b487d86d706ba322a213d3970ad20be40cd835306b6030c0648017294605ea20fc12102560e249cb85690336030c0648017083d009e095856b004e4e0c2d293cb25ee17b4008441f812205ea20bc52721da32421fdccc30a4e33221f8cc9f0a4e32821e1cc53194d0e2e2ba85990912215c5a8861116410d961c587610e6a14f4399870f2872123a1aec13f24b50c7e34f8ca085f70df43d4919329ca466a17bc5232aea325a16cc3b90d321d5c9a4949d0d8107f6a3c86f7107e07f4a5a871285af0b1c59642bd8292367a153cbb902922eea150c41f05410a8e9f78b848543020c906427b85920b1c56642798c2e432c5bd426b8aea16644308785059212aca0a423ba7de4e220c8c19110ad080e0a38468810706b4a26949701aa020c7ae86a12a26080a041d4b10d2a020a110d13121fa08ec110917d0472445a12acda91f063592121d2511fee39cc8d990fa814f05fc2cc8857231e21641d392511fee5494aa5843f0c8a17f436c85050a1643740538474848335bc9b88d6884632b2c9c58b84845b051c263830080a30dfc0284227969643b458d40378b0a11dc01b4223aac2216203bc2610a7219a403b421b8872458a087c7210b164c1a058c1e70162043c05f8025007606d4a01819faa3617140cf81a70c421ed465b9425167d067e5bf8ac50de62f52058c10f0162009405f8621033d05ae427837b0cc205aa0cfc279000e546c0da819f043615cc379862f170507ce8c984de833f0aec55a40b1817e07cc0878025025e067c13c81b5000e51e43b69477016215d40d387b50f5218249c58151196902c62d6858503ae02c4128421d88ee16143b78e35084601160228fee83e7043c05f80250396001c0cf8bdb16f615cc1d28279036a04bc5ec8ac117a64e7417e852d0b422f1a0cfc007036a1db4a3b849728f216140a481f303ae58eca97876f249e108c022849e821f043c08b416b915a22d43c687db059a519413d410f821e02fc012819f0c4205aa10dcbed170a0c7c56542059b7a2cbc18f8ca6833f0b049ba8bbb271236a40c7c3a3034e16b43dc8241023d043e087811682b31ea48c991f52a72391a0a8c37d05f5043e05f82c1017e05440ac93750292079c08784c70b59043e5918d9f021e326a0acc181071215a42c2814908ee00042ab838f025605640cd8511031d054608b8497004a02fc0a893750292079c0cf82b903ef2df42968b78833f53241cb82b90d3a2e0c2f882bc831f0324b0c928e82a35324a3c8bc3177a4dd42c28149178a4e245dc83a50a5a166492888590d021ea43b78423008a054455e837d031e1a9c05a81152c96127a0a8c4770b0a15a40a8416b800e30220acc121071215a49cb812b0336030c064801701c5046e0008186819f124c1b28186817f00940078b87017e046c66980cf0cda116c67090ed19a1046e0678025001e2e1c1cc80bf0aea26f40888af30bee337c1e294c52ba61764a6a8cd7098a19642cd82c910ae2184602918f0f0a17e49ec84ab19c20ce498887ed0dbe1b6427c40cf83ce02fe007811b19b6033c6698c65004a2e1c2ba80bf15e64e74295951519a9046e00780cf19a631940e58ce1017e2bcc012800f170e043e328938a817f003c05f80cf801e126a05fc1b519a5003e012800f06fe033c05f876d297a116c25f800703ce06d41a983930b8a1704087811b02b20b5455b4159854e1ba208dcb9919e22c140a3861e821f2e5c6948cef1c16346c371868880a30d1402840bf817e06d40878575023604bc6378d1d13a6086426395151a0504be1bf81592551046e05f81b5021e046c2ba876d025e31dc1d382fd0e7e1b5c3d082a118d504be05f81b5021e046c2ba876d025e0e9c17e819e825f02fc0da810f023615d409741338a5a0fc2097d39b098e5454685411b8aea06d456e8b0511b20864263951515f1043e5b88255156e4e6c263810e817f0dfc05f876d023604bc63a8d2927161e9c8c7954b027e05ac68d81331de63b54954847d0b820d44002835d04d6105a0b5cd2909b605aa0f9d4790c3a41aa0b5d38b0f5215d49ce84df1c1504be08d81b50eda))))) (q (q (q (ReplayFast.packedGroup 6 0x13457881b1001e2b7c571801115c20144b27404d8ae24e6c0d880270ae200ac02682d70bd60b1c592404d89c21d8436b8171021a0b1caec8b14804f00ac013804d0162131c0d8816b27fe04920b5c22b1936525c1608c6a824b060c0928cb0825f333c1158cb2816306c402685710b3621648c987a910ae05f4013802b0ac2120400793ff06da09f405b80b10e36391c39682910bb213243fc86470cc61f7c43c40b18ae2166c42b88bb199e32947c1934b0582325c16486d718ea056c9b58c00809b009c015818315e20134263812515c9013602694950c7a09ea013c1b1004e04bc16384c70056060c9ff816b04560004058416b830604946ce412f898e00ac1638183164604962c684770a861a4c25a841b0249009e015857127360b1c2cd88571176009c0ad83b3024604c40ea410d858e2cba061c15907ad02c6098858d0d261012054c00f193a179c63d40a3993a572467a402b835a00aa03acc6f1a1a17ac68d402b877600aa026c1b115c500ae0268075005606c405180a90ae602c464f8cf727164e6c1d287a7098e22ec2d08d96815302a46d840a3a92200ae03a804d0146030c0d8802506ea36c467b8c9f27421c741d2825b271600ac3d382cd059e22ec6b3873f02b60ecc96f40c3814601d402681b1001e36c469e85e7292e3682051c04d077e045c05180b1858e0b0463740a999860ae468e40a3809a003c05182c719020044a268c9081470b1c6614075809a01d40d88b2680eb171c026c075014602a42b9804d2ace569c3d387a911762164b0e85990b3614b406183cf0362057405884190b421484073c6ff097902c60d88589023e02c46ce40c3a9220f3a026c0a9009a5244012404d8ae606c40078117009a31ea054c0a9036212ca054d491001e030c3d488592c3a0f3a051c07502fa0efc1b780a3004a559c08c87a70f561ea445d87e510022164030961d022e0574a1b871d0ae60e6ca2a80d70dae17f494d84c90ff2192c07383b3064e0b343c680a9052a1a1c44288890efa213413786eb0d7e0bca073c2c70582319a051c075289a0efc051800f2c3a215c42c88bb0f52559c0618f83058e31e2061d5672716322203ac0750362593a058c76107e501d60d880750147524408b40758362587442b88bb289a1b94163802680a3292413d4027965e3e0c58a40119f06461c030400f801e009c061400f86fe53e409782df002202c400785270a56009c01295151791003e0da82df002202c42b8859910b21ea40ed8051004e0094007823126ce1db436b87a100ea04340018abe80eb4e745644051804e0b7c00880251812009c16f8011004a0dfc02894f91709014601382df002202c4012800f025e06d45be8ab50a4e028c9b38b830dae0d92013c1e3004e01d40fe8011051a0b7c058800f0572149c29581e4804f01d40fe82df00a204ac1c48027002202c42b8800f03c614ac293820b04b604ac1c483a302fe3f7c82c816d250602d416682b90c921b5c113871b06f605ac3eb950701cd089e6de90ed1ad9082e15c9337024101d60fe807503c60b7c00880b109f6003c146820a80eb0b7c00880b103c607f402884fb001e082c82c807484170b041f841fd836a01420f2c6411b2d039e6d88da927aa367a053c0330cbe029a028c05105be004415d800e80a30044073832505be00440738051049d078e16f8011095a003a028c2d3004e0b7c00880b109f60dfc95481e31cba58741fd8cc100a22ba20f1c3a906fe0b4c42b885925ca333c1a28af081cf009c16f8011001e02c4073828d0eae078c295852703f9078e1d1817f0ae239cc87d80db028e325c648871b0996162c34b85e521b9039e16f8011004a16440dd82df0022003c058812f03ca12b2013c2df002202c427d800f004e04ac0da95470bb60aec03ac2c10785009e0ed82df0022003c1d180b109f6078c348807506ca532433986d7004e089c293850d0716051c58a402789f6009cb0e80e6804f0ae401340e78572039c6b341e385be004405881e30a56149c348876103fb54c465541e589f6105c1fd41e385be004400783a3016243ec0a3807506ca19cc36b93671931076e3b287170c7a17ea0c8c621196904ee3d9946281870b7c008833a815f056442c4083956a06d45bb402790ae216445d87a9248a09546d14011804e3b547ef813b03ca0a840b68011250501765da8bed1f062f92013c0af058e02bc041805d0542009c9e18b8316fa2dd406180ff2c3a215c45d8f830545030e9e18b75123a04ac14781fd170a1b4c1998b590c7a107cb0a9494815f020c02e82a1004e4f0c0da8b77177a2eac5e180c3015e2efcb0e885711763e0c9f78bc4815f017404182a1004e06d45e18b77047602bc2f58bba818704ac1c482090c7a4fbc0ed93890bd62eec2b4819b018608ca034c75726bd017615081b527864eac02e80ff00d24fbc163812181ce35b46b38a0f1ade0dec1da40e7873e43b40a382b71b610176150819100ba02be9e1812102560e242b482f903360d4c1ad80c902c25864a17817a80bb0a8403480e7032204ac1c480af00ba036cb0682c3262d039e27d82a1278606d40c880e7074e0e7c120405d8c761a6c2c2814908320174b2940e782420a842c280e7272e065ca7540e7854206d409080af01b6039c2aa820b023d02be34d93c3015e0aba0c8c63d03b6) (ReplayFast.packedGroup 6 0xb1c09880d70082075c2ba83e9001e035c94881310aea0b1c02081d703b605ac1cc817f02aa215c42c8861231e464c3c291830346268c09f80db066a0714096817b009a077c38d94c52ba60b8c17582e90cb213d43fd90ad1116029414987d321264254437852b0c4d013600792910aea076c0b584c50c42013463393ef193107160e281df267a06440e841df98021884ac48c7483b7003c9488575098a18842cd960d017e0b2406d869b17e24fbc9c38c890a4631e20ebc00f252215d463f8cbb05820f14636933d196a1a6c9f78019197a045c0b5867105920ab45fc41d197f6562463741c5992e093c6484131858e009c09885730ae2096c5c24131858e01040138b7b098a003c5b9859b10c21e1403082c116ea2dc40989349170904c61cd9311048a0692090c805105a0fa202fc57300bd043eaba88ac81af4eac0aa406b9ac205ac6c9404180d6096c02080d7046632940078c7b004e2ddc0358155049e327c232874d193608b4645404180d605542b48181004e04840aa806b0082035c0138117021e11941f68e772911043e2b481810b16043c20186970eae4fbc1e98744808301ac0aa85690302009c0208121821e1a5c26993ef0439010642b918f00d6045c2b880410806036c0d18393291101060aa806b055621648c980d7004e003c5ce8bc306e6093c3968bbd0d9604b4232875709ea2ee4856852b21fa428c0e781d1008101ae06b81550302003c0358c7b024222b409881170466329499e8493193d04c6090885701ae01ac0aa961d07da327c2328c9a8243035c013806b16ee329c1d3938902aa463c45d81a70346552c9aa8c6901b604fc34085d5062e12e40e283c280d705540c0806b092601ac007802702aa035c9c482330262075c2cd84c7057a05246cb8d9d1a7207cc99e406b801e009c0aa80d7271208cc09881d7022e0484035811682431194090812d0ad206042cd8599098e076c0b88d9d08ee048c456837b0e5e195c27992250a8a032434984b500f6057a090cd9f098e166a035c15501ae003c0138233026258749c481d70ad236c4090859b08ee131c6cb824b2bca51bc03586d72a7633da035c63b28de01cc13493af00d5075e2408b9d1786166c2638bb908ca2ef412782a7022d04c69c4848110ae21648c788bb03be1c740eb817f034e5494aa58fa326aa036c06e86810bfa07dc3f08505026107de32586870fb222320ebc859232615a45ce8bc3267a2ef409684650eea13cc27a8bb9177e13242a284cf07ba0ff426381f7081e075c3b741f78a56216c4108857106a57eca3f845483bf21648c98857231e4e242b48bc51a8a36f40d3933d19fe36c40968240826341ac08b40d782aa07dc09682c70ad208ec160813104760e642ba80d703be215a11dc1f7058e05540c080270476124c5bf85710b3214ac12b423b858e009c06b800f16e621843c280610e9a2dd206bc0d702aa07dc09682c70ad20994160813188ca15d42cd84c709e604c411d8c6a84cb009c5c285730b36131c12bc46516f1035e430878510b2464c42b81f7058e055401382650582035c13782772989035e00788610f0a215c45d8b73170a2dc4030839b28aa035c5ba82458dae1a042e985c883ef055401381f70ad2060412241f7804e0b1c13581f70aea003c11982c10b36131c20e87b5231e464c3ff82c904ae574c32b827d00c24cf46488c6f19564fcc5fd427d817e31f431d864284af32c4600863b04ad07de5be8b852c3a3d5c08b814903ed09ae1638155004e003c42b885910c2463c8c9878504d60cdc119929104de1cb413bd5d30cae463c2ba83990346003c119929101fa0b244d18337058e05542b490b1215a00d417480bf04ee2fc2137c857001e4a4466782f718e909ae42c9193001e2dcc5be933d0a6a2e0a12dd375022d095e04d8256849f1214b0e4245821e4dd49f784030eae57849a69064848304c4279823b8d36034a119c53502a9017e1cd805e84631a4c0698e3484170e9c1d18cfe82ab009c906412382aa048a102cb1f267a2c6a058c575098a02c2101c8bf0f6a21640b6859883fb0b3c1a393d883cb22b40b8803283c70e9c6ce8d9902b222fc3da88591f4606842818598818736f46cf80c31b6d029e38e852b014d076e2958d9f21da358a0afc15f02f505c68c788bb02db0a5caa5416b865e080a08fd33d15dd039e55e95671779009e1dd80268153164426285f480a340ac176904c80572c2c9c58c7c804f06c402880a9004e00ac08b858902ba4b1ca48835101ce131c262811f058e32a2073c6d701ce4c42054c1b1004e045ca4880a9194e0b0463b40a980a2060c0158027022e13340ae8607015252440d6816b27161ec445c816d040a0b0430a416d858e36a20b5c2bb160902a626685cb0ac50146013802b0306124c1e74027835a009a026c011292a0b2431e8bf2804f00ac0078027009a014409284c5098e2b9c63f8ca902d606c4054416b802201946474125898a32f2028c04d004e01449c584c5058e1e9c0d888bb04aa513415d8cf480a306c4013804d00a200ac00784c504a22c345928011163201960ad932b02460394075806506bd01462628b44809b06c4028804d004e15c4086800f024a02a42f38011191e0b241608bf9149231b2092cc7f18f618bc9a584eb190d04360078cbd191202c62ef859a80a3)) (q (ReplayFast.packedGroup 6 0x29e2cd88590f521a3a052c075008206d4041c76d2a2a000c5724029aa3600a2007c00f15de2e0c0588c868057029403a801b008200ac6544063898a131c6544029801e2dcc55a8b7b0bce2e1200dc01b015200a4020951b014e15d4054808300c6006c03a800f019e0a6405a822b025e321c31687a70f5205c492040cf8aea32cc65880af0b32056445f87b502d9029e054808300c6006c0138075170608ac5bc408388560004020801b2802061c01d852b098e182a031c041003606d403a80a9077e009c041951b15e2018c01d938f0235018e03a8041003606d40548aef2a362bc40078adf06ee0efc013808300c62b949e980a70c6502a6a01804080eb0104a8a8074814f195c0f2407581ae01d4053804100365004054938b1d0a1e9c32b918f11760cdc3b687110dae3e8ca8d908b1a1502a62ba938b27364e743d380a92a36033c6ed81710075035e03a85750b6e029e03180410eda532c0da82c515a101d6020951500e9028e00d9401008101d602083cd004e018c1628b6280c70104015c76d000500a6067803a8037010400d80292a36330c01580290036018c0138b7d05963302031c01b004e00a45be8575001e32040209403196a13142cd88590f5206d41738ae8805706d45744029803601040148063036a0104053802b0a5a149c01d81cb0146035c5778ae500ea4cf206bd5672b4e1e9c3078cb081472bc4ad38cce8057029c2ba804101461664a7e885906d2464c015811e814f15d4020800f190e2b7c1be8151066e02fc1d594fd069a035c2cc81332c3a0bec63e8c832a36052426f80a681af215c42c878323263224397865705b1018e02081b5003600a406b8062821b13149cc40d7803600a40209403070a15d4a7e80a30a5a149c06b80a7021a0484ab385e70f4e183c654412195ce188456e410d95d6179c65b40d7803600a4020838529fa028c2939403004e072c0cf8c70814f2bc4092810c814715d42cc88590f52559c2568adc80c70104a018385001e31fca7e80d6809b0dd40154029803601040da802700821db40078b73156a569c5c1940301aa09e40318b7a803701040da80290082009c007801b009a15d4051938b27361e9c263918f11760cdc090951b014d04863b68e850cae54548458d02814f37346f994c70f41028e5a480a32a362d2a051c8f90eda028c2639531166501365d18ac327161ea4a8d88592a2a17342cd84c70099006e0148041004e003c3938385280653f4053857500364e2c9cd87a7098a463c19b8d0c80372cf4310801a814f2e8c5618bd30bce546c5f0402980520296a8a804080eb183c4564063898a413a015c11900e900a602081b5004e00a429685270082003c3b680630076072c12482470056029445d83f6814b1e9c4569567068500ae0078b0b0056353c31787a70b0a17546a340638082003c01380290a5a0e14a019461014a072c05385750242049c0318af904a216b2093cb3b08b24e6a090cd4701af188405f40a7957e2e7c2dc8bd0814b009c2938041033e04e2031c6512acd00a602081b50082009c01480630076072c0528379014e559c08c87a900ea21641f3804c814f003c13f873d17510296020876d0052018c01d913103960efc013800f01ae04842ba859910ae21643d49193267a2ce435984ad16060294aa1832d0409029656c80a7014904868e183211591035e5888b0b11c22ae458984c7014502960e790fc80c700a42b8939d2c3a21648c987a910ae463c013800f0a5e4f64031824f040a12b458193492aea1aca031d61d10ae463c9ec8b1111c22c1c1bd84ad076a02fc9a48b12805301043b683852806518406a802920a20f3405c80d520a201048988385004e003c0f885132416445c05280d715664c5c184402980820e14a309403004e048401495670f5221642cc80630b8900a6020838528c21db41df802721be00a42e2859910ae22ec09384ad05aa2bfa093d1c30cf22b12090c041004e003c05f8121033e15c49ce41219572188458640d78c6e2c62053d0ad03de41b496d817b0e26146423040a58442556a043cac50a4e2b0a03ac57504461662034c0db0d024bca026cabf047a2f3a020c04d00820554013800f00ea32745bb8c7b0aea1314310859b18d2215c42c918f2326035c652933d193e04b494c847d0eea1514650831f00d20ec465392e5074e4d5c0b88243063a51bc043407580ea029426280bd0919029606b8075009a01040138bc30aea1314310859b19fa215c8c782c5187202946b6839f27b2045c9b88141262218f4a2c40a58aea13142cd88570c4233f49a4832d028101d60268041004e2eec2ba80d71b4e01d46b280a502c61bfc3828141031e4b5c09340a5809a01040138bbb01ae01d46b285751b4e003c69d837302aa368c1278da1025a1d340a080a71b2a029409f817b0242026c83680db029630c2090c3a71ce6140c7a140a5a9a64a7a051c5750b5a086203ac5751b4e1c6c0078d3b00ea045c9ba8141031e33d40938019094a22b43094075859e0e7c0bf93d921da1ed46d493ef014501360988575058e010406b81d707d20b1c098800f01ae4a4402081d703b6013408b80a5073215d40aa885710b221848c791930f0a460c0d189a3027e036c19a87750aea04840ef933d03222fecac480748243325c99e8c90814b15d40908060809b) (q (ReplayFast.packedGroup 6 0x79c1278b91010e2adc2f38b8f015e003c0268003017e02c45cc8087156e179c5c7867700ba2e5c0f3824f17220fb49e98b8c810f0134001805d172e02fc00781e7049e2e440588b99036a05445c58b8f098a08bca4a405d801e013400180b1173202fc2fb87f1156e179c5c7400381160134058800f03ce001c02e8003010e02dc33b80d70cee48943b686bd0dba4c04a94957a81af039c160815927a621641f68bb8816f0e9400781e7016e116c06b862f175e3e0c37188bf08ba4c4206bcac11576131437340b7816e18bc1608bba816f0b040c74087874a003c0f3800701ae19dc05b8381067e116c3b683cb06aa0a2405a808723ea1e9c3d488bb10b23e0c1f6961d1ae5021e043867d157502de2b880e705822ef4b0e82fd10b23e0c05b40e785822af206bc57101ce215c42c88bb1f060b0405b845b175e006c55d40b7814a2af437a8baa8007017400781e70ae2022c02680b11596006c5ed82c1178a0cfc3b6800317a1017600780070116013405b805d001e19dc0f3859127fe4f4c5e784c70a561a348bb405d81621fc402e40b7801e02dc003808b009a02c406b800b15922f642f382c1174e2f0c3b686dc81af0134045800f016e079c073885711763e0c06b94bd02222ed206bc00f01ae116c3b685e91769035e06b82c11739039e405961d17a5035e42c87a90582039a05bc04d01622fb433a80b1058208fc5e240a5973a093c5de408b814a013400781e7016e0b04007838d026602d409681b502a20e945dd84c51016486c988885b0dc61e4c5d581070246022c0e740b7816e003c0f394d5001e035c16081b52c3a215c45d824f001e0e340588def173a04ac99b40d7874a2f4c26293110dc62ec4160845b177902de0da93ab016d017606b885711760174088c45b016f0b045e140a58312013405882c1238501360528121009a003c0f380b7017e04941d390ed02960ddc08d80330f52464c40583ed022218cc0ac8af8822302fc57d8ce70222116c0b6414ba1da2c0c677811108b633f2092c00f0aea02c45828d290296006c68a833f0eda000c68540b7801e001c0f380a5024201342ba817f07460cdc31080e10f6a463c3dc885711860fb4092871d21da3d0c3a086df0db21a0c0af82c1095a13f43f0846f016e070433b93f9162e116c59141c182fe0e8c31083370f6a1c7400781e701c23d0c36f86d90f72230c2ba87410d0612b427e87e1016e0b0436b918f10ae0fb40e040b7a3261ea41be91f51106391c21f80b683832cc43d08b2482bf003c0af867727a615d459c8d790222116c0f1415f9b062d0c22d81111b4d049619b918f10ae0fb43da8621001e02c40af81c10cee056409241c18c4202c40e595151b8d057e0588deb1bb619dc9e9411b8aea080a052c121009a046c05f85650aea02c40078151036a04b40f3838d014a066c06081d121da074c019880b0b36339c09180cd02be0a04b00403386ee1c742ba817f10ae216445d81710382464c3a0873f00661cb436f86d90c8a1b342c341d38aca003c1c6812d033605440da8d1319fa33bc405812310ae0334164831b041a30520e8c0b1036a02940a8800f026e04b405f85751a5233fc68a8377098a05ac2aa84e519e2036c60b847d024602cc0c5c09102bd046e08d800f036a01342ee83370c42072c8c790ed10ae0fb4160838d026603040968d65031636520e7c15f0199062e091818a8397188405882c11b51062e066828102bd052e0588b05022233fa090c00f0016013208dc14b01fd01360e5818b039e046c0268afd1a360444090800f03ce0e04876805919d101360a480bf009a017a08dc0b102362c120e7c1cb031612b40e786210b5a131c19b87b50f52074c3dc88c30aea0e8c3a0868103a2003c33b867f03ad02de05b85d90a11075e16080e11e861b5ca378d9683a702c45a58ddf1b9e04449c58db1067e330a0e7c5270291062e0e5818b029600ec0e781d100c606d405f81cf074e074c68689d319ee346c26283c52ba6531490d93110cba196436585fd0b0d074e05f83a70e3a15d40bf81a30996149c12790dd1ce643ec7fb925119fa192c0a186df0db2011a0e8c14b007643b42ba83370c4212b48c7800f0a4e215c6be82c108b6061a0e7c0b1039e02fc694824f1a39073e058862108c612b20e5c11d001d07162fb800e83470e9c38e857502fe149c2658ff71ce6494486e86df01ba07da02fc0bf1606093c57e404781ba037c4058859074e1c740bf836b00be10fc07a80f9103e221424584f90efa0f940e987d705c2011a0cfc38d04bd064635483b92971063e55e862116490136293804c8317535400741878296045cb0e859b098a3682033c7a900cd05b657b83752c79055658a82e71ac905462ee800e8297001c007414983ce003a0a0d4f5193904e614f812e80e7199c0398213081504ce2b295e6826305fc0fe412f859e0e7c23d412786620e72092d3d31675048605f95a719ed047e005800e823702fc68e95a71a51035e5ef961d17c9033e1ba885927d62182058c267001d02a60fd82cf06620e7c18940a78ac20ffa014c58d0051024ea4b8092814b0e6410540a3830a178203ac0bf19b9018e136807480830d6c16e402b8306120a014c1830315003e0209515001d006e26280a6801f029403a8041004e06d400d802b005215d4051800f00c6) (ReplayFast.packedGroup 6 0x81c2d781fe804f05ac1638c948047000c9d58db88017000c0028023001637eca5d800306d615e49a4816b1b1d002e0d68003000a52b41b58beb0af2002c0b58d908017000ca5694a10ad608d40054023800636e4a568dba800b06dc0018005004606d40134029a81a1cb2013c003000a02840074023814201d200dc0030141003e00182c11a8100160d681b70006001400d800e800b06dc0018027000a003c0148d2721da33b4a0b8003077e008c9fd402980060efc3a6875719da06a436b937f27f500160db8003001e0e642bc817f000a1c6c01389dd1a32132c36780291a4e08a499e82c719da22b44598c73231e22ec3fc8171106603cc9f381a126aa3e8c27393e101be03740a1864b0dbe1b641f08d108053000c002800f004e346400186cf0eae08a4a6c8cec804f0b04007401b85822e52007c1b7036a000c0028bc1000633eca9a8003003636ec67d83a306ee1c6c0078dad27f6008c6b58131052a1a8a011c38d026604b4091818b0199006e0018cfb2a6a000c67d80e10e9a35ac00185f9015230da007c00319f604ec99e4005836e000c00780051a4a17dca0b400f858200160da8003036e36e467d856b0ec2178ca9a4003801e000c00d800f00065384002401b870253f2002c0052419001e0c0869b000d0016001800f0046006c0e48029001e06b40a481c5004e001401984c5098e2e845e3931305925822019c39b0ae2000c13093110b361b8c42c8b9b176a464cae982c90cae14e45af4005804e00a41cd8003001e06b4130838d000a2e8426282c9243657145ae400583020012013c0290292003c0d68011004e2ebc26282c9292a18f45af4029801e06b40a481c5005206d40a89431014a2f0a002c12b21a6001431f4029835a052401481b501622eec6f792191015006e0118003001e06b40a480b100362f6c0a8943106462f845d4824f17d9006e01181490ae2000c00781ad04c20e3405884c50b36216443091930f0a06d45e281c517da574c32b91af01820a1400d8ba90a7203a200dc003001e06b41c68149030202c4030824f176e2f8400d812d0bde13d2011c003001e07240bf81490ae2000c0078261071a018c14780230e3a0e9c87680290072071402281a5269658342cd80330d0217f436c80db01ba215c158918f06a6552c0a185050ff2192c343888505a21df43c68371264234d2022c0290292008c876800f00060a3c26281a30d3635f42b2812d026e034c2794033829243b41d3871d02fe15c40318003051e06949a5960d0b3617f436c88570066463c0b88d832a96050c28280470c961fe201cc029001e000c0a48023074e43b4130828f016217dc0da8d65044e202c42b80330f0647a46954029801e009e0128002802b04a400a80b28047000c0078261029202c401181c5004a009c01481470602131422c82c91aae4c4c62840298162364c69b8371078a1cbc32b82c90a7230b2013c003001e008c0e28025029215c405882df06d605ac0358d85049e13146c4960d059204b409b929908fa036c61684d1041202ca012c38d0302009200dc26107621574036801a8047003c1c681810006008c012c3050d36006a011c149036a02c46d48d6f098a015a00dc261076215748dd8211004601bc142400b860a15ac130838d03020ec4051855d038e04a4036820f01da0ad2003c58520d603b400540038292021c2b88029000616340c180390036009c02e80070006009402285e719ea344c1cd8011019e339c1f680651a01011602680070006009457b8afb0022131457a934b292a4cac36b863d00fe56ea00dc029009a000c2c68007030602c46948b05001e006c02e8d148073047c014c149000606c40268029001e15c4001858d000e009408e805f0bce019c67b8d1b1a1a0e6c00885072b3633a4340933f0766056c3b7849d0dae1524194861b00720f040494029800e000c01280b11a3a019c582400b8ede15a423b84e3071e108c2ab80c909a60112003c0870582013400780030b1a060c014805d009a00a424080070016000c012800f03ce093c03183a50ae62c9c51e80af07da166c6cb863b0116117445f408b89521d02014c0070016000c012800f03ce093c03183a50ae602c4014808b0bce28d405783ed1b2a18ec03282551aca22fc46086e3059e4cb43f48127062a30c40fc93f0815f0ddc1d2885710b222ec8c987410e7e1cb439786850d061b6436686188117000c012800f03ce002c003824f00520e9416f8b25098a4c4436b86e3162a0ecc995815b0246152419381670e260d2c1ad81d90b7d00a66d085e7164d002e160800b08ee003c0f380030b1a00940c187f10cee2cb40338daf0d264fe4014400b8582003c0038003004a022c05785e70016369a057c00b1659022e0018025000e003c0f383a50ae6061c42b885911761ea439f8f830dae05541d9932b02b6152407586c50652059c0ec82170b76022c2f395671b41022e59686750ec206fa02ec6770d264f4c014c3f92a5600040144007800606c41608003004a022c00781e7049e001c02e8727009a02c45978db10cee02c49e980c28117017416080030362003c05887f11b790176160805c80cf019cab3405d809a0172043c1b10005017600781e70ae2000c01281b101622cbc2578da9021a18b2026c1ad0007000c026805d172e02c45cc80bf001e)))) (q (q (ReplayFast.packedGroup 6 0x57421085890306155c2698193036606b40ca87610ada0024000801b005252440ae81b10b12060c31a87130a2e118425b802b012a05520cbc19722364474226911e832f065c8948443225d065e2238441225506560d9949103621c5c31e8154801318ec00487168327089400f418f82ba1084a708589099a4b1c1fa86f1044a104c0aa418ba8f207b20c3c181086e40520c0c17502fe113421a900a82ff1144227821a82eb14a4a198453087a456a023c0470e2d05960b29213005d031e02a84dc8107031c0418ae304f6163cb2741738ab60d8c8f54171a09646ac458416daada3e8a0adc55b2161049615f80ce821f116c0de810d0e9a022c0918263024a00140b6810f0766056ca2681d503b20552087c0c306fa043ca9287b50f5239e48fa93cd021105b606d932b021e038404b826107624dda0b5c4cd0aa100a6048802900c9000e00181c282d3000c1e341678006170a0b0c0032abd057e00195ca82b3000cac74157800657520aac00327f505460018c728297000c5ca4149800634920a2c00319d9050e0018b1c8277000c6c04139800635da09bc0031ad504d60018d908267000c6e5413180063772097c00317b904b60018dac8257000c68c412980063742093c003169904960018db28243000c5e6411f80062b1a08dc003176504460018ba4821f000c5e0410d800636e2084c0031b49041e0018d9a81f7000c64240f38006354a076c0031a8103a60018c9481cf000c66540e380062e0206fc003197103760018cbe81af000c61040d38006304a067c00317fd03360018b6a8193000c62f40c780062bb2061c003165503060018b54817f000c59b40b780062d02059c003161d02c60018b46815f000c63040a980062b5a052c0031899028e0018c428143000c688409b80062c0204bc00319f5024e0018be88123000c6eb408b800636ea044c0031bd1021e0018dfa80ff000c693407d80063332035c0031bb1019e0018dc280cb000c6a640638006341a02fc003195d0176055959080af1a6cad7404d87361f4200ec01d08fe03ea023c3ef0e210116af9868e8083010456680bd15a5010605c93c48043000c010801480731b8c1d1813102721a8a014c003166e569c6e54007836e00a400280ff002a001c00f4029800a03fc3ba800300824eac0db80150052328c6a08dad1b3636e46d286cf017a19848e687fd1e6500a69d581ad036e001407f80150052000c01c4029a6ea00a4400919300060b1c022402980060b1c1608c85199631cc0308029192901069d581ad036e005400280ff000601046518d411b5a2f046dc8da50d9e473445682bb19f64dc43078dba8083106402094be808b3214665933d197d010604d803380065042012c4a10802009431484452299009622881348047000c8eb401f8006506200bc003285900560da800501fe0e340c08015003e008c10091af0f16066406380c1002e16140cb962b29e1008e00f8261002a001407f838d00fa0094011817302ae03342a9819b0a7a14ec28d8261032e1a6c211822503b250841a986c68047001407f807d0a3a008a012c38d02c605a41d882ff0a9208da00fc015035a0e3400280ff030258ecaf0801f0dee1bfc1de8201004a0584a67928105161032012c003000a03fc00f86ff036e005474086f703020e340d695e1077a0f8c209955f0c6a5354b1d8775004a101ca85817b032a009c230962b0c0a3cf2013c0031b360b04683402586161064a5f92570a9d007e00a81ad2c76001407f838d0b2a01f49178713050618f4abc4015871a001407f80150dfe1bc4100801f004a09848d7819f050a031c0c9815726b60d4c020817505650096001801f002a001407f86ff24fa06dc37886fb044a104c9fd401f800a03fc00a8201071a058400f91af032629340bd401f800a03fc2128003002a06041c6801f000a03fc01386ff035a0ef41f18161036e009404893fa804b02240f08214802b001407f8025002a05dc0ab80cd010900562c28014804b001401280fe804f00149ba80fe804b058407140158a3e151c28e84d50029008e18292bb025100160018005004306dc0504005836e0012005c57f0aad0016001800b000a06b45d280211a6643b49f78d5e8043000c0d69349036a2e946af8d4127d2000cad893e4801706d400180250046002c0028021035a072401c8003000a002c0118025004207240134021804200cc9f781ad00062ecc5c08bd70d862faa019c003004f0ddc2bc80268043000c0d6833d00422fac0088bb28043000c1bb857902d60b2461580030042082419e857906ee05ac6c88d81144206b4a0d8305005e04240198d8709a24a62019c57902fe1c6c26586cf267a22b4459918f117605c43fc883303424cfc273847308e2051436f86d907c100960018005035a008c012803300730b1c5c04033a6921a6c1638003199a0b241568bfe80530b1c0018ccd197e043c99e4023800600a40028023035a2f040018d6b059e1a6c9f78dbb000649e418c955f03f218f404b86b68053000c0118ca3000a000c1628033186d008e001800b000a0e3413081ad17820cf40e48dbb004635ac37180290d9e36b42b2812d026613d427980c106ce0e0c09784d10502557c0fc95be80530ddc0144023804a0012005c003000a002c01193ab0072363c35a94ba8073000c70a8033854a) (ReplayFast.packedGroup 6 0x1b4014803b029a0b1c04c80f7008e00e2036c2c1005a0b1c6354047805a1a6c16482ad17ed00c6050802d058e32c2016c0a1005a00c45e782c11a12011c6a78007077e023c01c90ed022e015ea3c81ea806302840168183008e353c16082c91a1231141db8076805b001c03a8047000e00c405180570c7a06241c38881261216c403c80b52b563a2432b802c8063011c05f80b30072062400383bf070e0b24b1b92ef236e1dac45f8f83022e15f4a3c827500da30f401880ef0cae07a2059c0b301ae000416482c101e2302a06bc0b3008e02fe1648c1c80af015c6a340b39d1e011c00382c119aa06ccad88b9e808f001c0db803b0736035c06d80392b360b7c3b58047066a0b040598057017d02ce00382750ade02ca06dc39b2b4e001c1df832f002201842088117100215f409e82751b7d035e05080d7004e2f3a06bc0a1000e06dc01d82c11a12035c01c95b10592311206bc0a1000e0efc19783af00c213bc08b87ff09fe3732051c6770b51027e0b98fef02e248da014c1b7000d009e0d98007877e006c00382c7004e02840484027804e0e541cd8397073200e40358063013e0482013c03b0e4e017c00d80270072028c09486ff2ad600a2051c03b00be009c01c874d00d615dc0b3959b0e7e1b5c389863d0592028a013c3bf01ae045c06d833d004d036e0b3801100d5035e0b3807102660cbc9ba84cd00d60c0c20881150f32019a032c1b5020d015e1b78e790f52200416482c705821e9c05d83bf00ca00e406b80a3004e015c02f40d7917606cc06b9637171a18f43b5816c81af55d45b1805716f1019607b8061173e06cc03240bf987a015c68040b38cee02ca05bc06b036602dc6cf8dd5000a00ec5e8839900d61dac05f92171b8d02fe0508ddb0af201ac34787a7231e15fc12693e7034e14fc06d93db1a1502de0dc806a816709c43b585a90d724d1462340459b2a01145dc40b18a7a57f2052c5ab061e4b12050c72709ee00ca04cc125013101d60db803b80762c8c0dc80be808739dc1e8403b85922b442a080be807300e46b181b9027100e601d80391af202845d680750272010c0a68d7a807700ec6b840a1836604e203ac075162d010e0218138807704e40db803a80eb06dc09c404385360b04672403b962e04e401c8d7901de0b2432b85a9184d00e609c8767058e323200ac76d2a3600e4021801b002a0e0401981b129fa56e403f814b06a60d541c980750af605bc36b947700764c041a480b500a647d405b81f480771c9c33b82010142011401d40438702437ca7e8144807300541c090df006606c4a8d8039023604d4a0285b32b721ed4021813a8073532c01c40438cd63a7a01cc1b12a3600cc00a837d00361c9c38d82bf019a035c05780392b7201d42d9803b06ae0d642a580a4802b006c02180152a360302021c38121be00cc38d81b10036005408f814301660ddca7e95b901360d4c1aa940500721ed409387e323260444058804302dd044605983770d9e112c32b9301039a0bbc19894cb015101d61c080330362006c0978119022253f4adc812d00e904be0d88381006604bca7e95b9025604b61aa8131090d04661c090df00660df40d89567025a046436787a70f56195c8c787e529fa4c040e682f3059e046ca028144826300cc0d886570cee006c0ba812d025e16cc0984175822216cc079416f8e2a424431e85be8087010c172412daace46e4225411d869a0d2c1d5857b074e463c45d81a12a4a04fc06d832729864bca02dc5bd09a606bc7364033806604b408e805a82d705ac076836f016505ae1b583750185016e011838529fa016a0b2c1b5000d04b6a668033806604b40d8810d821a0594160814882cb043409694e1058e039a096c01b079a04b205bd49d0f4e1a0445d87428067032405b80330eda0eacadc82c501cd02de06482bf029100ce164810c804700cc0114095812a02dc06f4161803604b20aec01b05ce03b2089c01b022504b600381ba817b05d40c0817f030e4022005c55b08ee002a05bc0bd017202da092c26d012a02e459840eb8ab248b2072c0e5012e0e9404540e587360e5c03f400f801e01d2015c02b0211025605d80bd0105016e0258151058a034a025c2bb024900f638e871b010d00b60ee82851db61a9401e402b8582028200ec36f2952466c07981190261005e08480f3065e04ea004c1b3003606b40ae949100120ecc0b786ff07b2482c131863901ca03ac3b0863d02ca00a402d8095004900260d9815d084252440d8858900124b1c378801728ee064a00bc009036652440d8801d031e005a00ec15d00120d440d99491003a0b04031401da9220574004835100021624963870b099a0b6c37e802b102e016c204801d29de027200ec16b003a05ea015c4f502f20092004c1b3003606b4a48815d036200240ca8761005200ac089802d00961c2c358851d2161012e00d81970582055a016c1b1036606b400d802b08ee5244004815d0b124adc02d924f0c6a1c4c01694ef0095044e07680c3025a569c086404b813a51f421284b6805b05ecaf8859d04a60552015c00902ba00ac3b9804b080d00ae0d981ad032a1d842b680090002006c014815d0362060c015854d08fe151c16d802d0e1658ac44b8025032e0d4c0bc816102260254017402b836606b40ca87610ada52440d880090002)) (q (ReplayFast.packedGroup 6 0x440b180150499006e03c806b00863ff200bc01700363e6c02f8e1c803701e40238e24802f005c7104007800e450c7ff80772271001e00d800700ce456200dd00700c6403a00bcf9700ae3ec200ac6ff0a390036233800c801300442eb8008801b126400f4009801200540088003001a005c00d80990afe008403d92112726183483191ed0062174414382250cd2016a010c0192a161a6c7fc824c8037003400b82390012004400a81b700061dac058817902ee006c01f90af014a007634d950a803718d40a7862b060e484422f93930afa105401a803b044a006c81c903b205a41341a78051043e040200dc27302820b240204019aa3e42ba00bc00900221dac7f0400d8012004400b8085001a00a200bc0090022006c03d809d009e005c0068019020641cc1c880a320fd0036258800c803700240088003003a006ca85869b0019007607e80f5208e410c03a9048802f03f407a8016801b1dac35d4009801200440db8003001a53a406a927500aa014c00e80252ad20eb40088003001206dc006857f003a0354a74927500a6015401295690042168c35591bb1ff202941a9860d00de08040464021804a1ac41d6400d80120074008855b001a01548589217003f1ac4012400d801200740088003001a020490b85330d5e00a2006c55b003a02ac940802f000200dc01c84d709a2007c2e78429004a16ec006401f8d3614ca00ec04928f9002600881b70012012404e849500f622c200dc01b003a41fc0359078803b011c03a9074803741f483b806d210500260088015036e000c00d80fd01f2387470f801d003e3ffc3118b5b01c213b4004802719ea0b24606401f892a015496680d1001e02b4075401d8afe09d200dc011003a041483e800700be41cc00d907e803b00447f38fe50086011c7f18fe90037015427692768033407c81180a32049005e81f90490146411a00ac1b90023007400f801b0022005400180a10eda06d400c874d00b2005c1a583690042532c9a1802b004603ec03e811d0f4e39e48fa956701be02d406e80730246029a011c2c5271602bc08e87a68043004400a876d00410066008876d003a005400c802182a20b14a6580d2803300cc00881b50eda007c00d801529fa0d3401181910056008407d80e900fa033c167833107060bc40b4801901b900860af82c5271602bc3d495a9004100ae04182c50151008e1e68010804315ec45f87b50e8601a4a92401f8022005400180e3058a0f34066401d802200541e6804a802f039c15d82c502920634049808726c60322002c00501fd00460018160801f15fc00791ab2061003e2bf928f1cea4962004c0b305820b246074003836606c4001801f02aa0024a7380d910a2104a004c0a1007a000c00f802100220b0404580090cee028401681128013000c00f80210582030c0be801b001e05ac01580450f4e22ec0048117002e04dc97682952a9d005e01080a1021e044a008c00301ca007c0aa801b001e00840b5863d0142025c04d814900fe569c09580110056011420887b102ae22e42488883022e0bac2bb80b8802319dc0164003836606c401180b7058e06c400d8165292e000ca7080828007006c72d8a49000618f40088017017650d43d388bb0012045c2bb946c8023006c72d8a49000602840868159021601342088801012a04ec07987a9236e0764008801d0696045c0a981aa8007056406080890006104205cd19b29261e9a05bc1b10036059405b9497003603b45248137059e396c04583a10142030c0be803d02d6042412c8e78816f06c4011d4e1004502ce1868cf6800f112400340a3888e001a04cc4c3000d02462228006811f110c0034079889e001a03bc43d000d01d621d800680e310e4003406d886e001a035c435000d019e219800680cb10c40034063885e001a030c42d000d017e229800680af11440034047889a001a022d4a902b9010e220800680771bc41ed4039830a002a018c03117f20b1c6184031858a0b2464e4025804a11b4003402d830600242c686ec805311ac05e8006804f0f7c003c029000e009c6cf8031020d009e0038029020e13b40148007020e009c0d98bb8804f00a4003802d1b32009c0508d9c804f009c0038029049a041a013c0270076001c01481070afa14f42ad8d952ac61a3a016c029000e365c0168039004e00ec022813f008622fc3da940519e63e8c36b925b1a72028428040438052001c6cb802d0072009c01d87a92716326c013800700521ea41e4838705a6041c021803a808b00a40038d97005a00e4013803b020e552c3da87a927160f2464d82d3070e010e2518f9f1b3900b6265857b004e00ec0148007033a041cafa86e327b2051c3518d390f6e1a043c084a30a1e36742078533008900a60dc8027007600a405c8379005a1ed43d491f51cf20244a018066805b06e401681b90eda06c4090940500c60eaca794031800e010a016d51b00d500a600a805e804f06dc0328007804e001c9ba8580804f009c00380b70afa1dac0148d0b0a62168c6e7855f00760aec65985a7004e02846ed80070ed602dc01483d9031600e40388d5080530b1c013800700520a6c6594029800e0a6c003802d00521d9c01d80271aa202dc0038ddb049204f4400806104c600e2016c027016e015c0034027806200b4163802716f100c6018802d000e) (q (ReplayFast.packedGroup 4 0x401a8003002a0cac38a40038002008400180090c7a484400c801d003500060008009001600340038039000a223a006c5cf0109002e01080090052009401680330046004a002c01f1fde00ec356802c800300040048005004200b424a800b0056012404e863d0029002e00380c70051000600480050002002c00f904b23560104016800d0061000600480050002002e24a8429113e16ec188802500ba012400740018006002400f8677018a032c01380330002002c0c2802f00f6020400b86af07d5002e0088477004e002c11882a8806b00ac00f80368057013c26e804a801700ac0058055249e16f42dd834109b1006e7fc8032802b00fc0224007800e006c0038015200201848044015800e01c4048913a801300d400a8008807f00fc023804c807f00fc0358043227900fe0289144806b00d401f405180c6456a026c04500ea028c89c403580961aac00a80350011012e0108716808b01148a1913b00da4532022c04522b201948b6404580c2023c8b1401182b60042007c00f0021006600c80108083027c008400b8016004201fc5a9002100f62eb8010807714cc008403989da004201bc24d002100d612e8010806716ac0084031a46e0042016d217002100ae8f58010804f15fc00840238ab20042010c76b0021007e2ad8010802b) (ReplayFast.packedGroup 0 0x1e80090042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34952 : (runProg 6 (evenMask 217) (s34952,get4 s34952 0) p34952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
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
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h60 h64 h76 h80 h92 h103 h104 h108 h120 h122 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z6841 u108 108),(R u1 Z3 1)⟩,⟨Z959,Z4451,Z959,Z959⟩,⟨Z1757,Z5325,Z1757,Z1757⟩,⟨(R u49 Z2588 49),Z5930,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3817,(R (R Z7151 u64 64) u104 104),(R u65 Z127 65)⟩,⟨Z1140,Z4619,Z1140,Z1140⟩,⟨Z1924,Z5436,Z1924,Z1924⟩,⟨Z2787,Z6134,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z366 8),Z4165,(R (R Z7587 u64 64) u92 92),(R u8 Z366 8)⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨Z2198,Z5542,Z2198,Z2198⟩,⟨Z3037,(R Z6406 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4306,(R (R (R Z7831 u64 64) u108 108) u122 122),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5217,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z5675,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,(R Z6576 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3656,(R Z6893 u104 104),(R u65 Z26 65)⟩,⟨Z991,Z4493,Z991,Z991⟩,⟨Z1800,Z5347,Z1800,Z1800⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6002 u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3855,(R Z7264 u64 64),(R u1 Z200 1)⟩,⟨Z1167,Z4702,Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z5458,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6192 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z488 76),Z4195,(R (R Z7696 u64 64) u92 92),(R u76 Z488 76)⟩,⟨Z1406,Z5137,Z1406,Z1406⟩,⟨(R Z2239 u108 108),Z5575,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6444,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4335,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5238,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2477 80),Z5718,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3427,(R Z6612 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R Z7000 u64 64),(R u1 Z43 1)⟩,⟨(R u24 Z1007 24),Z4527,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1829,Z5376,Z1829,Z1829⟩,⟨(R u124 Z2674 124),Z6038,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z281,Z3883,(R (R Z7376 u64 64) u104 104),Z281⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5064,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2041,Z5492,Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z6256,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4218,(R Z7740 u64 64),Z524⟩,⟨(R u29 Z1472 29),Z5160,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5603,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z6516 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4374,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1611 24),Z5263,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2510 113),Z5755,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R (R Z6652 u64 64) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,Z7085,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4565,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z5411,Z1860,Z1860⟩,⟨Z2754,Z6080,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z308 8),Z4137,(R Z7530 u64 64),(R u8 Z308 8)⟩,⟨Z1310,Z5090,Z1310,Z1310⟩,⟨Z2151,Z5520,Z2151,Z2151⟩,⟨Z3017,Z6368,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z547 76),Z4262,(R (R Z7775 u64 64) u104 104),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),Z5197,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z5652,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6544 u108 108),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z922,Z4403,Z922,Z922⟩,⟨Z1729,Z5297,Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z5802,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3559,(R Z6730 u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z6849 u108 108),(R u1 Z9 1)⟩,⟨Z968,Z4466,Z968,Z968⟩,⟨Z1761,Z5329,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z5962,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z139,Z3822,Z7174,Z139⟩,⟨(R Z1145 u88 88),Z4655,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z5442,Z1943,Z1943⟩,⟨(R Z2813 u39 39),(R Z6142 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z406,Z4171,(R Z7596 u64 64),Z406⟩,⟨Z1368,Z5116,Z1368,Z1368⟩,⟨Z2210,Z5549,Z2210,Z2210⟩,⟨Z3051,Z6414,Z3051,Z3051⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u93 Z1532 93),Z5223,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),Z5692,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z6584,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z6903,(R u65 Z30 65)⟩,⟨(R u24 Z995 24),Z4506,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1815,Z5357,Z1815,Z1815⟩,⟨(R (R Z2654 u56 56) u60 60),Z6010,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,Z7310,(R u1 Z213 1)⟩,⟨Z1193,Z4707,Z1193,Z1193⟩,⟨(R u103 Z2016 103),Z5464,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2833 103),(R Z6206 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z496 76),Z4199,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u76 Z496 76)⟩,⟨(R Z1410 u92 92),Z5142,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2244,Z5586,Z2244,Z2244⟩,⟨Z3176,(R Z6493 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u80 Z759 80),Z4348,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1580 93),Z5246,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z5724,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3452,(R Z6624 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7010 u104 104),(R u65 Z62 65)⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨Z1833,Z5383,Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z6052,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z291,Z4123,(R Z7493 u104 104),Z291⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5071,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2083,Z5498,Z2083,Z2083⟩,⟨Z2952,Z6272,Z2952,Z2952⟩⟩,⟨⟨(R Z533 u12 12),Z4227,(R Z7744 u104 104),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),Z5176,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5610,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,(R Z6528 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4380,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1648 80),Z5270,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2517 113),Z5768,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R Z6664 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,Z7089,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4583,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u108 108),Z5420,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2764 120),Z6088,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z343,Z4143,Z7534,Z343⟩,⟨Z1322,Z5095,Z1322,Z1322⟩,⟨(R Z2158 u46 46),Z5525,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3022 u60 60),(R Z6376 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z554,Z4268,(R Z7790 u64 64),Z554⟩,⟨Z1500,Z5202,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z5657,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3305 120),Z6552,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z926,Z4418,Z926,Z926⟩,⟨Z1734,Z5305,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z5810,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z6742,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z6857 u104 104),(R u1 Z18 1)⟩,⟨Z980,Z4470,Z980,Z980⟩,⟨(R Z1786 u39 39),Z5334,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z5980,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3830,(R Z7207 u104 104),(R u76 Z175 76)⟩,⟨(R u24 Z1149 24),Z4671,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1950 u46 46),Z5447,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2818 120),Z6152,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R (R Z7605 u104 104) u108 108),(R u65 Z441 65)⟩,⟨Z1380,Z5125,Z1380,Z1380⟩,⟨Z2229,Z5554,Z2229,Z2229⟩,⟨(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),(R Z6422 u108 108),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z696 u46 46),Z4322,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u93 Z1536 93),Z5228,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z5701,Z2435,Z2435⟩,⟨Z3359,(R Z6597 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z6951 u104 104),Z35⟩,⟨Z999,Z4515,Z999,Z999⟩,⟨Z1821,Z5364,Z1821,Z1821⟩,⟨(R u124 Z2662 124),(R Z6020 u122 122),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,Z7314,(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z4732,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),Z5471,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2877 120),(R Z6224 u122 122),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4206,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u76 Z500 76)⟩,⟨Z1415,Z5148,Z1415,Z1415⟩,⟨(R (R Z2266 u12 12) u60 60),Z5592,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3205 u122 122),(R Z6500 u92 92),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4362,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),Z5251,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),Z5737,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,(R Z6630 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R (R Z7021 u64 64) u108 108),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z4547,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,Z5389,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6064,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4128,(R (R Z7514 u92 92) u104 104),(R Z295 u72 72)⟩,⟨Z1278,Z5078,Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z5509,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2967 u60 60),Z6288,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4246,(R Z7750 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),Z5182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5616,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3292 120),Z6533,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z900,Z4388,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5276,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z5774,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z6676,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R (R Z7127 u64 64) u92 92),(R u1 Z103 1)⟩,⟨Z1102,Z4593,Z1102,Z1102⟩,⟨(R u45 Z1879 45),Z5425,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2773 120),Z6108,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4148,(R Z7541 u104 104),(R Z347 u72 72)⟩,⟨Z1330,Z5101,Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z5531,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3028 124),Z6384,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,Z4275,(R (R Z7799 u104 104) u108 108),Z564⟩,⟨(R u29 Z1504 29),Z5208,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5663,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z6564,Z3319,Z3319⟩⟩,⟨⟨Z931,Z4426,Z931,Z931⟩,⟨Z1749,Z5314,Z1749,Z1749⟩,⟨(R Z2574 u122 122),Z5842,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3586,(R Z6799 u108 108),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z6884,(R u65 Z22 65)⟩,⟨Z986,Z4478,Z986,Z986⟩,⟨(R u103 Z1796 103),Z5340,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2616 113),Z5994,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z3850,Z7248,Z183⟩,⟨(R u24 Z1154 24),Z4687,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1969,Z5453,Z1969,Z1969⟩,⟨(R u120 Z2822 120),Z6180,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z478,Z4191,(R Z7688 u92 92),Z478⟩,⟨Z1386,Z5129,Z1386,Z1386⟩,⟨Z2235,Z5567,Z2235,Z2235⟩,⟨Z3105,Z6430,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z712 80),Z4328,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1556 29),Z5234,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5711,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3420,(R (R Z6604 u104 104) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z6963 u104 104),(R u1 Z39 1)⟩,⟨Z1003,Z4519,Z1003,Z1003⟩,⟨Z1825,Z5371,Z1825,Z1825⟩,⟨(R u124 Z2669 124),Z6030,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z261 8),Z3879,(R Z7354 u104 104),(R u8 Z261 8)⟩,⟨(R u24 Z1203 24),Z5060,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5476,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6242,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z504,Z4211,(R Z7733 u104 104),Z504⟩,⟨(R (R Z1437 u12 12) u60 60),Z5155,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5598,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3209 u122 122),(R (R Z6508 u92 92) u108 108),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4367,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1594 93),Z5258,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5745,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R (R Z6644 u108 108) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7061 u108 108),(R u65 Z70 65)⟩,⟨Z1042,Z4552,Z1042,Z1042⟩,⟨Z1844,Z5403,Z1844,Z1844⟩,⟨Z2742,(R Z6072 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R Z299 u72 72),Z4133,Z7522,(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),Z5086,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z5514,Z2133,Z2133⟩,⟨Z3011,(R Z6360 u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z543 76),Z4251,(R (R Z7769 u104 104) u108 108),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),Z5193,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z5638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3296 124),(R Z6540 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z907,Z4399,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5283,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z5782,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3525,(R Z6711 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7139,(R u65 Z117 65)⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5431,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R Z6126 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4161,(R (R Z7545 u64 64) u104 104),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R Z1356 u92 92) u122 122),Z5105,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5536,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u124 Z3032 124),(R Z6397 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4292,(R (R Z7807 u64 64) u104 104),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1508 29),Z5212,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z5670,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3325,(R Z6569 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z936,Z4432,Z936,Z936⟩,⟨Z1753,Z5318,Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z5862,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,(R Z6833 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z6842,(R u1 Z5 1)⟩,⟨Z960,Z4452,Z960,Z960⟩,⟨Z1758,Z5326,Z1758,Z1758⟩,⟨(R u49 Z2589 49),Z5954,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3818,(R Z7152 u108 108),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z4620,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z5437,Z1936,Z1936⟩,⟨Z2802,Z6136,Z2802,Z2802⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4167,Z7588,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨Z2199,Z5544,Z2199,Z2199⟩,⟨Z3042,(R Z6408 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4310,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5220,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z5678,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,Z6578,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R Z6894 u108 108),(R u65 Z27 65)⟩,⟨Z992,Z4494,Z992,Z992⟩,⟨(R u103 Z1808 103),Z5351,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u56 56),(R Z6004 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3856,(R (R Z7277 u64 64) u108 108),(R u1 Z201 1)⟩,⟨Z1186,Z4703,Z1186,Z1186⟩,⟨Z1975,Z5459,Z1975,Z1975⟩,⟨(R u103 Z2830 103),Z6196,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4196,(R (R Z7697 u92 92) u104 104),(R u76 Z489 76)⟩,⟨(R Z1407 u92 92),Z5138,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2240 u108 108),Z5576,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6445 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4336,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5240,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5719,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3428,(R Z6614 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7001 u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z1008 24),Z4529,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1830,Z5377,Z1830,Z1830⟩,⟨Z2681,Z6046,Z2681,Z2681⟩⟩,⟨⟨Z282,Z3885,(R (R Z7382 u64 64) u108 108),Z282⟩,⟨(R u24 Z1212 24),Z5066,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2043 8),Z5493,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2934 113),Z6260,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,Z4219,(R (R Z7741 u104 104) u108 108),Z525⟩,⟨(R u29 Z1475 29),Z5163,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z5606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z6518 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4377,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1617 24),Z5266,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2513 113),Z5756,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,Z6654,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,Z7086,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5417,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2757 u56 56),Z6082,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z340,Z4139,(R Z7531 u104 104),Z340⟩,⟨Z1311,Z5091,Z1311,Z1311⟩,⟨Z2152,Z5521,Z2152,Z2152⟩,⟨Z3018,(R Z6370 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z548 76),Z4264,(R Z7776 u108 108),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z5198,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z5653,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3302 124),Z6546,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z923,Z4414,Z923,Z923⟩,⟨Z1730,Z5298,Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z5805,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,Z6738,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,Z6850,(R u1 Z11 1)⟩,⟨Z969,Z4467,Z969,Z969⟩,⟨Z1762,Z5330,Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z5974,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z3823,Z7202,Z141⟩,⟨Z1146,Z4656,Z1146,Z1146⟩,⟨(R Z1946 u46 46),Z5443,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2815 120),(R Z6144 u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4172,(R Z7597 u104 104),(R u1 Z408 1)⟩,⟨Z1369,Z5117,Z1369,Z1369⟩,⟨Z2211,Z5550,Z2211,Z2211⟩,⟨(R u124 Z3083 124),Z6416,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4316,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1533 93),Z5224,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5693,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3352,Z6588,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z6909 u104 104),(R u65 Z31 65)⟩,⟨(R u24 Z996 24),Z4507,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,Z5358,Z1818,Z1818⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6012,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7311,(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z4708,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2019 103),Z5466,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2867 120),(R Z6208 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4200,(R (R Z7706 u92 92) u104 104),(R u76 Z497 76)⟩,⟨(R Z1411 u92 92),Z5143,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2247,Z5587,Z2247,Z2247⟩,⟨(R Z3180 u64 64),(R Z6494 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z776,Z4350,Z776,Z776⟩,⟨(R u93 Z1581 93),Z5247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5732,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3454,(R (R Z6625 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7011 u104 104),(R u65 Z63 65)⟩,⟨Z1031,Z4535,Z1031,Z1031⟩,⟨Z1834,Z5384,Z1834,Z1834⟩,⟨(R u49 Z2693 49),(R Z6058 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z292,Z4124,(R Z7494 u108 108),Z292⟩,⟨(R (R u24 Z1223 24) u56 56),Z5072,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u45 Z2084 45),Z5501,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,Z6276,Z2953,Z2953⟩⟩,⟨⟨(R Z534 u12 12),Z4231,(R (R Z7747 u64 64) u104 104),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),Z5177,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5611,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,(R (R Z6530 u64 64) u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5271,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2518 113),Z5769,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,Z6668,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7091,(R u1 Z100 1)⟩,⟨Z1091,Z4584,Z1091,Z1091⟩,⟨(R (R Z1869 u104 104) u108 108),Z5421,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2770,(R Z6092 u122 122),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z344 103),Z4144,(R Z7538 u64 64),(R u103 Z344 103)⟩,⟨Z1323,Z5096,Z1323,Z1323⟩,⟨Z2171,Z5526,Z2171,Z2171⟩,⟨(R Z3023 u60 60),Z6378,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z555,Z4270,(R (R Z7795 u64 64) u122 122),Z555⟩,⟨(R u29 Z1501 29),Z5203,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z5658,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6554,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z927,Z4419,Z927,Z927⟩,⟨Z1735,Z5306,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z5816,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,(R Z6747 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z6862 u64 64) u104 104),(R u65 Z19 65)⟩,⟨Z983,Z4471,Z983,Z983⟩,⟨(R Z1787 u39 39),Z5335,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z5988 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3843,(R Z7208 u108 108),(R u76 Z176 76)⟩,⟨(R u24 Z1151 24),Z4672,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1957,Z5448,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6160 u122 122),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z455,Z4187,(R (R Z7611 u64 64) u104 104),Z455⟩,⟨Z1381,Z5126,Z1381,Z1381⟩,⟨Z2230,Z5557,Z2230,Z2230⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R Z6424 u108 108),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4325,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,Z5229,Z1553,Z1553⟩,⟨Z2440,Z5707,Z2440,Z2440⟩,⟨Z3395,(R Z6599 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z6952 u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z1000 24),Z4516,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1822,Z5366,Z1822,Z1822⟩,⟨(R u124 Z2663 124),Z6024,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z244,Z3876,Z7315,Z244⟩,⟨(R Z1199 u88 88),Z5057,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2023 103),Z5472,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6228,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4207,(R (R Z7726 u64 64) u92 92),(R u76 Z501 76)⟩,⟨Z1418,Z5150,Z1418,Z1418⟩,⟨(R (R Z2267 u12 12) u60 60),Z5593,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3206 u122 122),(R (R Z6502 u92 92) u104 104),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4363,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z5253,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z5738,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,(R Z6632 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7039,(R u65 Z67 65)⟩,⟨(R Z1039 u92 92),Z4548,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1838,Z5397,Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z6066,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4130,(R (R Z7515 u92 92) u108 108),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),Z5079,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5510,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2968 u60 60),(R Z6292 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4247,(R (R Z7753 u64 64) u108 108),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),Z5185,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5620,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,Z6534,Z3293,Z3293⟩⟩,⟨⟨Z903,Z4393,Z903,Z903⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5278,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z6680 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R Z7129 u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z1107 24),Z4594,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1880 45),Z5426,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2774 120),Z6113,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4151,(R Z7542 u104 104),(R u8 Z354 8)⟩,⟨Z1332,Z5102,Z1332,Z1332⟩,⟨(R (R Z2185 u108 108) u122 122),Z5532,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u124 Z3029 124),Z6386,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4276,(R (R (R Z7800 u104 104) u108 108) u122 122),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),Z5209,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z5665,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,(R Z6565 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z932,Z4427,Z932,Z932⟩,⟨Z1750,Z5315,Z1750,Z1750⟩,⟨Z2575,Z5852,Z2575,Z2575⟩,⟨Z3587,(R Z6807 u92 92),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z6887,(R u65 Z23 65)⟩,⟨Z988,Z4486,Z988,Z988⟩,⟨(R u103 Z1797 103),Z5341,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3852,(R Z7249 u104 104),(R u76 Z187 76)⟩,⟨(R u24 Z1155 24),Z4688,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1971 u104 104),Z5454,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6182,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4192,(R (R Z7689 u92 92) u104 104),(R Z481 u12 12)⟩,⟨Z1400,Z5131,Z1400,Z1400⟩,⟨(R Z2236 u108 108),Z5570,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6432,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,Z4332,Z722,Z722⟩,⟨(R u29 Z1557 29),Z5235,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5712,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3422,(R Z6606 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R (R Z6984 u92 92) u104 104),(R u1 Z40 1)⟩,⟨Z1004,Z4520,Z1004,Z1004⟩,⟨Z1826,Z5372,Z1826,Z1826⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6034,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u8 Z262 8),Z3880,(R Z7363 u108 108),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5061,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5479,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6244,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z505,Z4212,(R Z7734 u108 108),Z505⟩,⟨(R (R Z1438 u12 12) u60 60),Z5156,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2313 109),Z5599,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R Z6510 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4368,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1595 93),Z5259,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z5746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z6648 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,Z7066,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5406,Z1847,Z1847⟩,⟨Z2743,(R Z6074 u108 108),Z2743,Z2743⟩⟩,⟨⟨Z300,Z4134,(R Z7523 u104 104),Z300⟩,⟨(R u93 Z1293 93),Z5087,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨Z3012,Z6362,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z544 76),Z4252,(R Z7770 u104 104),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z5194,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5641,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3297 124),(R Z6541 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z908,Z4400,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5284,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z5788,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z6712 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R Z7144 u64 64),(R u65 Z118 65)⟩,⟨Z1120,Z4604,Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z5432,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6128 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z360 8),Z4162,(R Z7546 u108 108),(R u8 Z360 8)⟩,⟨(R (R Z1357 u92 92) u122 122),Z5106,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨(R u124 Z3033 124),(R Z6398 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4294,(R (R (R Z7816 u64 64) u104 104) u122 122),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1509 29),Z5213,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),Z5671,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,(R Z6570 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z941,Z4435,Z941,Z941⟩,⟨Z1754,Z5320,Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z5868,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3596,(R (R Z6838 u64 64) u92 92),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z6847 u64 64),(R u1 Z6 1)⟩,⟨Z962,Z4462,Z962,Z962⟩,⟨Z1759,Z5327,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z5956,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3820,(R (R Z7157 u64 64) u108 108),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z4650,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z5438,Z1937,Z1937⟩,⟨Z2805,(R Z6138 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4168,(R Z7589 u104 104),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1363,Z5114,Z1363,Z1363⟩,⟨Z2205,Z5545,Z2205,Z2205⟩,⟨Z3044,Z6410,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4311,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5221,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5679,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3339,Z6580,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z6895,(R u65 Z28 65)⟩,⟨Z993,Z4495,Z993,Z993⟩,⟨(R u103 Z1809 103),Z5352,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2652 u60 60),Z6006,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3857,Z7307,(R u1 Z206 1)⟩,⟨Z1190,Z4704,Z1190,Z1190⟩,⟨(R Z1976 u104 104),Z5462,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,(R Z6202 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z491,Z4197,(R (R Z7698 u92 92) u108 108),Z491⟩,⟨(R Z1408 u92 92),Z5139,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2241,Z5579,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6447 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4342,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z5242,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z5720,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3430,(R Z6616 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3730,(R Z7008 u64 64),(R u1 Z45 1)⟩,⟨Z1018,Z4530,Z1018,Z1018⟩,⟨Z1831,Z5380,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z6048,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z3886,(R Z7490 u92 92),Z283⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5067,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2045 8),Z5494,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2939 113),(R Z6264 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z530,Z4220,(R Z7742 u104 104),Z530⟩,⟨(R u29 Z1476 29),Z5164,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z5607,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,(R Z6520 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4378,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5267,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z5759,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7087 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4571,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5418,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2762 120),Z6084,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4140,(R Z7532 u108 108),(R u103 Z341 103)⟩,⟨Z1316,Z5092,Z1316,Z1316⟩,⟨Z2156,Z5522,Z2156,Z2156⟩,⟨(R Z3020 u60 60),(R Z6371 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z550,Z4266,(R Z7778 u108 108),Z550⟩,⟨(R u93 Z1498 93),Z5199,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z5654,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3303 124),Z6548,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z924,Z4415,Z924,Z924⟩,⟨Z1731,Z5301,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z5806,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,(R Z6740 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z6855 u64 64),(R u1 Z15 1)⟩,⟨Z970,Z4468,Z970,Z970⟩,⟨Z1763,Z5331,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z5976,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3824,(R Z7204 u92 92),(R u8 Z160 8)⟩,⟨(R Z1147 u88 88),Z4667,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1948 u46 46),Z5444,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6148,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4183,(R Z7598 u108 108),(R u1 Z414 1)⟩,⟨Z1370,Z5118,Z1370,Z1370⟩,⟨Z2212,Z5552,Z2212,Z2212⟩,⟨(R u124 (R (R Z3099 u108 108) u122 122) 124),(R Z6418 u104 104),(R u124 (R (R Z3099 u108 108) u122 122) 124),(R u124 (R (R Z3099 u108 108) u122 122) 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4318,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),Z5225,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5696,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3355,(R Z6592 u122 122),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z6924 u104 104),(R u65 Z32 65)⟩,⟨Z997,Z4510,Z997,Z997⟩,⟨Z1819,Z5362,Z1819,Z1819⟩,⟨(R u120 Z2660 120),Z6014,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R Z7312 u104 104),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z4730,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2020 103),Z5467,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2868 120),Z6212,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4202,(R (R (R Z7711 u64 64) u92 92) u104 104),(R u76 Z498 76)⟩,⟨Z1412,Z5146,Z1412,Z1412⟩,⟨Z2253,Z5588,Z2253,Z2253⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6496 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4351,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1582 93),Z5248,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z5733,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,(R (R Z6626 u64 64) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R (R Z7013 u104 104) u122 122),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4536,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1835,Z5385,Z1835,Z1835⟩,⟨(R u49 Z2694 49),(R Z6060 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z293,Z4126,Z7495,Z293⟩,⟨Z1254,Z5073,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z5502,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,Z6280,Z2964,Z2964⟩⟩,⟨⟨(R Z535 u12 12),Z4234,(R Z7748 u108 108),(R Z535 u12 12)⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5612,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R (R Z6531 u64 64) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z883,Z4386,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5272,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z5772,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,(R Z6672 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,Z7093,(R u1 Z101 1)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨(R (R Z1870 u104 104) u108 108),Z5422,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2771 120),Z6102,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4146,(R (R Z7539 u104 104) u108 108),(R u103 Z345 103)⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨Z2180,Z5527,Z2180,Z2180⟩,⟨(R Z3024 u60 60),Z6380,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z556,Z4272,(R (R Z7797 u104 104) u108 108),Z556⟩,⟨(R u29 Z1502 29),Z5206,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,Z5661,Z2381,Z2381⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6556,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z928,Z4420,Z928,Z928⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z5838,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3582,(R Z6795 u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z6863 u108 108),(R u65 Z20 65)⟩,⟨Z984,Z4474,Z984,Z984⟩,⟨(R Z1788 u39 39),Z5338,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z5990,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3847,Z7209,(R u76 Z181 76)⟩,⟨(R u24 Z1152 24),Z4675,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨(R u120 Z2820 120),(R Z6168 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,Z4188,(R Z7612 u108 108),Z459⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨Z2231,Z5558,Z2231,Z2231⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6426,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4326,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1554 29),Z5230,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5708,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3413,(R Z6600 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z6953,(R u1 Z37 1)⟩,⟨(R u24 Z1001 24),Z4517,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1823,Z5367,Z1823,Z1823⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6026 u64 64),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z247,Z3877,(R (R Z7352 u64 64) u92 92),Z247⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨(R (R u103 Z2024 103) u104 104),Z5474,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6232 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z502,Z4208,(R (R Z7729 u64 64) u92 92),Z502⟩,⟨Z1424,Z5151,Z1424,Z1424⟩,⟨(R (R Z2268 u12 12) u60 60),Z5596,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3207 u122 122),(R (R Z6504 u92 92) u104 104),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4364,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1592 93),Z5256,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),Z5741,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,(R Z6636 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7054,(R u65 Z68 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4550,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1839,Z5401,Z1839,Z1839⟩,⟨Z2731,Z6068,Z2731,Z2731⟩⟩,⟨⟨(R Z297 u72 72),Z4131,(R Z7516 u92 92),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),Z5082,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5511,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),Z6350,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4248,(R Z7758 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z5186,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z5623,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,Z6536,Z3294,Z3294⟩⟩,⟨⟨Z905,Z4394,Z905,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5279,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z5778,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3519,Z6696,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7137 u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),Z4595,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1894 u39 39),Z5429,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2775 120),Z6115,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4152,(R (R Z7543 u104 104) u122 122),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1354 u92 92),Z5103,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5533,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u124 Z3030 124),(R Z6392 u122 122),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4280,(R (R Z7801 u104 104) u108 108),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),Z5210,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z5666,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,(R Z6567 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z933,Z4430,Z933,Z933⟩,⟨Z1751,Z5316,Z1751,Z1751⟩,⟨(R u49 Z2576 49),Z5855,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,(R Z6811 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z6890 u92 92),(R u65 Z24 65)⟩,⟨Z989,Z4487,Z989,Z989⟩,⟨(R u103 Z1798 103),Z5342,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R Z5998 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R Z190 u72 72),Z3853,(R Z7256 u64 64),(R Z190 u72 72)⟩,⟨(R u24 Z1158 24),Z4691,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1972 u104 104),Z5455,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2827 103),Z6184,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z483 u12 12),Z4193,(R (R Z7690 u92 92) u108 108),(R Z483 u12 12)⟩,⟨Z1401,Z5133,Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z5571,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6436,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z724,Z4333,Z724,Z724⟩,⟨(R u29 Z1564 29),Z5236,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5715,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3424,(R Z6608 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R (R Z6991 u64 64) u92 92),(R u1 Z41 1)⟩,⟨Z1005,Z4525,Z1005,Z1005⟩,⟨Z1827,Z5373,Z1827,Z1827⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6035,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R u8 Z263 8),Z3881,(R Z7369 u64 64),(R u8 Z263 8)⟩,⟨(R u24 Z1206 24),Z5062,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5480,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6250 u92 92),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z510,Z4215,Z7735,Z510⟩,⟨(R u29 Z1468 29),Z5158,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5601,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R Z6512 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4369,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5261,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R (R Z6650 u64 64) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z7082,Z87⟩,⟨(R u29 Z1051 29),Z4556,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z5407,Z1848,Z1848⟩,⟨Z2751,(R Z6076 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z302 8),Z4135,(R Z7524 u108 108),(R u8 Z302 8)⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨Z2140,Z5516,Z2140,Z2140⟩,⟨Z3015,Z6364,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z545 76),Z4254,(R Z7771 u104 104),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z5195,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5642,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3298 120),(R Z6542 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z920,Z4401,Z920,Z920⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z5797,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3545,Z6713,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R (R Z7145 u104 104) u108 108),(R u65 Z125 65)⟩,⟨Z1127,Z4615,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5433,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,Z6130,Z2780,Z2780⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4163,(R (R Z7551 u64 64) u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1358 u122 122),Z5108,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2192,Z5540,Z2192,Z2192⟩,⟨(R u124 Z3034 124),(R Z6399 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4295,(R (R Z7822 u64 64) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5215,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z5673,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3330,(R Z6572 u104 104),Z3330,Z3330⟩⟩,⟨⟨Z957,Z4448,Z957,Z957⟩,⟨Z1755,Z5321,Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z5898,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,Z6839,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z6848 u104 104),(R u1 Z7 1)⟩,⟨Z967,Z4463,Z967,Z967⟩,⟨Z1760,Z5328,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z5958,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3821,(R Z7169 u64 64),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z4652,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6140 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4170,(R Z7590 u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨Z1366,Z5115,Z1366,Z1366⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨Z3045,Z6412,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4312,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5222,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z5688,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3341,Z6582,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z6900 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z994 24),Z4496,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1810 103),Z5353,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6008,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R Z7309 u92 92),(R u1 Z207 1)⟩,⟨Z1191,Z4706,Z1191,Z1191⟩,⟨(R u103 Z2015 103),Z5463,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2832 103),(R Z6204 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z492,Z4198,(R (R Z7704 u64 64) u92 92),Z492⟩,⟨(R Z1409 u92 92),Z5141,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2243,Z5580,Z2243,Z2243⟩,⟨Z3158,(R Z6448 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z758 80),Z4344,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),Z5245,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),Z5723,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3451,(R (R Z6620 u104 104) u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z61,Z3732,(R (R Z7009 u104 104) u108 108),Z61⟩,⟨Z1019,Z4531,Z1019,Z1019⟩,⟨Z1832,Z5381,Z1832,Z1832⟩,⟨(R u49 Z2687 49),Z6050,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z290,Z4122,Z7492,Z290⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5068,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u8 Z2048 8),Z5497,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2942 u122 122),(R Z6268 u108 108),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z531,Z4226,(R Z7743 u104 104),Z531⟩,⟨(R u29 Z1483 29),Z5173,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3259,(R (R Z6524 u92 92) u122 122),Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4379,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1642 80),Z5268,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2516 113),Z5760,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,Z6660,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R Z7088 u108 108),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4572,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),Z5419,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2763 120),Z6086,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4142,Z7533,(R u103 Z342 103)⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨(R Z2157 u46 46),Z5523,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3021 u60 60),(R Z6372 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z551,Z4267,(R (R Z7781 u64 64) u108 108),Z551⟩,⟨(R u93 Z1499 93),Z5201,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5656,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3304 120),Z6550,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z925,Z4416,Z925,Z925⟩,⟨Z1733,Z5302,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z5809,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z6741 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R (R Z6856 u104 104) u108 108),(R u1 Z16 1)⟩,⟨Z979,Z4469,Z979,Z979⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z5978,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3825,Z7206,(R Z165 u12 12)⟩,⟨Z1148,Z4670,Z1148,Z1148⟩,⟨(R Z1949 u46 46),Z5445,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2817 120),Z6150,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R Z7604 u64 64),(R u65 Z434 65)⟩,⟨Z1376,Z5122,Z1376,Z1376⟩,⟨Z2215,Z5553,Z2215,Z2215⟩,⟨(R u124 (R (R Z3100 u92 92) u122 122) 124),(R Z6420 u104 104),(R u124 (R (R Z3100 u92 92) u122 122) 124),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4321,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1535 93),Z5226,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z5700,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3357,Z6596,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z6946,(R u65 Z34 65)⟩,⟨Z998,Z4512,Z998,Z998⟩,⟨Z1820,Z5363,Z1820,Z1820⟩,⟨(R u120 Z2661 120),Z6016,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7313 u108 108),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z4731,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),Z5468,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2871 120),Z6216,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4203,(R (R Z7712 u92 92) u108 108),(R u76 Z499 76)⟩,⟨Z1414,Z5147,Z1414,Z1414⟩,⟨(R Z2264 u12 12),Z5591,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6498 u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4352,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1583 93),Z5249,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),Z5736,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3456,(R (R Z6628 u64 64) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R (R Z7015 u64 64) u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4546,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1836,Z5388,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z6062,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4127,(R Z7513 u92 92),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),Z5074,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5508,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,(R Z6284 u122 122),Z2965,Z2965⟩⟩,⟨⟨(R Z536 u12 12),Z4235,(R Z7749 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),Z5181,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5615,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3291 124),(R (R Z6532 u64 64) u92 92),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z894,Z4387,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5275,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z5773,Z2522,Z2522⟩,⟨Z3505,Z6674,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7106 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),Z4588,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1871,Z5424,Z1871,Z1871⟩,⟨(R u120 Z2772 120),Z6106,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u103 Z346 103),Z4147,(R Z7540 u104 104),(R u103 Z346 103)⟩,⟨Z1329,Z5100,Z1329,Z1329⟩,⟨(R (R Z2183 u108 108) u122 122),Z5530,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u124 Z3026 124),Z6382,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z557,Z4273,(R (R Z7798 u104 104) u108 108),Z557⟩,⟨(R u29 Z1503 29),Z5207,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z5662,Z2382,Z2382⟩,⟨Z3318,(R Z6560 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z930,Z4422,Z930,Z930⟩,⟨Z1737,Z5313,Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z5841,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,(R Z6798 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z6868 u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z985,Z4476,Z985,Z985⟩,⟨Z1789,Z5339,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z5992,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3849,(R (R Z7247 u64 64) u92 92),(R u76 Z182 76)⟩,⟨(R u24 Z1153 24),Z4676,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1968,Z5452,Z1968,Z1968⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6172,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z466,Z4190,(R (R Z7617 u64 64) u108 108),Z466⟩,⟨Z1383,Z5128,Z1383,Z1383⟩,⟨Z2232,Z5566,Z2232,Z2232⟩,⟨(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),Z6428,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4327,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1555 29),Z5233,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5710,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3417,(R (R Z6602 u104 104) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R Z6958 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z1002 24),Z4518,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1824,Z5368,Z1824,Z1824⟩,⟨(R u120 Z2667 120),(R Z6028 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u8 Z249 8),Z3878,Z7353,(R u8 Z249 8)⟩,⟨(R u24 Z1202 24),Z5059,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5475,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6240,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z503,Z4210,(R (R (R Z7731 u64 64) u92 92) u122 122),Z503⟩,⟨(R Z1434 u12 12),Z5152,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2303 45),Z5597,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3208,(R (R Z6506 u92 92) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4366,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1593 93),Z5257,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),Z5742,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,(R (R Z6643 u108 108) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7059,(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4551,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1840,Z5402,Z1840,Z1840⟩,⟨Z2734,(R Z6070 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z298,Z4132,(R (R Z7521 u64 64) u92 92),Z298⟩,⟨(R u93 Z1287 93),Z5083,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5512,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6352,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z542 76),Z4250,(R (R Z7767 u64 64) u122 122),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),Z5192,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z5624,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6538 u104 104),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z906,Z4396,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z5781,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,(R (R Z6708 u64 64) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z7138 u108 108),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),Z4599,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5430,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2776 120),Z6118,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z357 8),Z4155,(R Z7544 u104 104),(R u8 Z357 8)⟩,⟨(R (R Z1355 u92 92) u122 122),Z5104,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R Z2187 u122 122),Z5535,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u124 Z3031 124),Z6396,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4288,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1507 29),Z5211,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z5667,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3324,(R Z6568 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z934,Z4431,Z934,Z934⟩,⟨Z1752,Z5317,Z1752,Z1752⟩,⟨(R u49 Z2577 49),Z5856,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3591,Z6812,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z6891,(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z4488,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1799,Z5345,Z1799,Z1799⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6000 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z7258 u108 108),(R u1 Z195 1)⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨(R Z1973 u104 104),Z5457,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,(R Z6190 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z486 76),Z4194,(R Z7691 u92 92),(R u76 Z486 76)⟩,⟨Z1404,Z5136,Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z5572,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6440 u122 122),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),Z4334,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),Z5237,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2471 80),Z5716,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3425,(R Z6610 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R Z6993 u104 104),(R u1 Z42 1)⟩,⟨(R u24 Z1006 24),Z4526,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,Z5375,Z1828,Z1828⟩,⟨(R u120 Z2673 120),Z6036,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z267,Z3882,(R (R Z7370 u104 104) u108 108),Z267⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5063,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u103 Z2029 103),Z5489,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),(R Z6252 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4216,Z7737,Z512⟩,⟨(R u29 Z1471 29),Z5159,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z5602,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z6514 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4370,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z5754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R (R Z6651 u64 64) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7084 u92 92),Z88⟩,⟨Z1065,Z4564,Z1065,Z1065⟩,⟨Z1854,Z5410,Z1854,Z1854⟩,⟨Z2752,Z6078,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z305 8),Z4136,Z7525,(R u8 Z305 8)⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2150,Z5519,Z2150,Z2150⟩,⟨Z3016,Z6366,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z546 76),Z4258,(R Z7772 u104 104),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),Z5196,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z5646,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u120 Z3299 120),(R Z6543 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z921,Z4402,Z921,Z921⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z5801,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3555,(R Z6723 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R Z7146 u104 104),(R u65 Z126 65)⟩,⟨Z1128,Z4618,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5434,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2785,Z6132,Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4164,(R Z7582 u92 92),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R Z1359 u92 92) u122 122),Z5109,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨Z2197,Z5541,Z2197,Z2197⟩,⟨(R u124 Z3035 124),(R Z6400 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4296,(R (R Z7826 u64 64) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5216,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5674,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3331,(R Z6574 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z958,Z4450,Z958,Z958⟩,⟨Z1756,Z5322,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R Z5926 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,(R Z6840 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34952 ok34952)
