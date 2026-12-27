import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s38251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14020088513050675347516) (lf 7969876222341210996748) (lf 90117)) (node (lf 10478164998020038557708) (lf 95662008287260) (lf 7674728331454972461094) (lf 10478164998020038557708)) (node (lf 1400987) (lf 7896107267041817853976) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571222) (lf 828740405016592398) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 4899020805) (lf 3490079) (lf 1153030365788028942) (lf 4899020805)) (node (lf 3154485291) (lf 1008905279020490804) (lf 7305793459875714990136) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 1008916274136809500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305037) (lf 1107976778201088038) (lf 15101305037) (lf 15101305037))) (node (node (lf 9346855575561) (lf 3408201) (lf 1044925283570057238) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 1135030264486920288) (lf 1153051260267364422) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 7822338317239982850094) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 1044912088490803208) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 7231952429390097743908) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 900799095546380304) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206673) (lf 918844280381472840) (lf 15101206673) (lf 15101206673)) (node (lf 16040730801) (lf 7674737322161552801800) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 1597579) (lf 140753999085758) (lf 140753058758668) (lf 1597579)) (node (lf 4362313745) (lf 5235040284) (lf 9076770953051996094502) (lf 4362313745)) (node (lf 12685058221) (lf 9298167903037351002136) (lf 12685058221) (lf 12685058221)) (node (lf 48933972287513) (lf 882790749048438804) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 900803497552822404) (lf 3522861) (lf 6789077440436839301140) (lf 900803497552822404)) (node (lf 90673421238059478307651620) (lf 954868685058244672) (lf 1153035866164822072) (lf 90673421238059478307651620)) (node (lf 98531217821735768159698950) (lf 1135030259721961500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510321745) (lf 127555698122808) (lf 6510321745) (lf 6510321745))) (node (node (lf 3288473609) (lf 3244369) (lf 7305793441184017317910) (lf 3288473609)) (node (lf 11879702673) (lf 819734300642738192) (lf 1153055658985029712) (lf 11879702673)) (node (lf 130305886871749) (lf 7822284277342989189172) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879239) (lf 774708755769425936) (lf 1153029267752779812) (lf 118207768879239)) (node (lf 135802505322663) (lf 9298122862643030704144) (lf 135802505322663) (lf 135802505322663)) (node (lf 51132995510293) (lf 1135024762163740750) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153051262549885104) (lf 1062977064535949320) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 1044925283033186318) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 9002839867066505691184) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 918829986595848220) (lf 1564847) (lf 1564847)) (node (lf 1008925627905638600) (lf 127553751924758) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 42333143965709) (lf 3359031) (lf 9002803822876323872788) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 963880277192015939) (lf 7969930296323065118788) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 7527136367765052981292) (lf 44535120437257) (lf 44535120437257)) (node (lf 843877) (lf 936857582399258694) (lf 843877) (lf 843877))) (node (node (lf 936845489248256140) (lf 3342681) (lf 1062977065475473430) (lf 936845489248256140)) (node (lf 29140480991253) (lf 7822194185559232315408) (lf 1153056760375722092) (lf 29140480991253)) (node (lf 61028331806791) (lf 7379562420672666271798) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726093) (lf 7231871349203642138632) (lf 15906726093) (lf 15906726093))) (node (node (lf 31337759301641) (lf 1008885487811190800) (lf 1044953871812329508) (lf 31337759301641)) (node (lf 4362543157) (lf 7527046284777389129752) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 882790748243132424) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576181) (lf 6051207673089068548108) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 7231952417295469838350) (lf 2617434119)) (node (lf 1035923583015338118) (lf 878307492130979886) (lf 9002947953457562779696) (lf 1035923583015338118)) (node (lf 1597507) (lf 100060793061404) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 1062939682415673380) (lf 1728715) (lf 1728715))) (node (node (lf 918828891648401540) (lf 3473729) (lf 9002947938064399990804) (lf 918828891648401540)) (node (lf 97318524510375) (lf 117653516173347) (lf 1153055658179723332) (lf 97318524510375)) (node (lf 128107668906181) (lf 7896161321232462676012) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925283) (lf 140751984877656) (lf 1925283) (lf 1925283))) (node (node (lf 46731190542357) (lf 3309923) (lf 8707610890496253411364) (lf 46731190542357)) (node (lf 134702591025317) (lf 7896017190651223769104) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 8265042170506912530496) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958123) (lf 7305739390291907379208) (lf 1958123) (lf 1958123))) (node (node (lf 119307280507017) (lf 900827138058944536) (lf 1153056755543883812) (lf 119307280507017)) (node (lf 105565532881048) (lf 7896017195049270280216) (lf 105565532881048) (lf 105565532881048)) (node (lf 103366625961301253300994070) (lf 828747552983023628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 1044926382410612748) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224719069) (lf 7969885229540465754124) (lf 77978150488493595035746308)) (node (lf 237585) (lf 100060054863900) (lf 9076680881059448520742) (lf 237585)) (node (lf 4362575917) (lf 7822338305145354944536) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 972862741193359374) (lf 1777753) (lf 1777753))) (node (node (lf 4899151881) (lf 3211559) (lf 1153035863346249742) (lf 4899151881)) (node (lf 11745452171) (lf 864791194952532022) (lf 9002893914660080746552) (lf 11745452171)) (node (lf 117111747289221) (lf 963882476215304220) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 891809493645049904) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140973577) (lf 3391821) (lf 1153011674626949142) (lf 1140973577)) (node (lf 26941189365777) (lf 6641512492847125954576) (lf 1044953874765119568) (lf 26941189365777)) (node (lf 44535388921925) (lf 963865983540903982) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 6124958618387998687240) (lf 1892455) (lf 1892455))) (node (node (lf 1677910035) (lf 3416479) (lf 1044936279626022948) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 9298059812248247402512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 1008916274136858696) (lf 7718215763) (lf 7718215763)) (node (lf 17248919761) (lf 8781541966586139164680) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 1089541) (lf 2105597) (lf 1153051256375050252) (lf 1089541)) (node (lf 6509764625) (lf 116561319460892) (lf 140753058971686) (lf 6509764625)) (node (lf 1564735) (lf 864785690750451740) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 127553751908372) (lf 5973286937) (lf 5973286937))) (node (node (lf 2885787659) (lf 3506479) (lf 6493992585651732906004) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 963877535526600768) (lf 140753059119160) (lf 90673421238059478307602444)) (node (lf 963880284776317062) (lf 783720898397323308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345490649) (lf 140749837656120) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79724190736521) (lf 3424597) (lf 8707745990788493377558) (lf 79724190736521)) (node (lf 12953460881) (lf 79170071920656) (lf 140753059381336) (lf 12953460881)) (node (lf 130306155323533) (lf 7527172400960118521908) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 6125057697579801018376) (lf 15638241481) (lf 15638241481))) (node (node (lf 963870386017198226) (lf 810737552788455440) (lf 8707755005684329529380) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 810731499300290584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 9298167936022699835476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 9076861008551869251592) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 9076536752677232869390) (lf 11074183301)) (node (lf 810742502000967812) (lf 918828887084392492) (lf 1044942877501194288) (lf 810742502000967812)) (node (lf 11806208975238779568176) (lf 1135002771930857500) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1008925627771322520) (lf 140747891458070) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 81000833945388945089052676) (lf 3506487) (lf 7969822183543728963604) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 112155421147171) (lf 1153035866970128452) (lf 8707709976289488437388)) (node (lf 99135164195684672269221896) (lf 7527172396562072010796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106994141370981130044981282) (lf 1098987171132375110) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1543675923) (lf 3473755) (lf 1153051257046138902) (lf 1543675923)) (node (lf 64324987297813) (lf 7084333429808762830864) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465414) (lf 8265006136212335362102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 8707610875103090622472) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410069) (lf 89620398440472) (lf 9076770951952484466724) (lf 3825410069)) (node (lf 3825639449) (lf 8264916047727113371672) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 127553751810056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 6789140486433576091660) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 8781478919489890746382) (lf 10134560903)) (node (lf 3825524773) (lf 95668451000366) (lf 9002983982254581809200) (lf 3825524773)) (node (lf 680003) (lf 1135007169977434140) (lf 680003) (lf 680003)) (node (lf 1810525) (lf 140748495478820) (lf 1810525) (lf 1810525))) (node (node (lf 43433863553039) (lf 3178821) (lf 1062977065341255700) (lf 43433863553039)) (node (lf 131403519221927) (lf 138546787237955) (lf 8707800060372300988486) (lf 131403519221927)) (node (lf 119311039013001) (lf 7084360467899201519662) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 135255500742774) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840614172431630340) (lf 3342701) (lf 1153012775078117412) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7379517363785671557136) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632502292496) (lf 8265060184905422045248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1958063) (lf 8707691939896383438856) (lf 1958063) (lf 1958063))) (node (node (lf 119309428007061) (lf 954846689523949592) (lf 7674638259462424887334) (lf 119309428007061)) (node (lf 417835) (lf 7379517368183718068248) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 972862741059141644) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913369) (lf 7305703363693911605260) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335429) (lf 1153060608667254972) (lf 8707800028486463782924) (lf 1335429)) (node (lf 532505) (lf 107215269134364) (lf 1044943976341749798) (lf 532505)) (node (lf 4094074909) (lf 954846689524039704) (lf 4094074909) (lf 4094074909)) (node (lf 48934106603545) (lf 1098963530759962638) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110511187370119) (lf 3326247) (lf 1062977064938602510) (lf 110511187370119)) (node (lf 26941055131685) (lf 900825489529700416) (lf 1044943977549709368) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 117653516173340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054863) (lf 1062946279485440048) (lf 6376054863) (lf 6376054863))) (node (node (lf 5435957263) (lf 3359055) (lf 9002803823975835500566) (lf 5435957263)) (node (lf 3288702993) (lf 684626313432203280) (lf 1062977069367787600) (lf 3288702993)) (node (lf 44535388872717) (lf 8265105211006091182126) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 9002650693891923230728) (lf 6912794663) (lf 6912794663))) (node (node (lf 3691175955) (lf 3539325) (lf 9076626836764408348708) (lf 3691175955)) (node (lf 135802102669491) (lf 8265060158517142978576) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 17248886961) (lf 7969930263337716285448) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 4630585349) (lf 2105537) (lf 9002686725987477143566) (lf 4630585349)) (node (lf 303139) (lf 123156241842204) (lf 9076897053841562697766) (lf 303139)) (node (lf 4228309039) (lf 954857684640038940) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764505) (lf 738675561106538518) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476787339) (lf 3326257) (lf 1044925283435839508) (lf 11476787339)) (node (lf 130303739125925) (lf 1135012670153392192) (lf 1153055657374416952) (lf 130303739125925)) (node (lf 1646665) (lf 7822230229749414133804) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 127556503429188) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 114908697059465) (lf 3359063) (lf 8707754997987748134934) (lf 114908697059465)) (node (lf 3691405331) (lf 1134986279256293392) (lf 1108015266275442796) (lf 3691405331)) (node (lf 8707854109071898132676) (lf 8265042163909842763828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 7305649318299359805448) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 878307490117713936) (lf 1153030367264423972) (lf 1253401)) (node (lf 1515577) (lf 918817891967795224) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 698134917183275016) (lf 134704470319301) (lf 134704470319301)) (node (lf 1108019665060905138) (lf 6051171644292049518604) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1044926382544830478) (lf 1105927)) (node (lf 8412526040113556504708) (lf 107213927071788) (lf 7674737344151785357360) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 918833285130780700) (lf 141300197728441) (lf 141300197728441)) (node (lf 12765696389844770111562) (lf 792723704772952100) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 112709673787531) (lf 3440955) (lf 7969876226739257507860) (lf 112709673787531)) (node (lf 61026184060967) (lf 954875276826345507) (lf 1153040265016705092) (lf 61026184060967)) (node (lf 119311039013063) (lf 918828887218683948) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876163) (lf 1062963871671484496) (lf 1876163) (lf 1876163))) (node (node (lf 14161191059) (lf 3375457) (lf 1153056754604359702) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 7822203192758487072784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 1008906378532208694) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 7231916385199915925512) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410057) (lf 810737553325326360) (lf 1099005863434027044) (lf 3825410057)) (node (lf 106115288719541) (lf 7822203197156533583896) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 140747891343368) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 1044925282898968588) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11208351879) (lf 3277079) (lf 7674728318260832927758) (lf 11208351879)) (node (lf 3825524745) (lf 1008913530592428078) (lf 1099005864239333424) (lf 3825524745)) (node (lf 1728707) (lf 954868679756480540) (lf 1728707) (lf 1728707)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693))) (node (node (lf 96216999387271) (lf 3293509) (lf 1153055654958497812) (lf 96216999387271)) (node (lf 131403384971407) (lf 1008922877850550356) (lf 8707836089169320017990) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 8264961095818015064110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 1108015261108060268) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283283) (lf 3309935) (lf 7674638258362913259556) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7379562399781945344016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 1008911876090347584) (lf 14027432137) (lf 14027432137)) (node (lf 17248936173) (lf 7674728314962298044424) (lf 17248936173) (lf 17248936173))) (node (node (lf 972878684850667668) (lf 1008889885857701912) (lf 1153018272770555942) (lf 972878684850667668)) (node (lf 1548467) (lf 864774696573861912) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 1098963530625744908) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716105818168) (lf 8707655913298387664908) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1335431) (lf 17249001663) (lf 1044953870201716748) (lf 1335431)) (node (lf 794689) (lf 112161125400604) (lf 8707800042780114944038) (lf 794689)) (node (lf 8389107741) (lf 8265096191712208519192) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 738675560972320788) (lf 5973401625) (lf 5973401625))) (node (node (lf 110511187435657) (lf 3391789) (lf 1153051256509267982) (lf 110511187435657)) (node (lf 59926672416805) (lf 918841539252813888) (lf 1044949475107930168) (lf 59926672416805)) (node (lf 98531217821735768226848834) (lf 1008922871206674460) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843423) (lf 140749300785200) (lf 1843423) (lf 1843423))) (node (node (lf 44531361882121) (lf 3490127) (lf 7969822184643240591382) (lf 44531361882121)) (node (lf 97318524526737) (lf 9297843639466133225488) (lf 9003074071839315427408) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 819754093462863924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 7969660047360073564168) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546404981246148614) (lf 79167186239504) (lf 7969876235535350530084) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 1134986279256702992) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 9298122895628379537484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153052362330144944) (lf 1153035862943596552) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 4630814725) (lf 141304224555201) (lf 7231862345302922264590) (lf 4630814725)) (node (lf 1400995) (lf 138546787147804) (lf 7674674293757002055728) (lf 1400995)) (node (lf 12953575599) (lf 810743593928343580) (lf 12953575599) (lf 12953575599)) (node (lf 123709622493385) (lf 882790749182656534) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 24740957888523) (lf 3424565) (lf 9002758786880050085908) (lf 24740957888523)) (node (lf 103915460010125) (lf 918844280247222339) (lf 8707755023276515573828) (lf 103915460010125)) (node (lf 48933703852103) (lf 7084369473998944649260) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942040) (lf 1107993270875504708) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 114910844559497) (lf 3490135) (lf 1153035863883120662) (lf 114910844559497)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 9076870070726705397868) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 1008905279020580916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 9002749773083725561864) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346069) (lf 79170072240144) (lf 8781587017975575740452) (lf 48929945346069)) (node (lf 4362543159) (lf 1008889885857382424) (lf 4362543159) (lf 4362543159)) (node (lf 119311307415701) (lf 738675560167014408) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 8707502790911056789516) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 1044931880103051278) (lf 4764803079)) (node (lf 100617059360903) (lf 1135001675037114412) (lf 9002902917461288992816) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1008905279020367900) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587))) (node (node (lf 774698310208405636) (lf 3350935) (lf 8707754996888236507156) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 1008918477656555596) (lf 140753059217476) (lf 91277957943850287122169894)) (node (lf 119310502125705) (lf 9298077842039919706156) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892547) (lf 140751448268880) (lf 1892547) (lf 1892547))) (node (node (lf 15944596496403) (lf 3514795) (lf 7305658340891777351716) (lf 15944596496403)) (node (lf 103916265447589) (lf 7379508356586416799760) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 7527172407557188288576) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 8707655911099364409352) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84122774184073) (lf 864774695835664408) (lf 9076861023945032040484) (lf 84122774184073)) (node (lf 105565532897460) (lf 7379508360984463310872) (lf 105565532897460) (lf 105565532897460)) (node (lf 47834326425623) (lf 738675560435449868) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 1153011673955860492) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 1153029266276384782) (lf 13356032135)) (node (lf 3825606665) (lf 98966985883700) (lf 1153052358302613552) (lf 3825606665)) (node (lf 97926681115943860034904130) (lf 918844280247222300) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369933) (lf 127554490163238) (lf 8389369933) (lf 8389369933))) (node (node (lf 95667176464522) (lf 3227975) (lf 7231862349700968775702) (lf 95667176464522)) (node (lf 8781505959783715651750) (lf 1008923977362178134) (lf 1099005865715728454) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 8265006131814288850990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 6493884492663606050824) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283269) (lf 3375481) (lf 8781442902787499622436) (lf 117110136283269)) (node (lf 31339772796951) (lf 7896071233846752313360) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 9298113881832055013440) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 8781532959386884407304) (lf 16040927441) (lf 16040927441))) (node (node (lf 1269907) (lf 94568939094044) (lf 1044936279760240678) (lf 1269907)) (node (lf 1564843) (lf 9298023787849274884120) (lf 1564843) (lf 1564843)) (node (lf 135804250415255) (lf 738675560569667598) (lf 135804250415255) (lf 135804250415255)) (node (lf 206715971371064) (lf 7674674273965792755724) (lf 206715971371064) (lf 206715971371064)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675216444) (lf 1044942875085275148) (lf 155653)) (node (lf 188431) (lf 98966985670684) (lf 1044942876830105638) (lf 188431)) (node (lf 855787295240175770) (lf 8265042148516679974936) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9076770979996205891734) (lf 882790748645785614) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1677860873) (lf 3522847) (lf 1044949472289357838) (lf 1677860873)) (node (lf 11745468587) (lf 1008913530995081268) (lf 7674728341350577111096) (lf 11745468587)) (node (lf 117111747322053) (lf 1135017065582231580) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 140748629434406) (lf 16980386013) (lf 16980386013))) (node (node (lf 1140973581) (lf 3424585) (lf 8781388851895389683734) (lf 1140973581)) (node (lf 1450033) (lf 684626310076760080) (lf 1153052359779008582) (lf 1450033)) (node (lf 15772246155) (lf 8265060175009817395246) (lf 15772246155) (lf 15772246155)) (node (lf 16443547845) (lf 8707493781512778776584) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087049461892) (lf 3219847) (lf 7305739405685070168100) (lf 954862087049461892)) (node (lf 65424633159703) (lf 7822320286348798918672) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 7822338331533634011208) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248919785) (lf 7969885227341442498568) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 1335443) (lf 140753998954686) (lf 8781713105571002810380) (lf 1335443)) (node (lf 6509797393) (lf 13086867484) (lf 1153040263003439142) (lf 6509797393)) (node (lf 16980091061) (lf 783720896249823260) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 891797948303196180) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803498022609030) (lf 3359023) (lf 8707538824106122330132) (lf 900803498022609030)) (node (lf 90673421184014633310388236) (lf 954868679756505152) (lf 1044953873154506808) (lf 90673421184014633310388236)) (node (lf 127008023060679) (lf 6641611587432091074604) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510288977) (lf 1062950677531951160) (lf 6510288977) (lf 6510288977))) (node (node (lf 5435957257) (lf 3293521) (lf 7674728322658879438870) (lf 5435957257)) (node (lf 106114751766673) (lf 864770297587531792) (lf 1062977069904658520) (lf 106114751766673)) (node (lf 112713566560397) (lf 7896071253637961613364) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781927) (lf 8707538817509052563464) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 774698305241579536) (lf 7674737337554715590692) (lf 118209782161559)) (node (lf 135801968320663) (lf 9298167898639304491024) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 1135030259721961550) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 1099005861554978824) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 8707601871202370748430) (lf 10000375941)) (node (lf 99517413499013) (lf 864785697394393132) (lf 1153022671488221232) (lf 99517413499013)) (node (lf 1581121) (lf 95662746484764) (lf 1581121) (lf 1581121)) (node (lf 1008925627905638552) (lf 1062934734277804054) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 42334217707533) (lf 3408183) (lf 1153018271562596372) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 1008916274136809539) (lf 1044949475913236548) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 7822284272944942678060) (lf 48933166948361) (lf 48933166948361)) (node (lf 942181) (lf 127556637646918) (lf 942181) (lf 942181))) (node (node (lf 936845489248256136) (lf 3359067) (lf 1108013061749260310) (lf 936845489248256136)) (node (lf 31339638464533) (lf 7895981161854204739600) (lf 9076897093423981297774) (lf 31339638464533)) (node (lf 44535523106831) (lf 7527136373262611120182) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726061) (lf 7305658325498614562824) (lf 15906726061) (lf 15906726061))) (node (node (lf 48929945346057) (lf 1008913528579162128) (lf 8707836070477622345764) (lf 48929945346057)) (node (lf 4362543157) (lf 774702704026288152) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 891797947497889800) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 1153003977374351372) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 7305739393590442262542) (lf 4764917767)) (node (lf 1035927981061849222) (lf 900815593925050414) (lf 1153035865627951152) (lf 1035927981061849222)) (node (lf 565315) (lf 954863182198259740) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 1071946881670430756) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3506497) (lf 1153035863748902932) (lf 1171471)) (node (lf 97318524510351) (lf 117653516173379) (lf 1153056757691367492) (lf 97318524510351)) (node (lf 119310502109321) (lf 8265105209906579554348) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 129757942603884) (lf 1990851) (lf 1990851))) (node (node (lf 46732801155093) (lf 3178861) (lf 8781397866791225835556) (lf 46732801155093)) (node (lf 134702591025301) (lf 8264952072126085890064) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292552) (lf 9298059838636526469184) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040943791) (lf 7674674271766769500168) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007063) (lf 918817891968114712) (lf 6789194543922755797030) (lf 119309428007063)) (node (lf 499763) (lf 8264952076524132401176) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151126) (lf 882790748511567884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 8707610877302113878028) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1106053) (lf 1153060609204256988) (lf 8707754992490189996044) (lf 1106053)) (node (lf 532509) (lf 105557411520540) (lf 1153029267886997542) (lf 532509)) (node (lf 4362575901) (lf 7896125281440327368728) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 127553751859214) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 1044953870335934478) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 864791188510081078) (lf 9076680890955053170744) (lf 15772016811)) (node (lf 8412670172896167502018) (lf 1008918473160097820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338135) (lf 936845489918836784) (lf 6510338135) (lf 6510338135))) (node (node (lf 26939175854089) (lf 3440973) (lf 7969741119849947774998) (lf 26939175854089)) (node (lf 4362477615) (lf 7084234350616960499728) (lf 8707836094666878156880) (lf 4362477615)) (node (lf 44535388921869) (lf 1008901980485697582) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927751) (lf 6493893499862860808200) (lf 7449927751) (lf 7449927751))) (node (node (lf 3691192343) (lf 3441021) (lf 8707691955289546227748) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 918813494055895056) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 7896161336625625464904) (lf 14430150867) (lf 14430150867)) (node (lf 17248919729) (lf 9002902895471056437256) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 872488965) (lf 17249050849) (lf 1153052355886694412) (lf 872488965)) (node (lf 6510092313) (lf 117658683621404) (lf 9076861025044543668262) (lf 6510092313)) (node (lf 4362592311) (lf 900814488306286620) (lf 4362592311) (lf 4362592311)) (node (lf 103971162662587912732344344) (lf 1062934734143586324) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 5033271307) (lf 3522863) (lf 7305649324896429572116) (lf 5033271307)) (node (lf 97318390292645) (lf 1008911880586788928) (lf 9076861034940148318264) (lf 97318390292645)) (node (lf 1035937878814244998) (lf 8264925065921484406828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490641) (lf 891820488761327684) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 97316511015053) (lf 3473749) (lf 1153029266813255702) (lf 97316511015053)) (node (lf 864788446912544912) (lf 954842291477118992) (lf 9076861052532334362712) (lf 864788446912544912)) (node (lf 130306960629957) (lf 900818886755680308) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 6493992579054663139336) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026202252887867526) (lf 819744752043212816) (lf 8781541981979301953572) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 819738698689249304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726246480931749908) (lf 9298167937122211463254) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 1153051256106614792) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 1153011674090078222) (lf 13221666949)) (node (lf 1026919682631049378) (lf 918841537910636588) (lf 9002893910262034235440) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 819754091852234780) (lf 106115691389105) (lf 106115691389105)) (node (lf 778333) (lf 140747555692566) (lf 778333) (lf 778333))) (node (node (lf 81000834017446539126980612) (lf 3522871) (lf 1044936278552281108) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 112161125417036) (lf 1044953873959813188) (lf 1433647)) (node (lf 114912455614661) (lf 900814488709169196) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892581) (lf 140750777180230) (lf 1892581) (lf 1892581))) (node (node (lf 3422740499) (lf 3490139) (lf 9003083047152732979222) (lf 3422740499)) (node (lf 93089501971846011145191444) (lf 7379481334988652527632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100948774286038799349235726) (lf 9298023804341949300790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 9002758780282980319240) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 83567380234264) (lf 1153040262869221412) (lf 5972893717)) (node (lf 532537) (lf 9297933715856727310360) (lf 532537) (lf 532537)) (node (lf 9002984002601856041108) (lf 1062934733338279944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 7305649320498383061004) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 9002839848374808018958) (lf 11208302727)) (node (lf 2617548809) (lf 107214061289518) (lf 9076770958549554233392) (lf 2617548809)) (node (lf 1614019) (lf 900825483422728220) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 140748495216676) (lf 6510321749) (lf 6510321749))) (node (node (lf 5301985295) (lf 3195205) (lf 1099005862360285204) (lf 5301985295)) (node (lf 131403519221903) (lf 963886874261880899) (lf 9002947965552190685254) (lf 131403519221903)) (node (lf 128107132035209) (lf 8264952088618760306734) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852630117) (lf 17181769883) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840616371656237060) (lf 3162479) (lf 6789194542823244169252) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 7527091316375616405520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632502259728) (lf 9298077853035035983936) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040943791) (lf 9002839845076273135624) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007049) (lf 954870333587488792) (lf 7969786164642314584102) (lf 119309428007049)) (node (lf 1007659) (lf 8264961083723387158552) (lf 1007659) (lf 1007659)) (node (lf 119311441748167) (lf 127553751842828) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913337) (lf 7674638245168773726220) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1597573) (lf 1139544861982818492) (lf 8781587004781436207116) (lf 1597573)) (node (lf 794649) (lf 109962102112284) (lf 1153030367398641702) (lf 794649)) (node (lf 8389107765) (lf 963853888912998424) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348809) (lf 140747891392526) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432581) (lf 3375401) (lf 1099005861957632014) (lf 84122371432581)) (node (lf 59926672416811) (lf 900825483422752832) (lf 8781541992974418231352) (lf 59926672416811)) (node (lf 8412670172895966150788) (lf 123151745400860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778327) (lf 1071953478740197424) (lf 778327) (lf 778327))) (node (node (lf 44533509398543) (lf 3408207) (lf 1153018271696814102) (lf 44533509398543)) (node (lf 4362477585) (lf 7822104113566684741648) (lf 1099005866386817104) (lf 4362477585)) (node (lf 59928820162573) (lf 9298167915131978907694) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1152999579059339272) (lf 16040927463) (lf 16040927463))) (node (node (lf 5838659603) (lf 3383707) (lf 1153022670682914852) (lf 5838659603)) (node (lf 105015777091751) (lf 9298077826646756917264) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134419) (lf 9298122893429356281928) (lf 14430134419) (lf 14430134419)) (node (lf 15638077617) (lf 1044949471886704648) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1409392645) (lf 17248821441) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 319523) (lf 123151745310748) (lf 1153055656166457382) (lf 319523)) (node (lf 516151) (lf 963864884028997660) (lf 516151) (lf 516151)) (node (lf 123709622509769) (lf 747682760361295894) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13624270987) (lf 3162419) (lf 9002749779680795328532) (lf 13624270987)) (node (lf 97318390243469) (lf 1135012667535679552) (lf 7674737355146901635140) (lf 97318390243469)) (node (lf 44535120453701) (lf 7896017206044386557996) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441489) (lf 1062957274601717828) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 114910844559503) (lf 3408215) (lf 1153030366324899862) (lf 114910844559503)) (node (lf 92487031301390908245950482) (lf 6420241635954756255760) (lf 140753327947884) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 9298059832039456702516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 7674584199774221926408) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910037) (lf 918823943845543952) (lf 7969930278730879074340) (lf 1677910037)) (node (lf 35737953558581) (lf 83568118431768) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 698136016694919176) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 6493893502061884063756) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1153012773601722382) (lf 1006706695)) (node (lf 1368103) (lf 963877534184423468) (lf 7969885249331675054128) (lf 1368103)) (node (lf 141300197695665) (lf 98961281417244) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 3473723) (lf 1044942875622146068) (lf 95117487743109)) (node (lf 61026184060943) (lf 954875276826345539) (lf 1062977068562481220) (lf 61026184060943)) (node (lf 128107132035271) (lf 7822338316140471222316) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 1071971070926241872) (lf 1876131) (lf 1876131))) (node (node (lf 14161207443) (lf 3408225) (lf 6494001601647080685604) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 7895990169053459496976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 8265096208204882935862) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 7305703361494888349704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972893705) (lf 810731500307120152) (lf 1108013062688784420) (lf 5972893705)) (node (lf 101717107974297) (lf 8264925054926368129048) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426915254343) (lf 698136016963354636) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 8707601870102859120652) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 7969876223440722624526) (lf 13355835527)) (node (lf 3825606693) (lf 1135002774548742190) (lf 140753059053616) (lf 3825606693)) (node (lf 1613893) (lf 963875879145439260) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 891803996086911014) (lf 6241820749) (lf 6241820749))) (node (node (lf 783705509597364358) (lf 3342661) (lf 6125057705276382412822) (lf 783705509597364358)) (node (lf 131404458746023) (lf 1135023665269669972) (lf 9002983994349209714758) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 7527136368864564609070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 140753327317100) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190661) (lf 3342703) (lf 7969786163542802956324) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 7527136352371890192400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912724066449) (lf 1135012667535769664) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040960209) (lf 7969876220142187741192) (lf 16040960209) (lf 16040960209))) (node (node (lf 7969822186296669536392) (lf 1008913529116033048) (lf 7231952430489609371686) (lf 7969822186296669536392)) (node (lf 1548459) (lf 7822284261949826400280) (lf 1548459) (lf 1548459)) (node (lf 122610110881943) (lf 140747891376140) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 9002803818478277361676) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1597575) (lf 16577847519) (lf 8707836057283482812428) (lf 1597575)) (node (lf 1946361873) (lf 112155286855708) (lf 1153035864956862502) (lf 1946361873)) (node (lf 12953559221) (lf 9298113859841822457880) (lf 12953559221) (lf 12953559221)) (node (lf 53332287332425) (lf 747682760227078164) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 684626317392527492) (lf 3440941) (lf 1153052356020912142) (lf 684626317392527492)) (node (lf 59926672416781) (lf 105564055650368) (lf 8707800052675719594040) (lf 59926672416781)) (node (lf 98530627489893313900199942) (lf 1135023662652096540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1827031) (lf 882806692436803640) (lf 1827031) (lf 1827031))) (node (node (lf 3288473613) (lf 3539279) (lf 1044936278686498838) (lf 3288473613)) (node (lf 11879702701) (lf 774698303697944592) (lf 9076861048134287851600) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 8264961099116549947444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 8707529810309797806088) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615582834835) (lf 89619861569552) (lf 1044942876695887908) (lf 100615582834835)) (node (lf 135802102669479) (lf 8265096187314162008080) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 9298167931624653324364) (lf 64327403610181) (lf 64327403610181)) (node (lf 1071986469257216176) (lf 1044953869933281288) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 9463472261) (lf 17248821441) (lf 7305649321597894688782) (lf 9463472261)) (node (lf 1466531) (lf 138551552344092) (lf 1044936280431329328) (lf 1466531)) (node (lf 1581247) (lf 819750793317302300) (lf 1581247) (lf 1581247)) (node (lf 123709622493337) (lf 891797948437413910) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 42333143932939) (lf 3473717) (lf 7231916391796985692180) (lf 42333143932939)) (node (lf 130304812884133) (lf 918844288233209928) (lf 9002902928456405270596) (lf 130304812884133)) (node (lf 44535120453641) (lf 7379517379178834346028) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564942032) (lf 140750642962500) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 792713258540826760) (lf 3539287) (lf 1044953870872805398) (lf 792713258540826760)) (node (lf 12282388627) (lf 7379472327789397770256) (lf 1153052362329145452) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 8265096207105371308084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 1153011673687425032) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1677910025) (lf 107212048023568) (lf 9002947946860493013028) (lf 1677910025)) (node (lf 4362543159) (lf 1134990677302804504) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771093) (lf 747682759421771784) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 9002650696090946486284) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 8707655914397899292686) (lf 1543626759)) (node (lf 127005875364007) (lf 810743601377476654) (lf 1153030368069730352) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 1135006070465789980) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827027) (lf 936838892849070116) (lf 1827027) (lf 1827027))) (node (node (lf 918813498284261508) (lf 3375425) (lf 1153030366190682132) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 1008918479804039244) (lf 9003074065242245660740) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 954857684640317484) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892515) (lf 140751448006736) (lf 1892515) (lf 1892515))) (node (node (lf 29138736029715) (lf 3162467) (lf 7674593222366639472676) (lf 29138736029715)) (node (lf 103916265447573) (lf 7527082309176361648144) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523123217) (lf 900825483825446976) (lf 44535523123217) (lf 44535523123217)) (node (lf 61029808201775) (lf 9002803816279254106120) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 101715094462613) (lf 878307490654584856) (lf 1153051257985663012) (lf 101715094462613)) (node (lf 864792845495992472) (lf 7527082313574408159256) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426781003799) (lf 738667312957390860) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 6494001588452941152268) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 7674737325460087685134) (lf 7305658333200028598407)) (node (lf 1333096278577676296) (lf 98961281540148) (lf 9076897059339120836656) (lf 1333096278577676296)) (node (lf 97926090784102505085681668) (lf 109956397858844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165))) (node (node (lf 95667176464518) (lf 3260743) (lf 7305649325995941199894) (lf 95667176464518)) (node (lf 8781442908838841073806) (lf 1135024762163740739) (lf 1108013064970485830) (lf 8781442908838841073806)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 7305541231908302716936) (lf 15638241445) (lf 15638241445))) (node (node (lf 810731505810817156) (lf 3424633) (lf 9002803831672416895012) (lf 810731505810817156)) (node (lf 31339772698647) (lf 8265006115321614434320) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 8265105220901695832128) (lf 15101206729) (lf 15101206729)) (node (lf 16040927409) (lf 9002893888271801679880) (lf 16040927409) (lf 16040927409))) (node (node (lf 1269899) (lf 94562496643100) (lf 8707691956389057855526) (lf 1269899)) (node (lf 1564827) (lf 7527172385566955733016) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 747682759824424974) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 1044936278015410188) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050138345532) (lf 9002893890470824935436) (lf 90119)) (node (lf 1288081174635397134) (lf 98960543219740) (lf 8707745999584586399782) (lf 1288081174635397134)) (node (lf 1548349) (lf 9298059816646293913624) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 891797947900542990) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 40133852274697) (lf 3309861) (lf 8707800029585975410702) (lf 40133852274697)) (node (lf 11611234443) (lf 1135006073083625524) (lf 1044942878038065208) (lf 11611234443)) (node (lf 117111478853765) (lf 112155421147164) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 828759098861748272) (lf 14832804045) (lf 14832804045))) (node (node (lf 26939175854093) (lf 3457353) (lf 9002749780780306956310) (lf 26939175854093)) (node (lf 3288719405) (lf 6346364587667236257808) (lf 9076897071433748742214) (lf 3288719405)) (node (lf 1053954476615417994) (lf 9298077843139431333934) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443547813) (lf 1152998479547695112) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087250813060) (lf 3375485) (lf 7674674287159932289060) (lf 954862087250813060)) (node (lf 93694038668630720082395158) (lf 7896107262643771342864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 15906709713) (lf 1044943974328483848) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1597587) (lf 140753462083774) (lf 9003074034455920082956) (lf 1597587)) (node (lf 6510092317) (lf 116559171977244) (lf 1062977066549215270) (lf 6510092317)) (node (lf 16980091053) (lf 810742494416699420) (lf 16980091053) (lf 16980091053)) (node (lf 6510288969) (lf 936833944576983060) (lf 6510288969) (lf 6510288969))) (node (node (lf 900803498022609028) (lf 3408175) (lf 9002686729286012026900) (lf 900803498022609028)) (node (lf 90673421238059478307651596) (lf 954870336271843392) (lf 9002983986652628320312) (lf 90673421238059478307651596)) (node (lf 118210990497927) (lf 7084333445201925619756) (lf 118210990497927) (lf 118210990497927)) (node (lf 12986944728738600517712) (lf 1071957876786708536) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398537) (lf 3375445) (lf 7969876227838769135638) (lf 44533509398537)) (node (lf 12953460909) (lf 900799095143366672) (lf 1099005866923688024) (lf 12953460909)) (node (lf 130306155323589) (lf 8265006135112823734324) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 9002686722688942260232) (lf 15503777959) (lf 15503777959))) (node (node (lf 819738705199775878) (lf 878296495001272336) (lf 7969885242734605287460) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 774702701744455704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913395) (lf 140753058725896) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 8781388847497343172622) (lf 11074117765)) (node (lf 125906229502117) (lf 918828887084204067) (lf 7305793455477668479024) (lf 125906229502117)) (node (lf 4362575921) (lf 963865983540641820) (lf 4362575921) (lf 4362575921)) (node (lf 977398781112287384) (lf 1071941933532561430) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 42334217805837) (lf 3424567) (lf 7231952420594004721684) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1008916280780783688) (lf 8707800059272789360708) (lf 8707709976289488486540)) (node (lf 48933703852041) (lf 7896071249239915102252) (lf 48933703852041) (lf 48933703852041)) (node (lf 827427) (lf 1062958374113345606) (lf 827427) (lf 827427))) (node (node (lf 936845489248239752) (lf 3391835) (lf 140753058840598) (lf 936845489248239752)) (node (lf 64325255864357) (lf 8264916043329066860560) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028331806735) (lf 864791189248278582) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 7674593206973476683784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 48932092846103) (lf 1134996725959720976) (lf 8781623046772594769956) (lf 48932092846103)) (node (lf 3825639449) (lf 7822194189957278826520) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 936833943771676680) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 6125057699778824273932) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 7674674275065304383502) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 1044953872617635888) (lf 8486322024707295297670)) (node (lf 581699) (lf 963870381587218460) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 1098968479434702884) (lf 1663131) (lf 1663131))) (node (node (lf 3154255887) (lf 3522881) (lf 1044953870738587668) (lf 3154255887)) (node (lf 105015240155303) (lf 123156241842254) (lf 7969930297422576746566) (lf 105015240155303)) (node (lf 128106595131529) (lf 9298122878036193493036) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 130857454231662) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 3195245) (lf 9002758795676143108132) (lf 46732801187861)) (node (lf 134702859460773) (lf 9297969740255699828752) (lf 134702859460773) (lf 134702859460773)) (node (lf 101553310987325458780586000) (lf 7822338327135587500096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958119) (lf 7969822176946659196936) (lf 1958119) (lf 1958119))) (node (node (lf 101715094446217) (lf 918841536568459288) (lf 7231916401692590342182) (lf 101715094446217)) (node (lf 499755) (lf 9297969744653746339864) (lf 499755) (lf 499755)) (node (lf 103367511405016791359471638) (lf 891797947766325260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 1153012773467504652) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1138821) (lf 1153060609204256956) (lf 7969930265536739541004) (lf 1138821)) (node (lf 794653) (lf 105564055535644) (lf 7674737338654227218470) (lf 794653)) (node (lf 8389140541) (lf 8265060162915189489688) (lf 8389140541) (lf 8389140541)) (node (lf 48934106603593) (lf 1062934733740933134) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 84122371432583) (lf 3260711) (lf 9002983963562884136974) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 1008906378532118582) (lf 1153029269094957112) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 1135019264605519900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338127) (lf 972874286937866288) (lf 6510338127) (lf 6510338127))) (node (node (lf 44531361898505) (lf 3457357) (lf 1153012774138593302) (lf 44531361898505)) (node (lf 3288719377) (lf 7379382255796850196496) (lf 9002983999846767853648) (lf 3288719377)) (node (lf 59928551710789) (lf 1135002771931119662) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 1044913188002447368) (lf 7986798663) (lf 7986798663))) (node (node (lf 5838675991) (lf 3473789) (lf 8781478931584518651940) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 7822338300747308433424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309199059) (lf 8265096218100487585864) (lf 16309199059) (lf 16309199059)) (node (lf 15906513073) (lf 9076689871766028861448) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 1409359877) (lf 17249050817) (lf 6051198666989325418510) (lf 1409359877)) (node (lf 6510092305) (lf 117653516083228) (lf 1153051258119880742) (lf 6510092305)) (node (lf 4362592303) (lf 918828887084204060) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509781) (lf 1071941933398343700) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 9597722763) (lf 3244337) (lf 7674584206371291693076) (lf 9597722763)) (node (lf 130304007577771) (lf 1008911876090257472) (lf 1153051259327840312) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 7379508371979579588652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 936856485035114564) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 114908697059469) (lf 3490133) (lf 7674737329858134196246) (lf 114908697059469)) (node (lf 1466419) (lf 963849490866077712) (lf 1153055659521900632) (lf 1466419)) (node (lf 121509793800333) (lf 7822320306140008218676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 6789140484234552836104) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386017198214) (lf 864780748316999696) (lf 9002902910864219226148) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 864774695634042904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 108862054031430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 1153052355618258952) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 6494001589552452780046) (lf 13221798021)) (node (lf 1026915284114751620) (lf 94568939372588) (lf 9076680886557006659632) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 864790088797028380) (lf 141300197744825) (lf 141300197744825)) (node (lf 778323) (lf 747687708499165220) (lf 778323) (lf 778323))) (node (node (lf 81000834017453136398098436) (lf 3359035) (lf 8707691946493453205524) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 112155421147203) (lf 8707836088069808390212) (lf 26941189349415)) (node (lf 128106595147973) (lf 7896107278036934131756) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 140750776918086) (lf 1925349) (lf 1925349))) (node (node (lf 5570453523) (lf 3539291) (lf 1153052356557783062) (lf 5570453523)) (node (lf 93091568025198314593337380) (lf 7527055287578597376016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 7822320307239519846454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1153012773199069192) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759285257) (lf 107212584484888) (lf 1062977066414997540) (lf 31337759285257)) (node (lf 4362543129) (lf 7084333434206809341976) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 1071941932593037320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 7674584201973245181964) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 1153022669206519822) (lf 13355786375)) (node (lf 3825606695) (lf 954870335063883822) (lf 1153040263674527792) (lf 3825606695)) (node (lf 1630403) (lf 918839882200645660) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 792724804284579878) (lf 6510321741) (lf 6510321741))) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 9076861015148939018260) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 963886881576763476) (lf 1153035867104346182) (lf 96218744414351)) (node (lf 128107668906121) (lf 7084369475098456277038) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 1071986464089030764) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190675) (lf 3244399) (lf 7231916400593078714404) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 819734302253563920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632368042000) (lf 954868679756595264) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 1153022668803866632) (lf 16040911023) (lf 16040911023))) (node (node (lf 828746454143238280) (lf 963853888912908312) (lf 1044931881713664038) (lf 828746454143238280)) (node (lf 11585104751533025017898) (lf 7379562404179991855128) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 135804250415315) (lf 1062934733606715404) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986683961) (lf 7969786150348663422988) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1138823) (lf 17249001711) (lf 9002947933666353479692) (lf 1138823)) (node (lf 532497) (lf 109955995164700) (lf 7969930279830390702118) (lf 532497)) (node (lf 4094009373) (lf 1008889885857792024) (lf 4094009373) (lf 4094009373)) (node (lf 6510288983) (lf 140747018821646) (lf 6510288983) (lf 6510288983))) (node (node (lf 110510650499205) (lf 3457321) (lf 140753058775054) (lf 110510650499205)) (node (lf 59926403964965) (lf 900827140743299136) (lf 9002902921859335503928) (lf 59926403964965)) (node (lf 1630279) (lf 138546787237916) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 1098975076504469552) (lf 778319) (lf 778319))) (node (node (lf 1140957193) (lf 3440975) (lf 7231952421693516349462) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 7895891089861657165840) (lf 1108013065641574480) (lf 11215908654132681342992)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 6493920521460625080328) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691175943) (lf 94568939282476) (lf 7305793448880598712356) (lf 3691175943)) (node (lf 105015777091735) (lf 963849490866487312) (lf 105015777091735) (lf 105015777091735)) (node (lf 8929188018558074372242) (lf 9298167929425630068808) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248690353) (lf 8707800026287440527368) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 4630618117) (lf 17249050849) (lf 6493992582353198022670) (lf 4630618117)) (node (lf 1351843) (lf 123158389325852) (lf 7231952435987167510576) (lf 1351843)) (node (lf 516143) (lf 1008900880973791260) (lf 516143) (lf 516143)) (node (lf 123709622509721) (lf 792718756635082774) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 7231871355800711905300) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 1135014321366990912) (lf 7969885260326791331908) (lf 130304007577765)) (node (lf 48933166964805) (lf 8264952087519248678956) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 1071964473856475204) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 97316510998665) (lf 3424599) (lf 8707800033984021921814) (lf 97316510998665)) (node (lf 12282405043) (lf 6641602564839673528336) (lf 140753864818804) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 7822338320538517733428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 1044925282630533128) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13745439023113) (lf 918813493921603600) (lf 1044949473765752868) (lf 13745439023113)) (node (lf 3825655861) (lf 954846689523630104) (lf 3825655861) (lf 3825655861)) (node (lf 121510599237829) (lf 698139315229851656) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566579) (lf 7674485122781442850828) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 6789194530728616263694) (lf 1543577607)) (node (lf 3691372583) (lf 1008900885470511148) (lf 1044943977012838448) (lf 3691372583)) (node (lf 869299194305118384) (lf 954862082686615580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810643) (lf 828752499644497956) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787525) (lf 3506491) (lf 1153029266679037972) (lf 112709673787525)) (node (lf 61026049777679) (lf 954875284275494988) (lf 1099005865581510724) (lf 61026049777679)) (node (lf 114912455614601) (lf 7896125292435443646508) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 1098992668690514000) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 6789149506826970382372) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 8264925050528321617936) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 8265105215404137693238) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 7674638242969750470664) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155865) (lf 819738699561877528) (lf 140753058955300) (lf 5973155865)) (node (lf 106115288719513) (lf 6715425574329711493144) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106488855) (lf 698139315498287116) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 8781388846397831544844) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 1044942875219492878) (lf 11208417415)) (node (lf 3288637449) (lf 864790095440904244) (lf 9003074054247129382960) (lf 3288637449)) (node (lf 46734412161093) (lf 1008911876090232860) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 936839992360697894) (lf 8389369941) (lf 8389369941))) (node (node (lf 79174434898054) (lf 3162439) (lf 6493992586751244533782) (lf 79174434898054)) (node (lf 131403384938639) (lf 1135023662652096579) (lf 1153040265150922822) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 864786791201767470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 1099009161364930670) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235077) (lf 3482023) (lf 1044931881579446308) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 864770298527350800) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 7896161332227578953792) (lf 15101206733) (lf 15101206733)) (node (lf 16040960177) (lf 1044942874816839688) (lf 16040960177) (lf 16040960177))) (node (node (lf 972878684850667656) (lf 1134996726496591896) (lf 7674674288259443916838) (lf 972878684850667656)) (node (lf 1548443) (lf 7896071238244798824472) (lf 1548443) (lf 1548443)) (node (lf 135804250415303) (lf 698139315632504846) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 1153018271025725452) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1204363) (lf 16577847487) (lf 1062977064804384780) (lf 1204363)) (node (lf 4362313753) (lf 112163272884252) (lf 1044953871946547238) (lf 4362313753)) (node (lf 12953559213) (lf 8265105198911463276568) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 792718756500865044) (lf 6510288981) (lf 6510288981))) (node (node (lf 7379382255801213173892) (lf 3457325) (lf 1153055654555844622) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 105558351306816) (lf 8781587028970692018232) (lf 59926403915789)) (node (lf 98531217785703672605851654) (lf 1008923970718318620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843297) (lf 891813891691561016) (lf 1843297) (lf 1843297))) (node (node (lf 5435957261) (lf 3178833) (lf 9076626829067826954262) (lf 5435957261)) (node (lf 106114751783057) (lf 783705503086903312) (lf 1153051260938453072) (lf 106114751783057)) (node (lf 100344827939107644646129676) (lf 7379562419573154644020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047))) (node (node (lf 118207768879251) (lf 79169333723152) (lf 8707745998485074772004) (lf 118207768879251)) (node (lf 135802102669463) (lf 9298113855443775946768) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 963886874261880910) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153052362329948336) (lf 8707836055084459556872) (lf 1153052362329948336) (lf 1153052362329948336)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 7674584203072756809742) (lf 10000343173)) (node (lf 1351717) (lf 783720904101576748) (lf 8707691961886615994416) (lf 1351717)) (node (lf 12819292335) (lf 864786790262095900) (lf 12819292335) (lf 12819292335)) (node (lf 119311307448473) (lf 936833944711200790) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 42334217674763) (lf 3506485) (lf 7674638249566820237332) (lf 42334217674763)) (node (lf 130303739076749) (lf 109956397858883) (lf 9076689904751377694788) (lf 130303739076749)) (node (lf 48933166964745) (lf 8264961094718503436332) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214564909264) (lf 140750642700356) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 936828446616682632) (lf 3178841) (lf 9076770944255903072278) (lf 936828446616682632)) (node (lf 16308953267) (lf 7527046280379342618640) (lf 9076897092324469669996) (lf 16308953267)) (node (lf 44535523139655) (lf 8265105214304626065460) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429720636300764741676) (lf 6494001586253917896712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825410071) (lf 954870333050617872) (lf 9076734923155465437220) (lf 3825410071)) (node (lf 466999) (lf 7084324427007554584600) (lf 466999) (lf 466999)) (node (lf 134705007206597) (lf 792718755695558664) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 1152999579327774732) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 9002803819577788989454) (lf 2617368583)) (node (lf 819750800901554310) (lf 864786796906020910) (lf 1044949474571059248) (lf 819750800901554310)) (node (lf 1153027620231119024) (lf 864791188308672540) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827019) (lf 972867689868099620) (lf 1827019) (lf 1827019))) (node (node (lf 918828891648401546) (lf 3408193) (lf 1044949472692011028) (lf 918828891648401546)) (node (lf 91277957943850287122137102) (lf 1135019264605519939) (lf 9076861041537218084932) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 963864884029276204) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 127557845606488) (lf 1990891) (lf 1990891))) (node (node (lf 46731190509587) (lf 3195235) (lf 7969741127546529169444) (lf 46731190509587)) (node (lf 134702859493557) (lf 810727102998806544) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 7822320312737077985344) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 1153018270757289992) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119307280507029) (lf 900809545872900120) (lf 1153052357497307172) (lf 119307280507029)) (node (lf 101717040857240) (lf 810731501045317656) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 6789149493632830849036) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1122313) (lf 3440927) (lf 1044943974731137038) (lf 1122313)) (node (lf 1333096279248781320) (lf 954862087988478004) (lf 1153055656837546032) (lf 1333096279248781320)) (node (lf 97926681079912863791333380) (lf 954873077803057180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369885) (lf 1071947981182058534) (lf 8389369885) (lf 8389369885))) (node (node (lf 95667109314694) (lf 3293511) (lf 7674584207470803320854) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 1135030262339436640) (lf 140753059233862) (lf 8781505959783715651726)) (node (lf 5302231115) (lf 900815588220796974) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 7674476113383164837896) (lf 16443613413) (lf 16443613413))) (node (node (lf 954846693886673028) (lf 3449251) (lf 9076590807967389319204) (lf 954846693886673028)) (node (lf 65424767508519) (lf 9298023783451228373008) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 9298122889031309770816) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936145) (lf 9076680864566774104072) (lf 17248936145) (lf 17248936145))) (node (node (lf 1946329101) (lf 107213926793244) (lf 9002839861568947552294) (lf 1946329101)) (node (lf 1466539) (lf 900803493592891416) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571270) (lf 792718756098211854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286739) (lf 114852565098911132447113276) (lf 7674737324360576057356) (lf 286739)) (node (lf 237593) (lf 100066497314844) (lf 9002893904764476096550) (lf 237593)) (node (lf 4362575925) (lf 918817892102406168) (lf 4362575925) (lf 4362575925)) (node (lf 9076798001593970114710) (lf 936833944174329870) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 4899086345) (lf 3326245) (lf 9002947934765865107470) (lf 4899086345)) (node (lf 15772000427) (lf 1135006070465912884) (lf 8707746009480191049784) (lf 15772000427)) (node (lf 125908377247941) (lf 954875276826345500) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 882802294390292528) (lf 16980353237) (lf 16980353237))) (node (node (lf 44531361898509) (lf 3375437) (lf 9076536757075279380502) (lf 44531361898509)) (node (lf 35737416622125) (lf 6420151563962208682000) (lf 1153055658313941062) (lf 35737416622125)) (node (lf 1679437) (lf 954858784151945262) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 6051171642093026263048) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3391869) (lf 7969822192339821985828) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8265042144118633463824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 963880277192065096) (lf 5839167571) (lf 5839167571)) (node (lf 15906709681) (lf 8707754990291166740488) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 7158066364012550996100) (lf 135255903944894) (lf 9076861010750892507148) (lf 7158066364012550996100)) (node (lf 4362280977) (lf 116553870237724) (lf 1099005863568244774) (lf 4362280977)) (node (lf 1135012671898681516) (lf 819749693805658140) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510288921) (lf 972862741596012564) (lf 6510288921) (lf 6510288921))) (node (node (lf 1006739467) (lf 3457327) (lf 6125057704176870785044) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 963875879145463872) (lf 1062977067757174840) (lf 90673421238057828838834188)) (node (lf 1035945575462789314) (lf 7527055302971760164908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 1098979474550980664) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5436219409) (lf 3391829) (lf 1044942875756363798) (lf 5436219409)) (node (lf 11879686289) (lf 918813493921284112) (lf 1108013066178445400) (lf 11879686289)) (node (lf 114912724033677) (lf 9298023803242437673012) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 1153003977105915912) (lf 15638257865) (lf 15638257865))) (node (node (lf 963853893275631750) (lf 783715955024183312) (lf 1044943976207532068) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 783709901133414424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 9298122900026426048596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 8781713103371979554824) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 9002749776382260445198) (lf 13221601413)) (node (lf 125906229436549) (lf 918828892922937388) (lf 7674728336952530599984) (lf 125906229436549)) (node (lf 4362543153) (lf 1008901980485435420) (lf 4362543153) (lf 4362543153)) (node (lf 1008925627905540248) (lf 1098963531296833558) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 80999653353768227677749252) (lf 3473719) (lf 7674674278363839266836) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1135017065582231619) (lf 9002947964452679057476) (lf 8707709974640019669132)) (node (lf 12101460473106039095364) (lf 8265006130714777223212) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 843811) (lf 1071965573368102982) (lf 843811) (lf 843811))) (node (node (lf 1204243) (lf 3440987) (lf 9076861016248450646038) (lf 1204243)) (node (lf 64325255864341) (lf 9297933711458680799248) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028197523471) (lf 7822284278442500816950) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 1044926382142177288) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677893641) (lf 1135014318145765392) (lf 9002983975657512042532) (lf 1677893641)) (node (lf 466997) (lf 7895981166252251250712) (lf 466997) (lf 466997)) (node (lf 8117540287063797563540) (lf 972862740790706184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 6493992581253686394892) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 1044936278149627918) (lf 9597689991)) (node (lf 3288653861) (lf 918841538044854318) (lf 8707836077074692112432) (lf 3288653861)) (node (lf 614467) (lf 1008906378532012060) (lf 614467) (lf 614467)) (node (lf 999920077649821850) (lf 1107975678689460260) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5301739535) (lf 3547567) (lf 9002983966861419020308) (lf 5301739535)) (node (lf 97318524477583) (lf 123151745400899) (lf 1044949476047454278) (lf 97318524477583)) (node (lf 128107668971721) (lf 9298167914032467279916) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 134155989114996) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980732527781374738436) (lf 3309933) (lf 9076545771971115532324) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 7084369458605781860368) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396576851988690042896) (lf 7896125303430559924288) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911023) (lf 1044936277746974728) (lf 16040911023) (lf 16040911023))) (node (node (lf 119307280490633) (lf 954852741401444376) (lf 7305703377987562766374) (lf 119307280490633)) (node (lf 516147) (lf 7084369463003828371480) (lf 516147) (lf 516147)) (node (lf 103367511432038939215052822) (lf 936833944040112140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1112522164304265398) (lf 6789194529629104635916) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204357) (lf 1153060609204125884) (lf 1044949472155140108) (lf 1204357)) (node (lf 204817) (lf 105557613084700) (lf 7969885243834116915238) (lf 204817)) (node (lf 4094074925) (lf 9298077831044803428376) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 1071941932995690510) (lf 5973401685) (lf 5973401685))) (node (node (lf 110510650499207) (lf 3309863) (lf 1153040261392826382) (lf 110510650499207)) (node (lf 1417261) (lf 1008913531129298998) (lf 7674737348549831868472) (lf 1417261)) (node (lf 8412634141899923931268) (lf 116553870327836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 794719) (lf 127555161251888) (lf 794719) (lf 794719))) (node (node (lf 3288473615) (lf 3490125) (lf 7969786155846221561878) (lf 3288473615)) (node (lf 4362477613) (lf 7526956208386795044880) (lf 1153040265822011472) (lf 4362477613)) (node (lf 59928820162629) (lf 8265096203806836424750) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 8707502788712033533960) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447000599) (lf 3506557) (lf 9002839860469435924516) (lf 47832447000599)) (node (lf 101717107957927) (lf 7896125277042280857616) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 9298113886230101524552) (lf 14295916691) (lf 14295916691)) (node (lf 17248886993) (lf 1153030365385375752) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 2483101701) (lf 2105569) (lf 6051207674188580175886) (lf 2483101701)) (node (lf 1335331) (lf 117660831105052) (lf 1153052357631524902) (lf 1335331)) (node (lf 532543) (lf 94563234840604) (lf 532543) (lf 532543)) (node (lf 119311441764553) (lf 1098963531162615828) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 11476770955) (lf 3309873) (lf 7969732111551181389844) (lf 11476770955)) (node (lf 95119232770189) (lf 1008913531800387648) (lf 9076897063737167347768) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 7527082324569524437036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345474265) (lf 972885282054144068) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 97316511015049) (lf 3539285) (lf 1044943975268007958) (lf 97316511015049)) (node (lf 3691421747) (lf 1008885487810871312) (lf 1071986469256413292) (lf 3691421747)) (node (lf 130305886822541) (lf 7896107282434980642868) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 7231862342004387381256) (lf 16040960235) (lf 16040960235))) (node (node (lf 963870385950048390) (lf 864770297789153296) (lf 9076689887159191650340) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 900803493189877784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 130852286586990) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 1153055654153191432) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 6789149494732342476814) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 94563235029036) (lf 1153029268558086192) (lf 1026919682161262724)) (node (lf 106115557171377) (lf 900818886352863260) (lf 106115557171377) (lf 106115557171377)) (node (lf 1007699) (lf 747687706351681572) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743115) (lf 3391803) (lf 9002839851673342902292) (lf 95117487743115)) (node (lf 26941189316623) (lf 112163272900684) (lf 9002983993249698086980) (lf 26941189316623)) (node (lf 110514274869385) (lf 8265042159511796252716) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 127557308735568) (lf 1990885) (lf 1990885))) (node (node (lf 10134659219) (lf 3318163) (lf 9076897045045469675542) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 783705505234534416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 8265042165009354391606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 6789194527430081380360) (lf 16980484269) (lf 16980484269))) (node (node (lf 48929945329673) (lf 774708756306296856) (lf 1071984265669754916) (lf 48929945329673)) (node (lf 466969) (lf 783709903281045528) (lf 466969) (lf 466969)) (node (lf 9003002018649834291348) (lf 1107970729612066824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 7969732107153134878732) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 7305793436785970806798) (lf 10134610055)) (node (lf 3288653833) (lf 1008901984982138926) (lf 1062977067220303920) (lf 3288653833)) (node (lf 1663171) (lf 105558351282204) (lf 1663171) (lf 1663171)) (node (lf 8389402717) (lf 828753601303609382) (lf 8389402717) (lf 8389402717))) (node (node (lf 96216999387275) (lf 3260741) (lf 1153051256911921172) (lf 96216999387275)) (node (lf 131403384971431) (lf 1008922871206674499) (lf 1044953874094030918) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 7527091332868290822190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 1099008061853302892) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235091) (lf 3285391) (lf 7305703376888051138596) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 8264961079325340647440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 963875879145553984) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960233) (lf 7305793433487435923464) (lf 16040960233) (lf 16040960233))) (node (node (lf 972861642219094152) (lf 1008895936929988632) (lf 9002803832771928522790) (lf 972861642219094152)) (node (lf 1564861) (lf 7527136356769936703512) (lf 1564861) (lf 1564861)) (node (lf 119311441748119) (lf 1071941932861472780) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 1044931879968833548) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1204359) (lf 17249001695) (lf 1153035863212032012) (lf 1204359)) (node (lf 794641) (lf 109964249595932) (lf 1044949473899970598) (lf 794641)) (node (lf 8389107757) (lf 7896161310237346398232) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 698140415546802196) (lf 5973401673) (lf 5973401673))) (node (node (lf 110511187370117) (lf 3375405) (lf 9076861011850404134926) (lf 110511187370117)) (node (lf 26941055082509) (lf 918839888039215168) (lf 1153030368606601272) (lf 26941055082509)) (node (lf 47834058006599) (lf 963886874261880860) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101321431) (lf 1107982275759226928) (lf 15101321431) (lf 15101321431))) (node (node (lf 26939175837705) (lf 3457359) (lf 7674674279463350894614) (lf 26939175837705)) (node (lf 106114751783085) (lf 8264825971336519286800) (lf 140753059315792) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 7379517383576880857140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 6789068426640514777096) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838921751) (lf 684626312694005776) (lf 7674728330355460833316) (lf 5838921751)) (node (lf 135802505339063) (lf 1008885487811280912) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 1008918473160114252) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 9002947931467330224136) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 4630683653) (lf 17249050817) (lf 6789140487533087719438) (lf 4630683653)) (node (lf 1368227) (lf 138549404860444) (lf 7305739412282139934768) (lf 1368227)) (node (lf 12953575607) (lf 1135001672419213340) (lf 12953575607) (lf 12953575607)) (node (lf 119311441666201) (lf 828747553654112278) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1155085) (lf 3391797) (lf 1044926382947483668) (lf 1155085)) (node (lf 130304007577741) (lf 918844280247222307) (lf 1044943978355015748) (lf 130304007577741)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 1098986071620747332) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114908697043081) (lf 3473751) (lf 9002947939163911618582) (lf 114908697043081)) (node (lf 12148170899) (lf 6715389541134645952528) (lf 140753999036534) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 8265060178308352278580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 918841536031588368) (lf 8707800041680603316260) (lf 31337759301653)) (node (lf 3825655861) (lf 963853888912588824) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 698140414741495816) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 1044913188270882828) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 7674638246268285353998) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 1008913530458210348) (lf 8707755012281399296048) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 963869282075574300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635))) (node (node (lf 112711552868493) (lf 3522875) (lf 1044943975133790228) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 963882476215304259) (lf 1108013064836268100) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 8265060173910305767468) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990887) (lf 1107999867945271376) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3490145) (lf 7231871364596804927524) (lf 1220629)) (node (lf 101716973740181) (lf 9297942718657935556624) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523155985) (lf 9298167919530025418806) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1044931879700398088) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846089) (lf 864780748853870616) (lf 8781713118765142343716) (lf 48932092846089)) (node (lf 106115288703129) (lf 7084360455804573614104) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254295) (lf 698140415009931276) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 9002749775282748817420) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 9002893891570336563214) (lf 13355901063)) (node (lf 3825508361) (lf 900818892459933748) (lf 9076861030542101807152) (lf 3825508361)) (node (lf 55531042086981) (lf 1135012667535654940) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 972868789379727398) (lf 6241820701) (lf 6241820701))) (node (node (lf 783705509597364358) (lf 3211591) (lf 6789140491931134230550) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 1008923970718318659) (lf 1062977068696698950) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 7822284274044454305838) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 140753461534830) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136316053) (lf 3252619) (lf 8707655926492527198244) (lf 117110136316053)) (node (lf 1499191) (lf 7822284257551779889168) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 8265096213702441074752) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248936169) (lf 8707745983091911983112) (lf 17248936169) (lf 17248936169))) (node (node (lf 972878684850651272) (lf 1134990677303123992) (lf 7969822193439333613606) (lf 972878684850651272)) (node (lf 1564851) (lf 8265006119719660945432) (lf 1564851) (lf 1564851)) (node (lf 119311441649815) (lf 698140415144149006) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105588792) (lf 7231952416195958210572) (lf 206716105588792) (lf 206716105588792))))) (node (node (node (node (lf 1335435) (lf 140753999085790) (lf 1099005861823414284) (lf 1335435)) (node (lf 6509797401) (lf 10939383836) (lf 9002983976757023670310) (lf 6509797401)) (node (lf 16980123837) (lf 9298122867041077215256) (lf 16980123837) (lf 16980123837)) (node (lf 5973385289) (lf 828747553519894548) (lf 5973385289) (lf 5973385289))) (node (node (lf 900799099506311300) (lf 3506477) (lf 6051207677487115059220) (lf 900799099506311300)) (node (lf 90671650296583557193433100) (lf 107215269249088) (lf 9002947957855609290808) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 1135024762163740700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321753) (lf 936849887965347896) (lf 6510321753) (lf 6510321753))) (node (node (lf 44533509398541) (lf 3211601) (lf 1153022669743390742) (lf 44533509398541)) (node (lf 12953460911) (lf 810727101253779472) (lf 1153052360450097232) (lf 12953460911)) (node (lf 114912724082885) (lf 7527136372163099492404) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 6789077433839769534472) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 107212047613968) (lf 9002893903664964468772) (lf 100615582834823)) (node (lf 135801968418983) (lf 8265105194513416765456) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 1008923970718318670) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153052362061512880) (lf 1153040260990173192) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 7969732108252646506510) (lf 11074084997)) (node (lf 3557138469) (lf 878297596391964716) (lf 8781478938181588418608) (lf 3557138469)) (node (lf 1564855) (lf 900815587817930780) (lf 1564855) (lf 1564855)) (node (lf 123709622395033) (lf 972862741730230294) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 24740957921293) (lf 3522869) (lf 1044931880505704468) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 954873077803057219) (lf 1153030369411907652) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 7379562415175108132908) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214430691536) (lf 936857584546742342) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7674638247921714299016) (lf 3277145) (lf 1153040261929697302) (lf 7674638247921714299016)) (node (lf 1482805) (lf 774698305979777040) (lf 1153055660864077932) (lf 1482805)) (node (lf 61028331806795) (lf 9298167918430513791028) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484331) (lf 6789149491433807593480) (lf 16980484331) (lf 16980484331))) (node (node (lf 5972893719) (lf 1008895936393117712) (lf 1153035864822644772) (lf 5972893719)) (node (lf 3825655833) (lf 7379472332187444281368) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 828747552714588168) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 6051198665889813790732) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 1153018271159943182) (lf 4764852231)) (node (lf 1035927981531652258) (lf 864786790463569966) (lf 8707800048277673082928) (lf 1035927981531652258)) (node (lf 1153027620096901296) (lf 900819985864507420) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1826971) (lf 127554355945508) (lf 1826971) (lf 1826971))) (node (node (lf 918828891447050372) (lf 3440961) (lf 8707800032884510294036) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 1135019269370642508) (lf 1153051260133146692) (lf 91277957943849737030778894)) (node (lf 114912455598217) (lf 1008900880974069804) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 1062968269717995608) (lf 1925315) (lf 1925315))) (node (node (lf 29139004497941) (lf 3228003) (lf 1044926384021225508) (lf 29139004497941)) (node (lf 101716973625493) (lf 7822230214356251344912) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 7896107289032050409536) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648378493358686254) (lf 7231952413996934955016) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 101715094462601) (lf 900803493190197272) (lf 1153055656032239652) (lf 101715094462601)) (node (lf 105565532897432) (lf 7822230218754297856024) (lf 105565532897432) (lf 105565532897432)) (node (lf 103367511432038939215151174) (lf 792718755963994124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880247) (lf 7674593209172499939340) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1677795335) (lf 3473695) (lf 8707754993589701623822) (lf 1677795335)) (node (lf 1400875) (lf 1008905283517022260) (lf 1153056756349190192) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 963880277192015900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 1098969578946330662) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187857) (lf 3342663) (lf 7969732112650693017622) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1135030259721961539) (lf 9076861042636729712710) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 8265042160611307880494) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 7969624018563054534664) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087250813074) (lf 3539321) (lf 1153018272636338212) (lf 954862087250813074)) (node (lf 30239992635415) (lf 7527172381168909221904) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 9298167925027583557696) (lf 14027399313) (lf 14027399313)) (node (lf 17248936113) (lf 1153029265873731592) (lf 17248936113) (lf 17248936113))) (node (node (lf 33537050976269) (lf 95668450738204) (lf 1153022670817132582) (lf 33537050976269)) (node (lf 1466523) (lf 7822320290746845429784) (lf 1466523) (lf 1466523)) (node (lf 8191327264458147414166) (lf 828747553117241358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050675347548) (lf 1153022669072302092) (lf 14020088513050675347548) (lf 14020088513050675347548)))))))
set_option maxRecDepth 524288 in
private def p38251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52e602594b8a9871b2439687772371530638c93dea97700a4018802d297552fe24f94bd8ba206a2a5dd0ad232e16e423586f92973138424854b785a252d68dc8777237d52ce39691b8a963119438685d3093d52be17493daa95b43f4a55c203207952a60f580a2a94f0ddc1ef54a58016006c38185b70921528e9c288f6a943236447f549f80ce40f4034949d840643f2a4dc7e70e364fb2a4cc94f111d17ce32e85308bdf17cc2f78666a92f0e748de54958dba1f32a49c4630de2166c23f4605a86e40f2301c6030cb61812a48c079275d523e318858b0c0152363d387030dcd5226a4394890331522e38185b7282503ee23580faa91351e447d54878e1a177424f548583c20eb603480a087570eac1fb83aca9071bdc395548192ee21a2a3fc5f7095951f6007800b034951ee00581a6894f11b4253547992de21c2a3bc4ed01450dd603984aa86e30dd41f88370a8eb19fca39c6970d6d24c603c8930a8e317d42534cb7881a101c2048cb6a8df194c0d6c43f104506a60d68017035151b611a8045049151ae1e783cb17ad51a60a7817a8fab19fc31c86b68fa31f5436787d0a8cf1a0c2bd9465906a1aeaa31c82b104951863fd867901864fc439c82a528bf263444ec975113951763dc87bb1af1228647388a0a8b70a0416d54598e0e09422d9c5b30ccd515e05680d8a8ab1e9c3e754438f4e1c0c3e74397a886514a1c8c3970722100aa29c6990d6d514621e83a4a89f053c0d3543f905e1af282bc9091312244a7d9cfb3287e3ed408d9056a89b1cbc3aa544b815a03caa24c7a70fa5511e418845a84cb1c8c132544590661af2a21c46b0cfe1a0424953e7883a10ec22d46bf842e4f9a35ec6bf0ca61af246bc3ed11ce235a462c97d11894f9e1078209177108b616082c9050a036a114d3e7045a08a41118baca88308541078209175950fe08781031fd550f605680daa87707ec06d54398b1a1ec2a1bc0ad01e93ece088811d024e3ecaa1ac239050a009aa19cb03041a2c5aa18c0190dcd50be388942d88ca12729f2c1e127c950ae11b871f0dcd50a60a985ef0b29509e0e38b02a84b1c7c0358260a8470284a10c0a300ce05025cec2cf169d2d965ce8b650f6e2d7a5cec7b90f762e72a0fc98310a922b64bb88ac9247253c491541da81a2472a0dc8f51302214aa0cc5431701505e2d29415931624a64be8928a82711ac271804109211eb637387ad0ccd5046216844892f7262c3f9884b909625eaa07c46308f912662328498a81b260447a540b8cb21994299540998d608445d748018ff62002a03c115024604847f550a1838e06ec0e890a0a80b082c58547ff8ff61ffaa01ce29038e06cc6e480691c815006a008db7036636d2a00c1c70376385a9ffc1fd17694ff60e5859d18314fee3e4880ea7f3053c0be40e189fa19b428c40dd81ba003407053f78d0a120c29953f58d361f9441153f38f8a1efc37353f1882e1ce440253ef88761a6441988230e36107c34188110e5e06129f6c69910664fae21d8824a7d34e0443e53e7a7ce2ee41108bf6a7cf086c1138c7488bf1a244084185901e20443d386fd0dcd05fe0bf800f0309117611a803f0e0a0d8412740a588be0fbc22e40a3814a002c05153e580d2028a421c04b091917ee0048843108112be03b846d0bf61c8425753d98bf64f629f1c441104d4f8637c848aa7bf08dc1cc8262a7bb10fc41045bd8b6216f433353db846e1c6413053d987464ef29ebc7a7073a1f9a9eac6850a6d4f4e23684d30e2e12b29e8c335074d4f3e0a781aaa79b132c9dd53cb88d608d40268026a793162c33353c7899a21229e2c6ff0a56124a9e1c98310d525ae4c0896a9c1f383c33353c18e0e013424753bf929e23c29dec7a70fcd221e26988498e2e4eea172c849110d02d60fd80b485c30b941708402927f25bc49f44a988da12a29ddc46d09554ee639282f8a75f11b49d753b787e60bf29dac01d035d4ece2a5884d10fd4ec63918826a75f1c9425553ad8e46098a9d5c23704c94ea60a781a4a74f15bc35b53a582de05d401353a385060bf29d0c6850b8d4e7e23684aea73b11b439284aea73708dc3928264a7331a042b78532a72f20a44188d7ea72b162c2e6539391da21864bb8860a723107c22d4911932624429c7c8ef271b25bc436538b8d0632329c4c7a70f9922fe340853290a3214445f53878d06108c4085385930623aa498c72504c5245e4c98930909b213448b4899931222629c1d37f0bd124e64ac8938a703212c49a537f92722564464537d917225f4439537b83f603d29bcc7b90826200a9bbc8b912fa262a9bac28305f14dce427898ea6e308245c0536588224d929b7c3d726914db61d783fd06014dae11c823b08054da614182c4a69f1fec9a7536780ce027c00680f4a6cb1fec33e87b910054d8e9a98448916f262445b536188de11c4333535f8c1e161c2d4535d8b0e178a9adc33526ad4d66206840b19054d5e141842108054d563fd83c30f7211244009353930e23729a8c32f07114d3e33e880292b705dc0fb40fb8e06124207cc0f9002a03ea472c85111c922ae42888aa907f20fc4ad86c8914f25d445348a39326228a9a6c14f004d4d2e2c585c8930f26244c34879932621e2440c95911014d2620d845490eb1084160484f909e21d29a3c4ff0a614d1639a84010ccd) (ReplayFast.packedGroup 6 0x3f3401a8095013213b48d9846521fa018c2ea814b0e22127c47b88fb130625bc475886b10e2524c8dd8351215a0d8c1ee8377237f06640a3817a86a300d40a4859d03fa059a0a5d1a3236643f42ea8063236a00041d8846522b608dc38c826306ee0e6c8de8603290e23ec13d87e912de22548dd887112ea066445d814b02920d44856836317c125768d18181000e0264272919709da46cc09a812922e240f402f895d22b61c44167820321fa46fca2583dd067e52749d490aca93b017c23280370b3a524c8dd949d093e23dc47a8983130221ac49e816b29430834315549d8ba2174c8de87152779512e388823306ee0e7412b91bd11225284a5851bf8e2208cc81e805f08ca23c4474894f1302223c47a8257093e0ddca5e495da07a1c649ef949c800f001c04f803d007642b47e6849183fa2c92003c00721fa077c050803d00762572003c00722b61c4403295011f9a1244050803d12bb42b47e681fd175d124623281eb03ca024c8d990ad0baa052401981fd093e23dc4c1886b02ce165c2cf859d2376465c37b83a188d61242003c465046e1c649ef82630e56520c87e837707361ba437a91bb00c646f48db87a50e1a1774a4388f711f6260c4b7895d10e2066400394c3237d06068c281810742512aa59c5150ede46daa25c1b1014200f40e490ac874313b40ea91b28303060437483a109ca53b24b8c065026a04bc7e6903d014e151c16a88afa85a1816076948111f10e863958719074106068c2818121fa181445784ed236608dc38c897104c5181630288afa2b609b4a6c4605846e1c64131872b07461bdc8de85c18fd646ea0c0c1810743535c1b3d15b230a0b8e13691708303468c03186051f9a461423282370e3253e41318261232e0ddc17184ed23661754a7790ad007a060404d8367299252aa1b3d1b3087a45c422391971f9a0f1c3f787ed237646f48df86f70f4e17043c191b70a7614545b9936f16b506068d1846529f2465c1bb806309da46cc2ea94ef215a00f47e68035013252ac232837700c61754a7790ad1cb60bb417a91b90e16537424f83a111ee23ec4c1896f11d621c423f94930332165c8dd814706ce060223ec6e705161d8c17e42e3a9f2465c01a8719046e098416584650e561bd48db851508fa23c4474894f130222bc47a82e322e20a6c223831492c32da4a7d844716e118168c291a308ca00ec302915b04660194136871122e204d404f809b09da13948d99197289643f40ec90ad006e167423f88f111d223ac4a789811306258447a849f296217448de871529761f9ca598787236d52ee03283772975512e3888065046611941bd85d5093e23f44a7888f04ae0b2c101944b207918168c282370e32098ca7f84ed2366181487e89718746534a302d1a329fe13b48d98719046e098416595010baa018c23291bf0f061ddc8db91b90e161cb424f88fd129e25c43ae85470c09540609494aaa9ff1c6411b82630076461404f872b02521bdc81e91bb040643f41d187eb237953f641880a4a9f710dc1d283f108a953e638c94f789ca539aa77c0370b3a052423f819911d221be4c0886e800346d4a778000a9eb0e740d5452d88d6011c29654f38a8e1d72a78c5f9073a06a2a77c12129b10d5e1ad835708050b8e17193daa9cb1cb439e54dda9ca46f2a3fc71708da135ca3f54c985ce4f6aa63c6d90db6009aa4cd49911f914b6297848e8a4714b429186669013168c8dd42e3a95e531c8dc870b28590ab634d8824800346d4000880880070b8c15680b105190006a6e86e9046e1c64131872b06ee53248de8001230a4f7c87e800329db465c37694cda99a46da001c4e1099a46cc00191a28003534c8d984d70001532638c823704c653241cd91b7230a1bb400094e9232d53ae02c94b0a9cb1fb48c243a1873e0e842014809901246d2001c1c30e1a000a404d4cd101153864c1895d0d91532638a878722e209e4137918522b60e6c434c23704c52026a6e8869299220248de94e9232e46cc38b91b7046e098ca698377230a4f7c87e85d729c92026a749197006246cca70915b00ae09c48c2880911d6260c42a81d30115538638b823729c2098aa74c717099a539e37c872aa9cb070c02a84630062022c42a885313062604475886f292611f423f8199237614542cb859d028e3f34856804306c6060aa70c39b29c1538ea0f808aa9c3461413c94d8a993532443454df91fa1d744a7897090d3468c000918510d253768ad94db84de53668b894d78f2246fa001c05908ca175424f88f511f626044b7885310e2000aa5dd4bb29ab1dec8dc54bb8e2208cc444825705960b5481e80ad025603daa59c7a30d921deca59486980b2119411b871927be098c87e8377073646f4a4385dd11ea23ec4c0896f10a621c443491b30386000e0458003033121a602c94bb0376022a24ec01d01bd00068d1805908ca09c413c915b22e208dc38c8261295e531c17382cb237240f4385849d11ea23e44c0897710a621a4076800103a2022aa69c7ed237953462208402a99f0e6c13153cf8ba2175487e81db279d52e623594b8a99b1e0c8df480988c600c423f94930b3a20248dd83632159507ea0f88eaa99700c4a494809806211fca49859723761bdca2445c18b8220243e654c98e2e11b426b84aaa98f52bc17391b90a8e40f2a62c8290f99)) (q (ReplayFast.packedGroup 6 0x1c4a6453a9887e4fd29cdc07927354d6e23593c0a37b017c0329032a377149c24751b987fa0fe41d351b787ba106c1ef51b58b1617f2164c13501350b0e16183f3059146ce26793baa34704bc04d519780da4e7a177c65107da0bbc4a551858e3a4eea296c6ff0a590bce21e935a85df256446a426380d608dca12871f05de0bcc131517180d60b8a448c8d91121098e131838f0805456e0fe80c8a1fb04bc07a50ad8082138ca42503d801a03da7e6c23707464eb2799c5fb11ed25ce1cc8075275125be1cc81a892db08dc1cd872304bd24d611b826304c20e3c17042e3846e0b8a493c72128e123d64c489268e63119447a45bf80f24e722d9c5bf0b6511fe231847e80071cc400149318846100a132c075046e0e8c13248eb846e23aa47ac5d5093d23c6328893512fa251a475c39912610e7e039939e85c71c8ca6741ab829206e40cc4001a36a06ac38b846d000212c4171839f1e6521c60f288f485c721c4171488d80ee51fa171d1b503561c5c236800109620b8c8ad45cf8d0a1722255c46d073f01b425542e380f212aa0d5c1ab00a2468c23291b50b9e3ccc034806b00ce43f48ad903d04661c4417187130e2a46e48de82d50a8e17741c1839e85c700048da85cf1e660b8c8d194f7232e12d48d981eb28ee22348b888eb0652529a446c5cf1e6646d400091a309621cac37a91b70356019c81e806b22b601a487e8051296a0b3c388823308ca151c446896d12ee23e444584a1032e095a171c1ab0b9e3ccc035915b00d243f48c2837b05c623ae8d181ab0b9e3ccc035915b0e2208cc033903d00a246d43bd8787237246dc16a872d04ae23aca79488d8a8e1cb43ae45cfa36a173c38c915b10e323c413791708b9f00048d184b7232e46d425894e6873f095ca4c84a08357468c2328001096246d40d585cf236612f425a839f1e66465c8ad804129ee08cc03287110142027c38987150362077c0f291b9237a43f485685d302920e0c0cc887112de23ec44684a104ae151c168903d025e45c22e7c8f10b9d259606482d510ba03b4432c98110c923c6a6b91b48dd325dc4b645cf88ca000425891b522e225cc0f588fd014242b400780410076465c7e685cf0e121c64389871522b646e48de823305a21ba403290fd11e2095c444898312ca533472dc29b0dda1454a7248f186ee0692374c23300c605241c185dd04ae22344b78871036606622e7c001096246d439586e90dea46dc14d85150b9e23c44a789670e7a1cb4a5a4973a2e246d479989730e3209bc8ad49739e6646d400084b1096e539c8cb497183c653c24aec01d01f906ae8d191b529ae06aa47ec1e711eb00f405048eb912223644b9488f8df2223a2e7c6f9232e1ba42e780370901170641783678d321aea0d5c367073e06ac8d9439f800246d425e84b51e6653e48cb41aba36a535c8c291b5073e52b48da918503560e7e1cf91bd11d61bdc2e048eba36a1c6400088cd89621caa447c5b9297121b64c988cd07d90e7e8da8719046e0e8c13141aba36a1c648c28001096206ac8de94830b8106ae8b891b50e3208dc8c28001096206aca7c872b04c2098ca4191970dea0bb41cf91bb236e21b401e803b215a0dc47e682c30b9e0d1c28a829b195e32c4342853a90db46d437a91b723761b448b89185000212c472d809f014204a407781e71f9a0b0c01390ad06e20a6c0aa85cf068e163c65841aba30a09e479940018002527c0d5486b8876511a420c1490372167401b8168835746d40d58000901310841b941ab8356456ca6d8f328b9f1be437b8809232d172e2a38605000d0d461bb81a8835701d487e8071295506061a385a302d1001e3858547285900068da800101fe535c8b8810f023640f4a1b8fcc8003000479991b5000e059e236871709b612aa0a5c237126102ee2e586550b9d001e8d180011e6646d40c08007036202ec87e94c122b6059c27684e52366465c0a5809b007a072c856414b8e2201940d88465012a072c856814f0296127c47b898311d606ac7e68035292646ec1b194688357019409a812922e240f4167944b0349059e05d90fd036253048ad80a306a245c4050803b1f9a00f48568041232e00a4007871100ca11940fe8167093e23dc47e8983129e217c44781ab06ee51f20d5c71100ca08cc0d5825686a31c444b841ab85a20c148dc94b30199059e2e881a6817702ec27681bf236502ee0d880a1007a06cc8564007a36a000479981812346001c27684e52366465c1a880bb03be026c007803d007642b47e6859d1626052c58a858b0b8e1a1458785152999052e2e885d3292e06aa05dd1b300023ccc8d1846521fa018c2ea814b04661c4424f88f7130623ac420886b10da026c014803d007642b47e681490b3a00240b380bb08f521b62ea846500c6127c47a8981127a23dc4c1886b03ca42b40a480370b3a52840b3414ba34646cc87e85d500c646d40008f3308ca456c0a582370e32098c0f28377073642b48de814929110d468da80011e66468c0c0800709ca465c27691b3013225741a894c122b61c44436917112e325c4a6a486da982456c38880651f9a00d4232949d07ba0cfc4368363279e46ec24f94a3292521b638880651f9a00d423290ad0b3a07f40b5886d12de23eca5f549d80ca52dca254351a36a000479991a30302001c272919712ba) (q (ReplayFast.packedGroup 6 0x14442a1805f01922174430940d11da2592a6dc6c1281d530ea61904116ba52aaa61d4c1040642be87d84b321f12e061be94c3208200045c090aea9b301b44bb9040a9871244a67800129862d741be8b810922080c0008fc121f643e435185430a2236246c086810a66535e32e86b6a9ab01aca3054d3924215b2a61c00109220df45c094c1220247048d394a38a8617546c353ef8baa175c8d75397924223b25c0d39700da25dca5191c086fb0df45c08fb12986079c0f5948b205a40dc823837127dd530e5c0837d208242be81f8491205e2d7481d85d5000251d45c281410ef641146c34b8186fa124400094c11702079c0f5948b06e242bc2a18d2b0406427e84f90f7068e4412a4ed4d31f8142bea4e9182970353041be84910002530c0f290af0d7a2e042a194cd840643ea5c0c00128ea2e0463d814108a6082c6ad50af80020df4a668543215d534e0fe909ea99f080c87f54cd9f96532485581fd1901530e020849103e2530ca3b8203220a1fbc87f54c98d4646928d5c5450a8646aaa61c5c301f5530603684a89307260c8c4437d800252f41be8fb116ba40ec25c903f03ce07aca45902d06e251d481b904703fa0d1c58f814129671e448254b5d80da25da1bed4bd09220004a60808d00da01ac5ae81e703d6522ca3a94f70e261c541be4b6d8e2653da5aed4c100da52fa1bec3ab06e251dca598b5d06fa150c5b654c1a98201040a0809e96bb3f2c85591ab235a041c2a28b5ca98352f4248879104064422a5fc4910002080c87f84b921f552f682094bb892252d2a5cc501016952de72c8666a6db10f49b654b5840644025aec34716b952ce10190f2a8ef080c87b437d86f60df48834965a81e1b04a16449180d2259400781a7296601a4a3b897712ca00f401d8491000152ce034947712ee2594020800f00024e5c0f081a6a95b45648c1826d22dd52ae81d84b3207151de4b2800f00d2069ca55800112ca010401d9477007a12460498490a8ef01a4a3b54ab80d212a2a3bc4a928ee469aa51c4bf23352596034800112ca12a4a51809f0142521407f81df230e40dc8c186a30972150c6c486bd0eee4634a53d487000d528e03489650142077c8c454a1a90e4f82a4cc9210ad5523638e84aca90f50742b554778966466a9bcc6ff091d260e3f691d292cb0ec4034800109520284a4281d912ca260c9bc94870d7a51fca4c877728ed521e2549487291a150c81a903f0d46364413685d320663f34824548d876245bc81d91a5088e15143518d6123561ddc05254879b12083463d53798002521c6c394691f9a469c9bc91c0930701a42549485014207644b2809f000204d44c1948d293f1e4435e549d87620dc48558fcb27de46b2a4cc3cb1ab55236857948d292f1dec822548da07615143bd91aa930712a44c15477a08a40ec2a291aaa6f3174c8e950af9b121a8c8578fcf03fa31ea4c1c001234e4de435e9477079620cc6ad4965813e00044c193970df2123c283896529f2523425c917304da4572a46d16f04da45624b2c98301fe04d43bd896506424f6a4b2c96522b240ec8558fcb2356017405381fd00660b542a2948c92cb46f425c9045207e45748578fcf238a029c0fe803312c9523607680c910be219aa44d47f1ab5521ea3b91a6a8ff20cc05254778a864102248d475170251dc2a1902d09223ec2a3bcfcb092242aaa3ac111023a3ec2822c5430a824112a38c6810d75260e4c191c0a8d345d4136915ea8c30ba49f8c71f04c14fbe0fe8347189d4e5e9cb91a5096646629cbc4bf097246529bcd1c10d46260c64090b103fa3f428ddc56b23471a743234009a71a00224c9cbf704162ee24c4c2091901260e25c91a693031c94256497d8222049c81a49778e2e12b24bac0672775257e20b946092b311ac8dd42c980760b224abc0672345253e235948c929b1194a43494b8ff64fc24a4d3ef27d903862aa80e0928f20bc9cb48078ff6201a120c231048111e6231847888f7118c23d448188c6120212bc23304ad127e232849e91cf1fec9bc48038ff6200a24dc4650935128623284a0900b1fec40248cb91ce232a441c8e7110521de473887691a72564469492d92b2255a48cc9591259243e4ac891891b32564487484791b2211a458c8d91161216e46c885a90c7253c431490d92ea2432482c975120922564ba8894920725f448148b992fa22e2468c98911a121164c488449213262448448d593262352460c993118124864bb892090bf260c42f433393020cca41ec98110791b264af86c88ca325343284945928e19424a1c9490ca123564a1865091a7252c32848d1928a19421f6c8d507d9233e46883ec9167234c1f64845919e0fb2199c8b3066500264228008907b20f40044847908e0022a2cc71100ca150ca16544b8e3a129a003c05f000d50de3169474a85f07aca3b5429897a53aa1bac46d06e9509611a9458a7eb11c4a1453e180ca50ba421c46b10854f1623593c4a7bf11ac9f053cf80ea4f7a9c5c681271505560fc8154851b08e41464261846e098212fc23704bd1416237850484a308d4128424f846a093a125c2350495093611a824c84bb08dc12e448d88d61232249c46b092512b623684ac8b2b11c42ca4249846a09229a7c419269d123e235848e891711ac2454fcd80ea3f329e0c0752981000e11c8002a75b) (ReplayFast.packedGroup 6 0x516447c89210222150ca76917291170df425884910002516447f88910e22017c40c888b059e0d44a5a488b86fa12c4248800112d6044440c888b22e6138c8b682032202516447f889111f22484388805f0a860d4416a91790ace143c8bb877122fd222e1be84b1092253ec00047d58dda029c01a829b01964e4ca07405d859e044c02e80a70a2203b4432891d0acd12461be849122b2136c8af449186fa124426d94cd06fa206424884ed09b6469400084e5022201a444581cb0fa9222e8ca91a500025324258870f23561dbc8d4850f0dda15b448f938508f216743ead44f21551c3ea279195234a0004a6490ab0b3a3054608867f0faa196c2e3449186fa539ca5a90f3234e0174000896b022220641be84b109221a8c8ba82cf035200041bb839d23a61c3c12b949911150d461a88256a1e725ac5c0481986fa02644b58001022252b48a994d909da136c8ae91590a862e542ea85d321e6459c0ef9155088e45a440a881922c620c417f82d319e953668af94ad800204441be8099096252b40f581df29b2136ca6694cf0002516447c89210a8653baa6cd4ad03be52d2a56c00112d604441be84b1170213b426d94ad0a86516447c892129b21a8c8b9826d230d53662b58000a96740fc8d1c4ed208125ae4b59107a96641026c8c4db208125ae4b58d910f2245a26c8c37d12d613b4a61837d096200046c891070d4603fca6c510786fa12c4a788d9192d60df426d8d909b0f361c883449180da12424b5d4b512d60df48d194e722be0df402f800108ca12c41199459216223faa73d1c109b2469a8d1c1e1238125aea5a837d0c1253aca73847309de01b4258800112d6457c02e82330592468a4b5c37d0c1253aca73847309de077c4b554ff837e304aa7dc11129e71a8ca6c54f18002516447c89210a860444a77c0010ad618545ca54ed8d4615aaa75c00106fa12c408886a322be53662a194d8a9cf0df48d384cf233553762ce847aa9871e448e554bd8baa2e52a5dc43f080542c603482c91fa2029c0d3944f028e42c40198846a95f1a0c4054d879b0e440aa55c8ed1242159aa51c3630b89468e7e880352346165c2ce90b1007a4fe28d1c463014e14448d188e908f546ee38e939ea34720f40a381a6a1f319fc2e34fc1902a45e20c9c1930bf5361e40a910892d712bc4c1481b8d0214c2248c545273e1c748e7437d86fa206c03580a3014200ec0a08fc100020df44b5881b00d61244817898120764104a5790451b0d3f0640d806b12d60df424894bb01460284020803b007a03fc4c0800102823f04a5791ab1b0d427ea0e856698030c148b74bfd82e2055240dc96b06fa124400094bd16ba427c81d8bfd208a028c07f90330e2240bc03080011036300424f81b3037e23e4816903f1242223c8d190390ede15b42879042903717742ea9049207e191c32288150cfe206c35d4bfda13e52f45ae903b20661244817896b06fa4f8447c8921014603fc0008bfd037e43e284fc96b06fa1244000909f0a8646ec6c390f2a377427c000837d092225ac8dd80010a86361e6c38bfca92f1bc423f51bba8b223e44908543014603fc8dd94e6a1f346ec81f4d87831a361a68cd1730bae45f24b5c37d000225ac68c903300d6260487c94aa9a3312444b5902f1a320df4000806120822d7481d94ab0e221be487b8507014603fc4b0864729ee412434e87130bba4114250941d0ad125ae1be896b297601ac050803b0e3209840518321028143e602080a092d70df405180ff2976530468c84910002191c34e909f040625aa87bc041215f1be4247496b8a8642bc87980410df253dc388848f0e26141c881856905aa24744b5875ea13f1244a6094cc9b231e448d84d2b8cba1aea68cc00121f2410481f8b5d097240ea5b6c06b0141258638a872a86fb0df45b68d9103ce07ac68c902d206e258409a9035088e34ac820871929060dc482383471a3a51fc698cd31041a313a695d037206a09b481949619b223464a60849116da0df401d94dd03d640dc817800120660dec695903512fa2582695c001036240ec0f381eb2082525c81b837b205a052481d806327c223eca3c81990bba412438a948306e2411c1a38d2a9a3336440f581e729822db41be8491000252d468c8135299a150c87b87192906080c1b8909f1a5543de10194c29b23530487b903b092240bc81f85d5297a2db400086a31b221af46c387772089522601b9492a1ef53045b6837d0922000468c813529d6528c00094cd0a86080c00090ff21ee43d4351844729123622a75c49116da530468c80ff0002533410194e78a8643fc87986a329b3521ca2c54c3a1ee43cc13690f4a94745c4a6685431b0e5064a5194bf8bba4722a0cd0ff0ba6441a68cc001040643ec0889418970b2da40cb8b8496db124400094c309220004a5f902f29b2410481d84b9207e079c0f5948b29f240b481b904706e240cc1a3837b16da411468c54dd80d6027aa5fc49121f207aca4594bf2975346668c83ab0e2a53daa5fc6f9040643dc88287eb0e561c5488354698676055287cd4c1297d3ec641b845a970351a48c4437d892200041be8b8103ce51d4a6194c121f23ec4816903b03fa410463d9045164a1dec0a050f9800212441be8b8103ce530ca6090f8a93b1b14a0750f9a8ea080c7e0cfc121f643e4a4e80a7006a)))) (q (q (ReplayFast.packedGroup 6 0xdc8ac88e9281a516484b8129204e072c9ff41bf837e45748c1c4e526614576030918702624c6c0df8129205a08f41619277204e0a5c8c8915d23054646033902d099e4614424879aa30f40b493b8b952307361c8a3515d830e4cac97f86030baa12e466641bf84620184995902d24ee4b748ae914704ce09cc998922b255601ac38c81bf026204dc2759097204e21c4a41805b014e43b499e8349205d06fe8ae914726564b740df902d24ee08f4030931b097e080c84b8129204e0b0c29a9167052e144404c8cc8a303196c35b51678aa24b7411e9277204e0b0c29a82970a222f028aed02d1b0e49da84fc8872635018684f8060a2b3167423f509f80d240b493b8ef11b0e476401f909f255609b48ac4d8784ce09cc998922b27824aaa4c1c2b9049101868a38b951306409c01d9147265640b493b8067013e026c258915d245601846c392ff0baa1c4424f88f7270a09b495581e521da099c8ec933108ba139499e948925b945760338983204e00ec04f902d06a2457497f84db09aa1e6a8aec06706a24ce44c190270076027c258914726563bc403185d50e16127c47b9385266213948ab92dd23b21bcc01c940f0a0e50f24c1d32b2086425c8ae8982a2c700fc161498380ce02dc8169277013e010401f92dd23b20b0c14b898302362cea4c1c4bf096a4c6c4c19330a2bb45746c392fea2bb4cac8a3915d092a17543019331016e139427592dd263614d42888b8ea2bb40b408d9276a2b34cc491591578e321bec883c86904c2093c179824ca2071c1c12750ff87f20b1287dc04109be027a879c4eb266142c6383824ca1570acc126509f80d2077c04d4f3388ca3ccc0e25049807e0922821c203228d40e63c9931aa05f00dc231814900122102816d3310f224d026c8c4ed2661361e26d933082cf01b40b34b958406425a0b5c16b11dd260e44392fe82d74e340fe816a91170b9c07947318566036229dc8c3071114d629a86570a750df601b94dc86bb0bd438f93aa86a30bd49f84263a8321754a5f41ab83560d74000910712f90716031873083570d741a8837d09620004445903b13062e5481780631b0e40fc2ea81c522e241244a688fb28f206ac82294fe835737e4035871f04c621a41bb81ab205a00f41ad81bf237d07161ae888b20762e548178d87207e17540008983206e07146c890451825364682087772095361e1be835d23452e561ae837d06a252cc7e6904920824f043f6903693070df41ae94b306ba260c817837d0132222c81d80010c121a8c2ea8b95173e411435e877720812e5e1ea845493070d741a881e103be3f3481f90370fda41224b7c43708ad25ae01a851111212596153889d116522462b3891f123a4e14a0689648c0b017c00382d30c091f6619a836a8ebf1c8c130470f867a50e2248c28b0dcd0d761a8870f22e2124402f80010a860df4258835d09da4f043af88f9285a126c3ec94190baa47223afc111124253b43af435d8e1e0d740f5835112de52d21aec70f06a20d743afc20321fe077c4b7435d800204441a8870f22e212442a1837d09621a8c72f91d311221fa42e9826323a22e548ea835d08a202641f0470f89220d441be84b10e1e13b43af87d71f9a25ac3ab82031b0d25ae0008983299d1d7e1be84b109221c3c27684e50002044402f85430ebe1dbc4b591992392470c386850f213e50b24b5c76f0d4625ac8c89181231652c428794d311f125ae3f6877723c11d7e1be84b106a2124438784ed12d601ac38c886904c210f416580010222017c2a182fd07e611545cb91c50e16001c47c86e90ebd2e5e25886a3172e4644a4394b0972f1fb40ea917d088e2dd404c8bf092d701ac000946112d63f34a6189838222150c351948700be001c24d85d5220525ae38c878700d6518413082cb00be150c4b59187232246348c594b10e1a1cb4a6f496b92d61e448f0496b8fda530a387c35113061c3c8ba8b9712d6474a5cbc37d09c6466c00081110922017c2a184b10e1a50b48ea88f912422e5c3b891cd0a1e159a5cbc0010922150c02f837d09621c34a1688f90dd2473c169875e8e1f0df41a8806b0922260c27180010222017c2a18465096251848c4919b239e001c47b88ff270a1c3c1e78b1103c252d24c1d1c1130625ae7e694b49123150ca5391ce8e1f12c404c8135296a3f4485880350a2252722e1c5c309251246248870f06f902be057828c89230d4424880010d46222c8d3871900d621a4130843d060608dc4b588910fde1fb48d691b1235e1bdc3d3883108fa20bc557496b888e22468c193c1299920669f790fa89230df4248870f8e1e469c27691a48e1f136426d91c089230004088835100d61244000837d06a218240359461112220648d391ab09ca53349e0870f03aa460a448c35100d600041be94610c120264351888b234e46aca4f8b9691170d4440cc06b273912469ce916e86a300044b5897d06a20df4a59800106fa12c41a890331b2240ec38891bd0d465284822904109ca40e43b790430a1e1bb42b6891f123a4e14a0684790c1e127a1a8c49100be00042a1837d096204441a8915f09da13948ae91570d4615ac48f891d270a5034a16800709361b048b1860f0ede11e4287916086a300044b581110922017c40c837d09621c44a2c88ff1122222c27690ab059e0d44a7994cea157) (ReplayFast.packedGroup 6 0x18eca56c67f0d71529e31686b8a9431c6412f549f9156246aa4ec84b1315526601f80a0a92f1c84255549391b2263aa44c7050495521e4c5884b0ff152168458203227551e62828666a8b31ce44a580c528472634486851aa83717140259378a69310dc1e89348a833012412453ff8e7240a29f8c84d0a954fbe37d824aa7a701dc25453ab886e0f5422c5393962203ac583534d8df64d0601f824ca67b2d7426d81a301412d7626d8b5ca67301bc9a649318fa61f3419a893086bb01c41ae495d80de25740d75331815a03f2995c2db114e22ca98dc69910454bfe0399184a5bb168ca4b435180e20d428acc02d09864562876c70721d94aae1c4937f0bc549de0249042a457002c12751e18086060a8ecc24d04c20bcc43451cf80921c141b4824ea39324cc2ef5183808e123224dc8290fa1016e02d91c92661064ea16849b0d8e064a8b3c6dd0d9a1f4a8a3c361049d43b602683a0a13f16e442149598df213740238958a12f06642e8939ea0871bec816c35f049d409e03b88489f531bcca0748658e2e21926c8c4ff0e69260e19a83a8926b1c5c1ba42e18df2075e270872a80bb1c5c266948280b74ce402d8fa900ba00a4998893503ae409c023804500864b748ec90ed04d609d413b86f3245649dc9558719275a4f0484b914700a60b843c9931b021a022c1ac885525fe4e1423f91590b464cac99e84d729050df638c82ab8df61caa0ebd3310052002c02d8fa903ae49dc137827904ea045c91592ab23b21c649e0804d00921bec434914725ba43b41bb8055036a0524045885510a64e1443781990ba20aac98d93d325fe175499584e70e550aae02d8fa907260aac97f41d7a66200a4005805b1f52075c915826b23b2013402492dd21da0df497f87932636071c1c9437d80b63ea438b837d0232040498d909710cb134c1ba437d90ca016c7d4805706fa022a446c71709ae1caa432c05b1f5206d40e79147111a4caa1bec855270a0aae44388492636135c288837d2655075e02d8fa9275a4f6c84b82cb00a6029c08085cb25fe075c045885310ca40b20ebc05b1f52260c02d8fa92782223495581d72655017699c805d204e0aac9988935926a476437d84b100b63ea46c8927704de48ac81cc7190e55364602d8fa91b221e4c97f84bb263524d602d8fa9096209ac13a9331245649dc49a92ff00f221226c8c05b1f5253a43c992dd09824c6a49ac05b1f5212ec81c42ab80b63ea449a933105564764135827724564aac9e089838376451a155c05b1f523bc437d824f049a10844c19147208648ac138826f255649dc1558d90a08701d48ab4d919306451c0d88ef106aa100c225839507bd260e02d8fa9038206d4955835f21d924d602d8fa9005624d497f8983212e014c080808b10aa214c42f88652662016c7d48101014e014c6c891d904d648ac03c93db059640b60768545213d364602d8fa900563bc437d824d051e032c2838b9525ba144498d879324ee09bc915807922ad2e56266848e9307016c7d4802b2662260c5ca927726364eb408c922b04d6015c13891d901164aac37d8855049e4e141b0933d0e2e1caca7484d725ba524c9954d878e4a098249ac05b1f520e4c98d8935212e4cc45cac9830f2649da4c1c05b1f523bc41378275245647640389156926b00ac080835887271c2c02c802b0a820464030942c86b3014c1ac405d80b63ea402e91d904d648ac13a9277266209dc95593ad212e4f0482142e180b606ec7d4405d80b63ea41c992ab00ba48ac13782e08727016c7d4827905c349dc99882b322b9017699c8ef100ba49dc4c19331239e4c6a02ec05d05660934a3686cb0d9a0d5449a82e1002a097c14683930805260e02d8fa91de2049499886fb22ae4f04127805100f201c48a3835f25fe425c87684bb005a06d41acc00700c3506c045405b80c2364402d405d86b2260a02dc05b007601848c192ab03d60284a428067172a451a02dcd87228e01848c192ab03d6016c98d84e9014604c45ca405ba05a15440309183255607ac02d804109c6508a02dd02d24ee409c08f8d87228e4b7423180350a2247848b39097014e016c9a0806d00d64bfc91584b30a8601729a0cd87228e409c0309183255607ac816927710e20284876803f029247641188297107a2174065516780c2460c95581eb1b0e451c816806710e20284876803f0366459c8ec51e19b2201826c3c0611b2201848169277290a00fc6c391d8a3074cc481692771de209cc13691d9230648aa8e9c0670252078404e51cf8f1e4d028e4c77726814716276803f290946fe4948944a35f1c1412751ab8e32520a030c0612661468e3298600a33310849b4406182ce01828c3c0d70a6943ce0bb934a837f06740aa4061a66243cc97f81bf23b201849959187096a12e496e931b0af24d6a8c3cef1037e47648c1922b007e1bec12790f300c240b493b9199212e019c09480a1230e409c87992ff037e4764995835f03be43b48a3860303fa175463f51999de206fc8ec9183245600fc879902d24ee080c13691472556464603481df0141460e01f806b22ad457637d824ca1e74574879931aa2bb4bfc8c18061011e06fc8ec803f205a49dc778855109de455c37d922b049e45748c3c26d255545768c192dd00c2026425881bf23b24cac22e835f267a43b405d85a30de2)) (q (ReplayFast.packedGroup 6 0x161c30785e2aacb19fc9ae5557925216a2aa3c1870bc554e612c9450aa0b1f7c3f1874b0e861b9aa7dc09302894d762c085c0972f10dc5cb497992f21fda6afc7b92aad241e1928745906e0292222c325074f10ec22a438faa0a542c1c7844517da53cc635820916e254e430486350c76357c6ae85870cee0e9c6b184250d061d1448389250d3220ac35d8811101e15442bb87370f6635646ad85a909fa551a3a2ca951522245c9ae8d410d06109434c882b087e204441188250e8a53ea1d3c63b1aba19dc31a8d5f0b0e18243fe87b729b226144c58699122e24a49ae85a91a82055c0b2843f1a3a108419a836f06d61c143e687a71046209c1d383a90d660d440f0819f28c2050aa9ccc6b041255d45b8536981a655ea9acc2830632110417e4445871e542c105940929e611149ac9369189e1ee4a9c5369841653cc9ac87b326d231f43db9539aad2320a9b4c20b07961084a79817706de0cb419a956aa6b31ecc31d8c7d0f761edc6278c8308421a0cab24445842a082c592950b29e650242179369189e1084abb86090c6a18ec63f8c7d26b2111422385812a72320c33a88031316212c3f987d70fb6317c34c882f28de1aea9acc4212a72320c9ac867510062644472957f87961122abdc0cf004d4da610a820b2a1653cca0493692af555f6426854caaf7550c59255798cba14da9b4c33f042a082c592950b29e650241c785972aee182431a8c7f0d26161c1e19369084a320c3e895790ff619d4a8192b118f226144c586b30d5e035c46a892909f616942398532a6d30f0c31a8c7f0b0e1a4c2cb833f064e54e43e89579248231e418580d70ea24da461f52ab865e4aaaabcc673078618242cb833f19061f443fd92b12a061acc4c2898b253e235449485098a121692abbc21504162c94a859575aa6a53caab9c6ff074155c6469898eaad755ac62f556fa6c6200aaaac34f2a832144497438faa160e3ca79549d865e0f8e3de9526871f542ca049555042a082c1c7954107620cbc6278421164a0f8ca9c8c832a6a182431a863b18fe31f43ed87b70cea1fcca4e8802aad70854105956b164955b6224935310095506aaa838f07625504105956baa6a4aae21986090c6a18ec63f8c7d0d26065c3ed8587255555a6341955eaacf080c2a65541aa825552ab1c6610a6d558627e8516aaab542cab095632aaa53caab1c421084a34743dc8d62aaab542cab0950517da555463582092ac62dc2aaac63b1aba1edcaaa5563aa165584a828bed071e558c3d9837707b255746b195659056203aaaed5630f661edc6ae81770b92196caae55638cfe1a0c6ae87b71ac55586a85950517da0e3ca79956118d6559cab286832ac5559e1d886090c6a4d746af89170fb625e43fa5565aabe558e9a78d62aac331ac4c2891726ba0824a9a8b70a6bb182431a863b1abe357434981970fb64d72aafc69910561ae2aaec5810d6d556e0ab818703dd55662129538aaaf0cbca935555aa72358aa93c4132a4d554e2198693032e1f6c1028389118a21f2a9cc6832a715546381848eaa9f1c7c12f54ad8d3252b2aa6c76908820be4aa2c07105f90e3ea859545071e2dc41048c6aaa8b0e3caa0c20b2a670854592438f864e0e3aa7dc71b03093e8e41586bc871f542ca79838f29f654cc2128d63084234743dc8c6b080a4d3c4c588b92a6e358c68e87b90cfa0ec43e88d5d02ca55041a9927121d609d40f28fa2aa671094210820b2a65550ea9b8c7caa7b1a642bb86b6871f542ca7983b1281254f432c86690cfe1a0caa1820b085e4d6462f8c7d19060f4c62787d10f7a200c4c5899111722394224830b187e0a0c21e8403065a0e3c1a682f904ce489c3bb9232aa8735046358d5d1ac60f4c68e87bd0b02550aaa0c41907621604aa086bd0f06200c4c5898f1172213c1a98201047a539aa9ed50b29e65024a9e8d4107a6551468e554b8b1e0552aa4c26b23d9551e0fe851aaa8b31ac2c095391ac61ee433e9543a87e550620886090c6a18ec0f58d5f1aba05140b28587016e16a4100953f90ee24baa9ec20b18be0f4ca9c9532aa771fe422488e512fd54e641a9508aa6754cca9bc63b2a6b1604a1f55339906313c3dc83b118fa540c4c5884b0b0250fc30487f8a9e753cc6358219190154c6436898511cd54be1c2820305ad54b634a80eb040954ae380824eaa5318d49f6843b0d32208c38d93bcaa4f0d3c45c898b100554964189523883a0c9422d49899312533610b8b87841a2c924c4c989170d0c5e20e8317299954862c585fe9b2b36541068c82aa3f1eec3f9551d841a19bc4738c4e9a9f353c1068c5eaa3709541c355198b021af2a8bc6970c6a1ae2a8ac08d01f9544e27e854c85bb0e1410182dcaa231edc3dc8d2caa1f1074a6f550d80ce03f2463c8a7118d542e20e832510d554263a78810aa0f263c49686a4aa0b06c4a7d94ff28120c8c43554998282051415f80672931540e33a88e6aa030d8c3e854ff840e083c59254fb883a5026a04820b040e2fb2a79c20d04163582a78c721094d4ece34a8197092e4ecc10254ef930e239aa76c37307fa0b02a75c3f90581539e05b82c2a9bf10ec419845aa9bb19d43db8802a9b31edc9a754d388761162a67c9290b49533621c845aa993125c2f354c3865e21b2a53c697294d52fe2078673018a52d60b28200a967) (q (ReplayFast.packedGroup 6 0x379c28a8eacaa23081c4e754ad880207e41fd81fb05ee28fca798027149a52b452354f394a2292ca56c0eb1c0614546e94d8b87ea1004162910503f207ec9e58d8b295350242729423a846099c13a8dbaa84739341378db8a813397c1338e789b170fd420082c503f607e423580270da644143328659091e14dc6c582670ef239e26c5c1fb03f211ac01389f9279639346c5937b0aee083452a4d8b83f607e4235802727960fec6c58df9059e28fa9fdc13126f54dde1fa8401058a44140fc81fb1cf64ddc013823527f54dde1fa8401058a441473d937727f7099c73053778da20932955c13101e5441633281f90cb207ec11b802708d61b4429c91051bda4aac1268e60a55711ac75982971496144476887791dc5441632c866508d614e4882829914964aac6f586590cca11ac29c829914964aac6f1850f0ef2379a955c46b0a2a144c756846b1d771df475d51058da211ac882829b149614541268e56a20b09346ec4a3f83f207ec51f8a3d004d41ae14c8dd8a06315fc9bd4fbb8d0e108c9fd4f3386c2092a792c76727753c463a087490dcd363e37f86fd0b891cce39986669b1708e411b82f69abb162c31785c686d30da417d4d5b85120bf26acc46b08de14c26a7c66d2aed35363a3873f0dcd34ce3e087c70dcd34be36b86cb0fa50f9627c84f10e2e4e7a154c84d126d0a8e15483e5054534b610b8d17841a2c8a65fd2c31f2612dc97348b3843227ba308c5870c2216a21c7c8b3071e5022656c679284656021c7c8b3071e53ca586c409060e345a4c4d37706a50bfe2bc853485f71c1412840bd8d36208a031c2ff07f20bea01ac0630eb600d405e8f32929719b4a83894a871f22cc1c78b0d041632fc4c486690d0235643418d630cfe357439c87fb018a10546568985131a263c486884f040214746ad4d1d860a345e14082a48a3b1a5427e88d50b3214724c4d35d131132b633e84151312082c4018cad11ce557468e4cad841618eca6c8d5c961b22cc1c78b0c98fb161c46a4c7b905e317e3b48b7e987f20bc35c4b898fca566a5c2c0e304092dc68dc82f8961b2c345ac8b7097070f0ca8f4b7f888220925b8cb0d18d6320c615840916e231ac21783cb132223944c5884b0d3231ac6418c2b081254d4224863b0c6a0c1c63e8c7f187e55d43b487d727c52dc6a6e954296d31a0c34c946496b31a0c9ae4b4b865e039caa94b3b8d2e18d435b4b0d931254cc63549898412082c5b848b3871e22cc4c48b85080a107c20d883b161a0ec41ea844f16962e245ac8b830f721af42ba8c5f04122cec5b48c7b16fd317e6158c5f18f231ee11f832f2b2a56025c1cb5917120ec431d8d4f04122cecac88b8296b3313c1048b5896970ec42c086bd0c7618d40f481eb03c61f440a1814501c651b46568b4b1a5a34cc6978d170f6e065c8828f2504ea44425a5c6350c7608fc63d8b4b1a9d31ee3dc87bb1b1d2d2e88290b302ca35340cb8d8a961b0e3c4598b85131251fc20d8b0d10760f1ca568b4a961b313c1048b0c96972e1420f841b0fa20e3c459898928fe0ca45c4951116960c7c63d80f901d641aa6c2d241291245aa5c2c8b3071e26245c28ccd887620ccad14cbb8876568a5c2c38f116626245c2832929bd32b665d8cad199a0cbcaa949e18d0627826a7d2ab18bd2e16459838f131220ec9d59583087621ac9f686992a52564422c8b4b0f021aec5c480dd18f603e435e867f2a2203ac31a94a903c61f447888fbb206204545c24b4b863e30fc1048b4a977f228c16b4b4b86520c7c5a54b0d86522d624c4cb0d06522622586cb0d1f6221ac202841b1b2a2efc6a78d3187aa53f25dfcd310f721fec4c48433076e0cbca8e8c81047e19f41a688b5117221b44c582812b02201c5df8d850e6e1da42bc88310f39547619783b70f72569ca8e55ab8e46097aad4c66f11cd569e11f95949f63107c21d8fb092bf0a04184895eaabf164c0aa4b8384122e0c5ac887716fd54a6419841f0d06203caaf952926e3107c41c93aa97132e241048c8298f74dc463d55a5883e2042ad1c41b07ae1162ad0c07104b9567e8a0820321215676aab898aab37068c1d454ad8c7652b2a4fc6990d714dce45c834c99ff10ec667c82d08b1301634d93ea97f7103c11f83c706a52f6621c831d08a92efe67f820d187d2ebe380824c961b333c1068c2a85b70b6ca4f854c90ef1054a5f87bd10ee2644ac049e1907220424eec30308b522ce1c78baf161a16041948bd9040e2efc4ee89e1082a2524ac8886b0b8230145fd841b0cd219fc39c88b32a222ffc4039373297d2f6641d8b0d0b021af41948c2b142e284c4a493ed2b2221ac2e08c830ed231e4202841b0cd219fc3fd8c3f0e7222cca888645086a0a0440393a9130a530c5ec559992f64d3a1b3c83306cd54be0759552a9ff21b444b82a097d31c041254baf97d22ebc1068c0297d3081c1098c80961b53fc5d7820916192f665f4820718bd229e12a88a691672f641038c4e914f10cc46788b3118a229ca97559784aa0b5a1a0c341040156569bb834cab270ca443555918aea1a042e0558f9076529e33f94a6ab1b0fa41a6558b865e0edc1a65589913e213c10055878cd6187435255858e9a117aac1c439063e116aac0c7390cf2201aabdc67912950a461f48291069955de27e851aaaeb183c3db87f2aad7) (ReplayFast.packedGroup 6 0x14dc6e28513023e33726dcc7a307ea100416289fd00ba22c414d86650cb236e423985150a7230b41fa83fb041a082c66b8cc10d66116a6dcc3f508020b144fe805d0f4632c4458829b1b7237040258db5023607f46f88b1a9c331de46e44df1847a04eca9982f5284532c6458829b008200f46588db91c42046c0fe8b1b01262e941338273036639c474d8eb1278238e2658c6590cca010429c803d007e0a6c28a95751c3232c4712811f167a025466482670966386c711871f1e4a0982658c7791c5122c633286591b62010401f803d0a7241ac6f5871311621de4a8e8cb109da520a658cdd51bc619643318de9148b171c2ce8cd2916337546ec8de307ea19641ff86631be20dcc2e68cb08f471e8c02e87d51bd61c4c6f589fd0022004c1fa8401058a0fec137827504f237746ec88b104c21bec52247d5aa660bd41378ddc8f4701744fe83f508020b143d18e5b268a1f54705953305ea52b61378e788fab1f54758804d28fb09d472f47d5822e12dc3ea53459d86045c33286590e3a4eec25884cb0a724d14818829b1c0614542bf8b3ca68b045c3ea8eb09cb71e8c72d85131d9d396e33286590a6e045c14d807d07ea10041628cdd828a2cf23d1c2750f4523363db8cd88f471e8c02e88cd053627f41fa8401058a19940fc86590cc607ec9e580490df614e413c8cdd1e6617341378e711c3639fc28a8dcf8b46334a66ec26f1cdd1e8e13c87a2919b1ddc73447a380ba1c4c08b829b13fa004400983f508020b141fd835104c2233437d87a3148b1b7423e47d58a2a1f52466c35100fa1de41fa8401058a199432c8537027e00042898b3c8f470d44389801303f207ec9e586fb28561cf46ff8e9b0a2a23343ea473d87fe198c171947c80bb27f4008801307ea100416286650cbe0fec32c83ff0cc64d1439e82f919ba09d413c88b100ba398c77287a31d4922c61ff86631bb237ac6f087a38df61c6417194ac80bb196433289fd0cbe198c9a2840107f61cf417c8cdd04ea09e402e853905fa00a4008801307ea0b1414d81170f46291445885152a3a219475548b18536197c3318b3d1162395c74d8eab0df623ac171939d111a1802458c29b185a396c4b488b129e5291672f8eb100921454aba8e288f471e8c75886ed1cb6145425b8967277e503a3d1c70b08ca0a6c39687191b9e394c74d86fb0dda396c28a86e712c629143d1883e9b9f1c641ff866327820b8c6e786fb295b1b9ca3ecf330f61373e32f84950cc6181c72b8e311cce14542ee8cd480bb004400983ff0cc601340258dd91cbe394c70c87190df20b8c6f986e70f62520c02e84b109ba39641c9800099bb10041fd873d05f2196432f86650cc64d144fe801100260fd416283ff28fa52b46d8829b2b4e11cc6dc82731b9236fc38c86f927820b8c3738db71b9e1ec4a41805d09ba13846e185ff1b8a17742a08cdcab4f52b46d8829b07ea100416289fd07f61cf417e947d0cca19640fd85391b82396c28a8969185a22c407a94f3859603fc1058314a95b0fd420082c513fa0fec39e82fd0cca1964020803f0a7241aca568093026254746168207178152b60fd840107f61cf407a82fc9963168c1a48cb0a8fb199432c8def1b9a0a6c020803d0a723ad471685152ae936e6a3e804d008236e2a3ecdc1007e395a9bbc39928f937ce0fc81b1039a06d47298e310732069239ed3770e7a37cc95553b180963862955d42304c21c6472f4df38e7a4ddca11827504c21c646e4473da6ee1cf46ec82672959329e0fd92aa8e7b196433289fd008214e41fa8401058a4ddca79906b00821cf472b8515194e0b449d88e4c8e7b0104133873d0a2a37ca39ec2670dde00f43968029194e30b439e830d12d22cf41728093276209045e0815f1c3553ce731826729e5566e07e8e0eaaeb07f461654f39cfa4f6c77253778cb219940fd81f9279614e44fe803f07ea100416293771b6209bca56cddd04c21c646f5537783f60a6c9bb8515194e4ec407e9542a763197c1fd93b104c14dde6e0826f1be739c413087191d61362e2fa83a893fb0fd420082c5220a362c1fa8401058a07e41fd81fb295a4ddc835951f29e60bf417c8237004e11acaba951d13fa37ac3c78df293fb27f406089a50b02083452b5575a0d627f42358ded1cc23acc0608511134a3b44098955d84ea372aa79d06b03f207ec51f94f31dda0b4473d8237004e1b6413054f3947e07ec07e81f903f6550c11b802708d653ca835d55d20d637b29bbd4ad1b160fd420082c50cca07e41fd865903f614e42358027046e0be4a999543147e55749bb8decaabb0a5c14d8e60aa87550c16982cf1cf9550e332865f0cb2198c6fd82d11c1d54ce0fd80fca95b362c1fa8401058a19940fc83fb0cb207ec7488ddf1d263944a99829d0a7211ac013823705f239b451f82d501fa37f26c5c3f508020b1433286591b163a446ef94ad2a6614dc3bc8e8eaa67394414e81f903f6547c28985151d163a1c2358027046e1b4c736848f09be09ac6de54ad87ea10041629104a6ef37746e98dd9059e0a6451f510583f207eca994d8ba6ee0fd420082c503f207ec6c58299053654cc6ec4d8ba6ee0fd420082c5220a19940fc865903f6362c29c94ad2a3e54749fd94232a67093411a86d1004d547e0fc81fb148e292c013551daa3a144c2878de2aa3b))))) (q (q (q (ReplayFast.packedGroup 6 0x397c11a93cb0a6613cc7588c79156e2aec05c8027009238a40ae8855011609bc13c81b1036a39e475d8ea082bb4e142fd815d08f507fe6f58dc91d9e3b0c08b819900b212ec015866503f219640fd82751cbe08d49e5853309e63ac463c8cc91576009c02482431c5234a40af81650116507c23d419983f207ec2888e5b1d6102ae02781f903f637046e48e5b009e01746e08ecf1b92045c0fd81f908da2f0411b802700521c9475884c104ea397c0248e29015639040cc83770295066602a8149036a022c429886f212d02ae4758f24815301540a481b5011621544298857270a217c43788ad281e11ec06580cd03320c5436186c50b4216640b280ab015207fc349842f06660bba6e0c0050dea2f0402e865f0cc64f1c6e088eb111a0b8c30083e512ed3706027800519c21e0c13c8ea899c30014659c7831ba12f065e08dbb00ba37146d88e19000a1bd40278665080207e41fd86590cc607ec13694231b7e4f2c93b888d0a6637046da85c71b8e14442ce876f05f237341688d009783001470c86f500ba013c33281f90cb2198c0fd811704de09e4a118ddd1cea39bc9e59277111a14cc73885c71c3639dc288859d028a2e324bac76f1bdd13460da8e44820b39d47388e4d0a220a5c664405d809e01746e48105080233841fd84d117820bf41378d871cf11346027865f0cc613441378279196639e4750872511d625d2082c05d1b92013c670840103f20fec0fd8ec3020a0bf472d8ec31b923ac425b9031071d40e617188269e4b09e47504ebba6ee3902082c05d1b9233847728deb009e3aec75884b7020a54cc7054ebb809e07e40fd8e5ba79651f270ccdc9295a013a6e7c02b0062378a6dcccc7041a30a26c1c27504f2394a670c77300093376017802b1bb10da60248368996709bc13c8e7905c63a82658c0c516652f0620083fb03f603f49dc83748c0b1b743aa4117824a045c6f34105814e04142a38604967b016424f4aab83f201240be404f809e3a3a522c9cd0416276a4f5c60903f2196433181fb1d0e27f470e85c70b3a06e44f589e7004d27f60fc86590cc605f4a51817a92eb18049cf4061929a06d4030497384860afa466c525091d22c600288858cbe0fec3c1876f1049218e1058aaa8e7b07e40fd94c68c431bd432c86631b0634a42e687c92906128e36a875480bb1e14002404f800a1e0c74c400588020fd416289fd00ba3a446ef80051d0e01340208e511b7a013c1358e8f1cda031e37c84e12071013e0208dbd0096387474681cf009a394414e865f0cc609dc135804f1d1e3a1473682e327821c6474b86011c6a21a42eb8c33178e33840b283d31965013e0208dbd009a394402586590cc612142e4826b1d1e46ac736400580ba377c74889fd00520fd420082c50cca196433184730dda145429c804f053a394401f80491b7a38740028e8d0b8e130c0e791590b3a30244798c871b06216c05f808b00b2015c02a8e891cda38d49ce84a3034621a2002c0491c3a00fc6de84730052196433180c70c42503c47688f310c2216c12587051d2a17342d18d35190e02fc0af80048c4312c425b86211d1d031e01f8dbd048e031c25b8e8f111a3a22063c0491c3a00fc6de8029281e23b4479886110b6031c08a8005811600148ad40c78092387401f81c71b79013e32c866508e614e402e8ddf1d22145437689fd00520fd420082c5009e00fc0248dbd1c3a031c39e8e85039a09c47478e6d0e32218c664940f11e6216c44284d709ce3a2474580590232022a442ce1d08e619643318a451d19218e25894828e7b031c23ec7051e65031e70e84730cb2198c74a85cd1b9d013e32c866508e614e402e8ddf1d2214544fe802907ea10041628e51018e36f4027873d08fa05e41b18cd31026233474a473d9b7a394413b8e848c432124744447d8a2a1bb423e81b103d2076c7468e350986015408a94e3281d11f628a8bc102fe02241358cc91cda25cc71a818d038633543178e8c818f30b401e81fd1c3901764fe83f508020b14332865900ba37b431085391d6611f46e5803f20d61cf4063809502b63b4442ec4eb1dc5056e08f85111679031e76280c71c1a4fec768851109663322063cec5007e39843798231007a38ac2318029014e041402f81fd1636031c049885d10c62e9441e888502b6090239ec05d07ea100416289fd0c423acc23e8dcb007e41ac32c86650a7237b439e88b11c1a04148c2809509aa2cf42888ed0916307ec97f809501e91cf602e89fd08fa372c01f8e6108020fec1338e7b1dc61c6413084db12ea0bf223ec05d07ea100416289fd0022004c77182751cc21bec332840107f609bc13c8e7b1d461c64130873d0dce1cd41a8847c8f471e3c2784621809a0104aae8e6080bb27f41fa8401058a199432c805d0f4622c414d8cb119ba010401e85390c4202546dc8e191d5a547408f8b3c9c3313ac7584db98536145459e9575020a047c6fa93fb1c49188632c8041007a199429c88b10536188428a95751c4e36e48c28e228c43198c32c8041007a171c14d8eaf1d763ab4a8e811f1992334c59e862101262f0266ec3f508020b144fe805d0f4622c470c8cdc9be3029c08280ca9b73199432c8473096a14e46644cdd85360fd420082c50cca196466e4cb187ea100416289fd00ba1e8c458829b0cca19646588db919bb) (ReplayFast.packedGroup 6 0x1b043618297199202540ad46c3823e39348de8df90e22150c05382cf115d1b060fc81fb004e547c3608aca8c430fec20082f70ace07e40fd8041004e134431046c1852e150c6fc4621a952298a2b3c1f903f612cc2d08041004e159c3b79543147a29a414b90448b43395c7018e71052e150c1678ca88b3312cc758456787ea0ffc25884b92ae6397c76e85b70b720a5c7738e2906e60d2452043339bba099c6ec4315862a066620080b9000a013c1fd953303320be218ac40101720014332865908d614cc055804f07f60bdc18a833309a3550c0ccc76f281102e6055805d009e0014332840103f20fec32c81fb046a4f2c01f8533004e02e40cc82f7062a0cccaa1876f1cf20b3c705433394ce29ac28885431c050c566ee8dd305eb150c1678a6a833302ac0fd81f92796199432c8533046a017401f80270172013c00281991bc612cc9bd838f01320bd42768dea85eb197c32c8de90d6e1a8c0ffc9f3040e28d20ccc1fb03f208d401f80270e7a4f2c38081991ce200fc32c866303fe117475b824f06be38842e681fd1452167c7588eaf05df13b439541ff84da3a6a0ccc11f0a2212cc4db8a1d1576026408bc20713c902e6236805d07ea0fec6f28eab0a2228740fe82070416388c4f28a9903ca1152055ce751bce017402781f90cb2198c0fd826704da3b3c0008e9f046a4f2c01f927708ba009c7568e251daa17342d181fd145102a6a8889f880c31dc476c405d809e10041fd81fb00ba02ac0548dc51d7e045c1778ed300c20be473a80fd05a204fc7038547169d018602e80a91b8a02ac75f8333009e045c0cc805903f207ec13a827900023a7c9e5927727820b8c7568e251c7a3b5c25b806081530bd419980a9009e01740558199000a0c540ff84d10a22379405c815889a33aac2a0876f1d6907fe17a8333062a013c02e80ab0332001433281f90cbe196433181fb27961dbc0ff854104ea398a0acc1591bc90cce0fc81fb19ba4f2c6e7431585ea02ac18a8de50976013c02e8117000a0664199870b12e90cce02c942d04de09d413c88ff1bba37646f0885b24ee4f040458dd5036a375a18ac2f50152013c02e80ab0332001428883331d5612ec3b7826f04ea09e47388e571d3649dc9e0831486670bd4027805d01560664002840103f20fd40fd93cb057e07ec0fc93cb0cca197c32c866303fe1e0c0fd81f9279612ec19982971cd10cce0fd81f9279611ac32f8659149a332c01384e1090a1ad466d827519be187472e40a981520bd602780ab00ba33840cc42ef809e001402e80ab0ede0662054c04f015619940fc865f0cb2198c0fd80a90976130475593cb03ff09d4a5b40a9809e017408b8005015606640fc81fb0152379402c82751bb24f2c6e78de30ede22440acc5411bdd02e62a187d51ba502a60278275017200ac027805d022e02ac0cc8665080207e41fa865f0cb2198c0fd80a9057e52dc02c82792846360c177823727820b8c47f8e310c0e399c42d85dd0116294c66a8df3004e4ec4a0540a98172013c02e8117015606640ac81fb03f24f2c7558dad005609bc13c8e731d3a1c641308869278249dc16583771c7602a4711415980ba07ec0fc93cb017200ac02781170156066402c81ff11ee23e447f938510be248442d8df1019a022c137827903620ccc2a082f508f6165c0b08aab02b10bd675a82f51c0505660ac8e1b06a237d2199c21f0ac907fe02e80b9009e045c0558199000a09e40ff42f586a239c20ffc05903f607e49e5802b03fe0bd419984d127c250b4a6d8e7089a315042a1876f0cca100432f83fb0cb2198c0fd82f92b350cce93b805903f607e49e5802b0e32098443493c105960ddc3b7831512d615040ac8e451b5e02a218aceb51c4238e40da839285eb49dc02c81fb03f24f2c479885b011609bc18a93c105c60bd471c894d1d710c560d881f91c3606d40e78e331cee25c40d38e810ba21c3459e42f580b223cc42d808b278222442a0876f09a205620ffc05903f607e49e5802b1d3609bc73781ff10aa247c04582f511da21846f88dff06a23a942a0856685eb06c40fd81f927963a6ca07847b0d82165c59e8aab0ba2387c0d381b51c6d07fe9c2885f281e37c43608dff285a0d442a08ea4817300ac027805d022e001405581990dea0a3c14b80b910aa214c42b9385281a24840ff82ef0ede07ec0fc93cb220a012417a85670a823a747558e231e664b7476442f59d6a056475292dd1e663bd2177c6650cbe196433194b71ca60164a1193c105c638c44a68e6683ff09e402740b9809e017405581990172016402b80551ce638ec9e082791d3902e602782970056017408b80ab0332022c1378279017239cc72c8e9d278249dc71d81b51c4502e6027830f060a09e414b805d022e02ac0cc800503f207ec23281ff0ace2474a06942d0e1602e49e5876f1cc507fe232804f061e0c1413c826f052e07e40fd85410a8602e49e58e4d1cc64aac17a8df88173013c14b805d0156066400286650cb214cc3b78eb5017205667318ea524ee38b205cc28f005610041fa83fb036a07fc27880b9188231b43c1876f08ae0be49e08e44817306c40fc80b902c2056423d88e9107a2b44317876f034e39120ffc15718f205840af8620833319940fc865903f637ac6e48ecf1d8600ac08b84bb08ca01640cc81ff052e)) (q (ReplayFast.packedGroup 6 0xfd403e8cc9000e013c162813f00f22cf47624007999200ac0298107014e15443328659016e14dc0c48ea303263bb42a28007270a217c0e08ee3108e3acc231851109822b24a0780c901961bc40ae828f1dde0da4715484783f207ec9ad93cb0962133427080751d8a3b7c72181c306b1070613b8e60832706247518cc90056041c05380b7172a0ba4029946112e201d47628e4308ca150c0e0808b10aa214ca068192831333240158107014e02dc665818905d2211c4b884651d890626664802b020e029c7768ee30b963b1423281888b974f0438c865f0cc601e417193bb273e135c30041898a8a014c76284bb06b2172c165896d00b606247218075073209720c4c65f0cc6061c2ee81890c0e2b842fd484780a6197c3318b950e3e0ba49e7897112da390c3038ec500b6150c4a685dd11fe2b8442d88470312022a665c05311ee001c7768b950e3e0ba49e7897112da390c762894d00b5001e47b886700a6151407682cb12e23b1425d8006972b154433286590a6e12ec2608ec51dc63acc37c8b9500161dec0024cc99cf601f408380e3016e154420083fb1dc609bc7488cc919961dec180813d169d332e16a8cb299931514659c77b1dd932a631f8635094d329e39e93ba98f32f04637821117652f06105820717e12cf62a188ec95cb0a7455b4ad1801603f255dd397281d2ade6608aab841630b2536c1fb112301c407e46c58d8a1e2c3c38eea8fab081c59746c58faa22443624a6b8cfa106440246c588020fec027807105f2019c362814501f11b16027807100ce1b143c2886e94cf15fc07c47d58faa1e143c48eea916710041fd82fd2a8622cc77b85471d95299605c806d014607ac08f491f8222247a531c8ad14a715142a18ec694a32a6c10c8ae4916733d410c8d0a845707e40fd838f012a026401388b3141a27241158a30916722cc4bac20713ad22ce10e88b292e301e46c348cd913a23823eac7d5112223324b5c5451bdd247e47685451ded23b65948b3f018a2e2a458c8b111da04040838dc491db36c40868de6919b1e2c45748b19b66374c08c8e06915f0fec32f8824915b199432f86590cc6381c70785411c091f56448865f08020fec17e87d512da209a3eac40111220fec17e86c3115a1b1409f87d51bfa3a2c7498e6d0a8a0b545a747d584de550c6fd8e7d0faa39d2456c6c3009e197c32c88ad011a07ac45748ad8282197c45686c30cb222be35b8198915b100444883fb05fa1b0c0a0942f1d1e550c5a48211160d22463ba8773112205043b887730eea1b0c32f86590d7606660cc820b04322cba448c7750ede013c03880670d8a21be73c826f1d1d21860758b3e907b39ec1388ea28d8b013c005840107ea1b146d980711b922184162883d1b7921866598dc8801300240b4483da2ba508a3eac545169d1b160718db11b7a1b0c027800b08020fec09d86c500ea36ec17b82cf163a508c13681fd1b9236fc8218db48d8b080c6db46c3809e1b0c6ef8115020636f40338dfc8d87048408d810f1b62019c6e946c1933e082c4d845a19672082c58d41999a5a2dea0adc38f023f3ac408f8ec282b31b44369802681731bfc02084df119901766f18e9b03fa0d7c710404f80ba013c2b380b8809f22c40278235046e502205cc061000a1dcc05c411f896a3b7205cc8b100ba013c00280b902b222c4772804f08020fec17e8e0b05a6047a0acc06127f6017208fc8b11dca37ac030805d009e10041fa8ca71b0e09847058ec30e7a151c01f82bf1cbe0a5c65440b99dca3ac420081f907f6196433181fb1cf20be4168940904da1c0401f824f1d42009c22e835f1dce173471485a314d902ae2cb816115563892030c0ab0172018400240ab800a02ac332865900ba08dc2b3853301721dbc1a8804f02b2047c20081f907ea07ec758851102b611b4013803f007a0afc72f8e29052e55d20adce0b0ace3ac40fc81fb1d8612cc2a18acf1b022e2c04a802682b302e4002876f1bd502e605c8ecf00ba02ac11b8567000a07e40fd815b0e0200fc127873d004e21a423693490332168428881590c41168623685a10c43288c268c20b153d066633286590a6628741058a9882b7013c02e80ab017206643328659046e159c299800508020fd415f84d10c421c946f58eb102b602549dd46218cca1964299862119a23ac42888dea8c4305642d0851102b6025466484b31d85168675585411d6913460fc81fb004e547c36886df0eaa29443cf8555106a295a0ccc28f03320cce01f9104833337ac14b8e5e820b026439540b988020fec055871900ba098417e80050cb208dc0fc865f03f603d405c8095013213b401386b70332041418a821d14890c56082820d155d06661fa83fb0f06116a082ca350432284205cc0ab0e32001437a872a8157066405c804f000a1344027831507f6100417b80ab07ea02e415f805d020a1b6c51e89ff052e031472c8a652366502a082c04f015602e402e8567020a12c4a0486650cbe196433188490665159e0fc81fb08d601040134105809e0c5420080ab07ea02e415f805d0cca197c32c86630a66502408284db06670ccc7394105a812199432f86590cc62124082833384ce52da18ac0b90666013a055c0b9009e0ccc1fd840103320bdc332831507ea02e415f80ab00ba013c00286590ace188429985a10a22) (q (ReplayFast.packedGroup 6 0x1bdc3d38eed0f9a20544084349818e01f408380cd0c1213d40028e6104d609dc73d93c11d45041e0838005818e001c76880051d8a134c7714005818e001c768800505d33b7c2738ee2800b001c76882e90016011400280c7007e125406686090f2613d2174c2e9239e031c77180071da2139c76f82e9019a198c32c85c70df60fd412783611d461fb477887a70f9a1e3c40842e9800e3b440638ee309d6372c2698ec500b20334759803109ce3b7c25881fb1dde532c479885b05d238ac0e7808b01fe1e4c2b880db0d850ba606380071da2139c76f8eef24ee1fbc75142e78e0a451a066c0c7000e3b4426e8ee2818f001c76880cd00160b9c75980c71cf60d2470680671b963b8c1b482e88693031c73d838f05ce3acc066800b000e3b4420083f507f60ffc07182031c8601a403b8dcb1d8a12f47718edf12b2223ca528e2b1dde0da473082c706e60d243c98e9105ee0b3c8358ca286d3256420083f5099e42c2063c38f05ce3acc066807900d63b146e584bd1dc6031c76f42e7871e0b9c6e584b709863b8c7628edf06d2033400d800b05ea39ec174c26b1cc10b9e066800b000e3b4420083f500d601b473d8ec5096a3b8c76f82e722ba0ba4267c79305890ba60038ed1026e2234a178e9104da3a8a173ce7b1cc2001c768879304ce3a42066c0cd1dc5075e59a80c516b5070625b942c819b001c7688793000e3b440668dcb110e3b1402789591d66062625b838e819b03243c98004819304dc03dc03b013d001e06482e7000e0e3c2728ee2800f033470680071d8a150c06482e700f639841fa83ff09723b8c76f948b111e3bbc1b98e2b069229e4101856700d2390a003c2e7000e37b402380c9099e01b465340c99b96062406480cd1c1a372c029810d00f6398401782e71d8a150c25d81c11d460ba4a16826b11fe39ec771885b0e324f3c37c81d70116390c0e18ede85d31c2c388870d1dda39ec77882e912d907060e08dca8193033403d80071bda154420083f50582050c06442f583f207ec11b8079004d0b9e03d8e61000e37b42a8866508020fd432c853105ea0b0474880c905ce557217ac2f51dc5070603d81c085eb1e4477942e788020fd40fd803b026a0b0406f418980f6041e730826b04ee39ec77185cb1d4503360038ded019a3a44095807b1cc24dec0338dcb00e2041a066c07b1cc2001c6f6855108020fd418182c1019204a4aae40c98cca19640fd80dd01b2011c298407b800e37b42a8866503f219640fd8045019239ec03d93cb0a6250ec06f82b31d220334094883c819b001c6f681fb008a154432c866503f201ec9e5853101be0acc7488235004e11b476280c91cf610041fd8e0d05ee0bd203dc0071bda01140c4870700f6390c42390ab1d2101ee0668ec505ce032473d80071bda10041fd81870e62383403d8543111a3a4417b811309a22e72446c04503f60acc09a80d88e63001c6f6804503f62234748812b0e6122360338dcb019209bc73d4189800e37b402285510cca19640fd853101be0acc74888470312390a423c0c91cf601a441ec26f1b9506260038ded03f601142a886590cca14c406f82b31d2250ec07f8eb3019a3b1402882e7019239ec0c384d11c1a04a46e5883d071e13cc37d8189049d134620083fb01c6150c167807b05ee023c67e40cd80da372c0648e7b000e37b42a880cd056609bc74842e785ce372c25d84c51d8a3b8c76f83698df62232173c2e70962001c6f6804507ea0ffc0368ec5096612e47718eb31dbe1bec8ae90f7111e529412780d7285e0dba173c0071bda011411a81f903f64f2c013846d1d6612cc76240c9800e37b40228551019201c4035807900ea38346e58ec50a8603341598e911dc61bec127871905ce0da413c8ea286d31bec7218ec50cbe1964331927706c2075c7158eef0b923b7c2ff85d50b3e3672173c0071bda154406682b30cca011432c8531028650ea0c4c03124ee0d847158eef036a538c96e40cd808a199432c81fb01be42c429840c9819a07ec0fc8235000e37b402280270cca11b42a88ec51c1a150c5118659279614c406f82b30da21cf412780c910d103360038ded03f601142a886590cca07e49e5853101be0acc11a802708da3b14368873d06a2093c77688690a82288c064d34909a1001e05b80071c1a032406682e71cf503260c480c91b9615443328659016e14dc25884c126b63aca066c0c91b96015c0c480071c1a09c4771826f1d463a4493b8e2b019a01cc0378ec51c8606d41c98cb2819b062493b8e2b0df603246e5802b023207e40fd93cb1d6614440fe81c7011621549c2885f25ba0334777828f1e6505a63dc81688313062477142e780e200140c9c2e714d906260038e0d016e062473d93ad00e2013a0c4ce61019209ac6e5410784d639ea064c0071c1a02dc0fd806721fa0012003c0071b9603242a285431dda3b1438e806d2776136c77140c9800e372c08385510cca196405b853708020fd432f8663019201b40348ec51c86032c759818911da0b1c9ad84e30bfe52f476f4189811e43dc77140cb8a2212cc5c5808f1b0103260038dcb0aa2199432c80b70a6e07e40fd80cb1d66144456580c8819702dc20081f907ea07ec2b393cb143e2b2c16380c5149903265678c85004e00f40fe8e2a800f041c07185510cca196405b85370802) (ReplayFast.packedGroup 6 0x188632f86590332188427586b68e6307ec445462183f207ec7058ec31dca3b740ea854713761cf458844cf80a20fec1fa80070c41056ea6a806b046e13b4274819302b6133c41e87311c160444767483d89da07e431f8633034e0b22398c1f903f61cc4013803d012e032c27381c914c63892398c99f041a270a0adc06b09621cc42e5815b0331172e035823703f207eca2085cb0e7b025c013473189d213b431f8c7914c63b3a360c5f71b1518863c58458899f01ac1fa8bd9012a1cf4130430183b2026a15ec00700a208ae3c38ea082b31adc0ad4091856e0362028c0070122014403381591c6e080c6ff415980a2024403580670e62080c6fd826d1bf9041e38082bd0499014604883fb000e0fd422a84010cbe19641ff804f00760c0439e81590142026c2588107026e056c35d86b709da014443482610752205417e415b862a08aa0acc04f00760c041fd800707ea11540fc865f0cb207ec0ad8027046e0144267809f0192041c3c1876f0d7621245288159115a294c2a38ed2899f13b4267415b809e0fec00383f508aa11b42e586c1026e02641c7815902b6125c31045998416288a0adc65902b62cec18ac31509a3082c10c8a3482b728bc1058aa882b3001c41e8e9c81230fec00383f508aa07e40fd8069009e00ec180815900a208dc7e68567004e11b42cc81e102b6024426884ee8b3311b403481f90cbe198c0d380a1148a17f4319859882b7078404c815a8b33084c1088aae82b301a4027803b07f6001c1fa845503f2197c32c8599034e0694050809b02b24cf427584ed020e3f3435b876f18f21e0c45688b314a63a2a2ccc069009e00ec055873d07f6001c1fa845503c21cac267c1f90cbe19640fd84eb01321adc0cc8599099e172c013483d8cca197c32c86631d12013c1398301296d1cc6719826d04d238d41748e308d87397c1348e788b97082410a8a108b33085c0cc44d18a5250ea267c9bf066708245184091813e0e3c020811e800f0244003937b020f04a4097804e800f02440038333020e026404b878703f613440274333800e077c164ce0b04063902048c00703be07ac048806d011a041c1c78a65059238f471f84b91c750b26003809100ce133c083c6f50ede25841fd865f104d001e20083fb0cb2198c00382c90666019c035806d00d20bdc7198e351bee38ec13382cf1c8238c43b7934d24ee117472281071c2e391c2e685471c72168c68343338592001c0fc804f0076028404d873d026e0c0419984e509da27f42cc81a7034a0e740ac45998cc619642e3865f0d6e38f471c8e3f1c2e1a8c9fe433380a24f3c7204301857a0cca164c66507ea197c32c81fb06020b243c6878b0eea1e1c36286bb06520c94ac186bf0136032c0798ecf0082382c299891f12d6139a180c00708020fec033806b00da01a46fb8e331c7639043b78e4506020b542a38bcf040e310a273c20716510da62cc8ec285d300fc06641598cbe198c26d84ed0bf90186a208158800f001c005803b009e01843c6865f0cb21e2c35d4061801600ec02782e9014604bc03042e9801600f404a80cb03664dec1018df482b3501458140cb8d7e50ca063c3290d8902ae0fc81fb02b1001e003895700c31e1c26740078156001c0c383f507f60ffc174806100ce01ac03680510dea032c06384ed12c20ebc3c1845b07bd031e0c3865f0cc617fc4fe80c704ce06aa065c76f0dea01b4035806703f6032c1b48961011e1346a1d875101b1018617480ab000e061c32f86630142026c030812909a2014426d84ed0bfe27f406381ab04ce27ac74644d18e7a10041fd826105fa1dbc267c2031c150ba60558007099e02842b3823705d1133e37f81870802197c1fd866300ce01ac03682f705d201443b789610c0e06ac1b482672a8639d46fd8e731d02294c1a443698cbe061c331860707f6100417b8e8b1bfa3a247368e931d2e294c16a83498bba3422174c4e529523a3a055c00708020fec380824f019a09341af82bd0d86013c033806b05ee02ac174810789ca1d4487b40ab857a013c033806d07f6100403582f70d860d7c22e86590cc6173406583490ede041caa1808f163a2d445838b4f14c602aa1a4c04f00ce0fec200806b05ee1b0c174ce0b05d2023ca01939285d3508402740cb8cca1964299804f00ce01b43618e8b1bfa377c7438e890a86032a083c40107ea52640514007820e04dc09c804f00d60ba4380824f06be001a174c78500a350247474007820e04dc09c804f00da01ac047813101720ec432c86630e02117412785cd000e192435982031c25001e1fd840105ee013c02881870cbe198c2ff80c70466001c7138e8d1c1237a416781fd03662e9a003c33f000e38147558e231bca029c8174007800e388402ec4b5071d001e2ea81b9000e01745db41078172028c27484eb09aa27f433186590b8e197c0c385ff1c523ac476180071db9033615a8bae818f198c32c85c70cbe061c2ff8e771ce639c470d80078baa16740dc8c16800b031c0038ed1000a21746e54005818e001c76882e9020e3b1402c807d019a3acc0028e610072031c258860909ea0d2472181c306d2022c13582751cf63a449d681091c190da6063807d020e033430484f51d8a3acc0028e610de600e425883f50cb221544299385281a532c23f9429038a3bbc2cb8ef10e16)))) (q (q (ReplayFast.packedGroup 6 0x336e1e583cf17ed334641b874f29d6115a665cf5d23e209ac8bf4cc984f209bc8fc4cb3866a0e9204ac095057d329e01d809a99471f341b64c7984aa0ef48f14bd987fa0afa5d7c7cd06e52e76391807104c12e5638a88209713019c81e809e967b47fc7a6827722d12c36aa795ab10412c26035886895c356ac9cd825d00ea180a567c2d707d20e12565c40d10052b263f2882694f3102c2048c3494db05dc1b8415987a605623b6c76d27c529963a882c294c71f5caa34a538ec202c2522c06700de07ba4fec23b10bd27ae18d828308821da40e187670e464dd24f0c515250526ee32995789303019c04f496b85020a8248fc8c1114609541dc891e92af07e419b9356929b55eca4985ca924f232c4c8491faa3623b61f482d691d70eec63348d98f9a0dba459c6850c4122c624185348b9719e439c85ca915b0ff41f984010921227e0cb8c1c911b2fac0c68d5491170ce43d8488586da0dbc437c0490499219e33c867d1915217e19b802690bb1a1424185290b89214e4c388068c031f8c30048478d86002c020939f09ed1d9e17c876705f90a3627f8501051912469b58491080520f6022915c8ec710b43b1476b80e20b8a3b3c07110d11d8e2158cf08ea711049d1473d8672100a398c6cf0d961f9a163c2c706e5091612282c28d8f011c24946c389f2465c27746c180d60972310c4830a6102c6058828c8c031f7c37345cb8186155cabb45218e7214822e1c18704a60eba2b3c76b1b2114ce3b4831b0f3114ae44e8b0c8a53198429842c787fa0b1a290c0c30549139e46c889e89ab1d8c3b386e6899f10cc9d94291881e0a42066c20f0199070602c81c0893b10fc5c4445f8aaa353a1c9c4bb07250ffe01c8fa887f7107c67f43998986532a1c6c4172b010e2e236892686d310349aa415b8e06056a1acc04d21610d2620f89e085d3139487b407980f22602164c04d28490af6ac6829e835b1a640d642bb8d0215d435a403390624faa004c0a70066002215bc32308b50ad641b9390845713f43398650839f1034a6e41cd8ea6117a0e1c4410ed220820dac5210a56199a0c9c38d07ce0e2a0b5c043093a47820aec701057609320adc04b0b85041e786905904de4142080cf0904ce3c1a076d035209a09ac785402983f207ec01440cd840e084c59740cb80de03f2063c20b1ad102563a880da8123006ca184053841a2eb2017c65f07f6518a015c02b1612058458f402b82ca058c5814029846a01140134007800a00a4442800710de0254028804f00f22214003809500a2013c029886f00e201d4200865f07f6198c0488ec31c82382c063802b005e0bf477286071dd20b4c1a440c79d86151c2a18ee50ee63b3a04ad47d1d1d001e44280071b9100ae397888507fe198c437871f00a64f3c04882751d86382c7208e5f08ca0164085870100a2013c6f5801b001600ac053942b049e09341af8361051e38a43d881b5029225b416580ed10ce520442f85fb11f2215c6f886c70382022c2838eb109624d6a048c8851d1d014e7928e8e80a30114083402f88020fec4b6954505c500a60028787000a031c0038051005e1c0406682b5009201147998029009a092c19f8dc91dba38a46f58ee71d62073c2ce86f102d64562017c0071b92001c04b8095001601c4705802f01fe04040488dea805f031c0288007012e014c7208edd012a01e476184bd00e2382c72f802f03860d643ba8ee4812b031c0288007012e014c7208e5f005e3b740e180550cbe198c1718ee90c0202540658853011612c425e89811d85032ea069429273a3b0a04ac007012e03fc3988e0b020204346f58ecf056e14a406e405383f2197c33180751f9a0e6447585fd035d0146003805300a23a82029c007019a0124022804d0f1a025400594610052064c02940c7800e031c3c380950326032a04ac0951b91032e3c680cb019a0134022802900160124063800728c21e1c029cdc91dca3b3c70585451162199432c853300a63a846f58eb11c52029c2888463098207345648c850116057442a40cb818e08ac003878700a1031e3c68007018e032c3c3815a8197001c0fc865f0cb21c0406682b500920114005824b0f161aec36283d107ae0694a0080ca82b7197c32c80970326056ca3082bd08a61aec16482e91dca382c767810d0a8a139c06542e99b8a37346d980cb0d7e151427342c9812e064c16442bd857a0b260f182c8857b3b9470582bd1d9d056e04b8075059102460fd8090818f1e3400381fb05d2002c0668787064e031c04b815b01be14bc03c84f285d30ba40668045018d0ba63c382e885eb03f409e42e9800e025ca30865f07f640e20adc0070a5a056a15ec54518f1025e04b8dc882b737241c780971d62524425b8ec2812b025475040979cf209ac72f409584e239e2028cdc904ee397a003c051012a0e3c04b823700d6159c3c3815b000e1c94174813901461cc40f082c8800f0144003809700d602541c7878702b608dc2b38869057a1e34174c3691d9d0af603583fb07fe1b049ce415b846e01ac2b393af023d05660d181f0812f0af402882e9012d025615e805105d2025404bc7870d85025615e865f0cb2056423684d909aa0bd435b803d012a025c06581d50392389a0acc05129aa01ac11b84b1057a001c0ad84cf0b960564398862082b3197c32c813902b1) (q (ReplayFast.packedGroup 6 0x3d22881d10304ee09c48b05103a31609ac8fd50fda77e120287bc06b04c1375e00b8dd6a197107c40650b19072203a855c67f0c5a4d2a84bc97b1595143630e87b70cf21fec2c3868b2b0e25444a988f5130e16943ff850d11a93bce24b85de9de3345c7798ef120d7107c41b9584a09b11044105043847e000281ec717094d40e63a68829101540c6a8187bd2b3940be03893da9beb37d48334d8984be0974365922a9a531a4c69445618ac23622733c4331ccd159e145856690cf19bc43344018802001c39b83f505891476339851c857b103c15e4ffb80de513a7f6c267242d3ea6106821313993d5e20b88029e8f1a7418a4f3587de0ea2799d57b18513abe10c8eae95db005400580de8c27184c30d8aec837f05b40df4eef9eaa09ac8f44a3b8df23bba514ca290f6e28ea792c70309253c2e00a800b01b11b1e023848e8a5f14bc3634f07a50a12dc94842c7858e123277cceed1f353bde39c901082a305440be4ef584ce09d47a242c1846a0b02779c66f0ce22cc219bc00f066e05c46e24ed58d3a3b525fec58f17f93bc6338866d164d3ade19c8eb69da71d3c6c64e8d9da63a32777c04707413bb696584b725dd0b0611c82c09dd719b43358d649dd343b429a4ee78e6e001a0dfc593037d3b969ad848b10861c0c1b84ee38dfa52543aa4edf910a1b5c3e64ed98dee1bec1b64ed78df20e82163c04d058d3b5635f80cd041a2c0a729ce53280e04740938ef89da733247a3826d1ecd181636786049da3123c00886e69d9f378c06f4ecb81aa009a764c335087e0e925fec33717f93b1e36986e10ea93b163809340837f0cdc0df44a38d96128a75fc20d043218546394ebb87fa0fcc6014e7d86be39f275cc66f0ce219b46464eb78f8650e275ac3f728713ace6c787549d630dc41b7842104993abe1068a0c9d5b19bc338866b193527864f0929a9d5708641068c6c9d531084a764ea58ff62342029c2190426014a751c6ff09151b1e37f86c686e70cdc1b94ea1809e199a74fc40b0812103461b4e9b8c4e3a6a74ecb770f6e2df274dc6150c3a305a74bc33529753a4e0f7835f03e93a467488e9304d209dc7a34e93a3f209ac7b34e91a312457c1388f34858f1084023804b058d3a3e1fe83f306e53a368f68f5704e248ea745c33702da0552744c6fb12c13a1e03780711965345e10b82191a2d3a06204840d14b139f69ad8361017539ee337866d1ad5217e9b5885f080539e603681429cef1b5c36587cc994708d411d86e50da6328a6d7c7391b5d39d67f6829d22e539ce218951a9ce31a74114821304322c2a46cc36f0f4e36c446c4e6f8d16177a656c739082e32b2736c6e30db21f9a733c693032e081215bc43b056d398e7fd81fd21950ade20e82b69cbf0c1472f4e61818a36ba72fc28105b10b7645188c105b939761ac8be91cb751b429a4e59840a061c6da4e5787aa0292705c6591c16001a71bc2071791389e34393f3101d388ea4492b0911b1ee484e418b8316223244fc89f1c4634fa44fc7b91c6d03ce71380f30dcd062e0c5889e9ca7501c77e811b1ea936f60068dbc8f5b4d843d64e4da892208a079c091004203ca6facdf51e19391e20e94d29c8b32841108d7e9c87104433b94b49c8308541048c749c7f4d4ca084e3d8b0e55c271dc209188d385e0af8e169c7352245f4946d059214e6a0c85389c6f1edc69d4e35a9122fa44064e3385aa47c2718c407069d211645b8291108938b62c384750b4938ae140840f108938a62098806839b10940e64e27803e00640794e258fb6183c3f94db587d20cb46da82d68b1b16343f34e238f7636a2710c43129851eae3d587ce9c3f1f94a474e1b8e9e37a44064e19865e0d32085d08924c6042c7cc4e1782c63262709c4fd0aae15326f5c1651bd5383e19d83a89c1b1da417c48cfa6e6233a705c7372b492b2621f8ac89c1305943dd834e9707183c5c14e0784a6038c17b4a53865e3522178c40305e2294a702c7011bf1380e12c82f69bff0b046fec0451bf71bec1274df9807e093a6fbc6fb058522c62b888b09beb09dc8204d8b847e362a1f1c67d02ca0f8a6f9c6cb0f9d37c6ad5954f104d37be026910290e721cc45c834a9bdb1bdc3e74d1b9bda346c1e08d489bdb0ed41dc8d249bd74df41a74de9858a0b0402291ae9bcf007c00880da9bcb11c423585c49bc70114021836a9bc310e418f82b49bbf20a4ac24dd987ae0fea6ebc00b02f937561b7804906d9374e010801301b1363621187c90d0e204a29cc6850a7219842e64c039b8a00fc1b543ff89620ffa311cc030c52188c6c64c039832187c6014801863e21aa14ac2951001373e37d86f706e118be317858b1b9b120c9d04dcb9ae225346b4497f919625fa6e4c24706e1371e34d88269b8b0dac6d8824c854f517c1534dc185fa0bdc38fc71f10d136fe34293c89b7b002c07b4dbb883621aa6dbc6231b490e061c087f29b6b094c1d24db3930a53726d8c36b0e0a0dba6c4c5570abe36226d7c417054a517c4034dad882e5372151c0c30e720a8a6cecd0727110a3614684029b2300f40be41a580de06926c5c0bf1b0f0a0414f4d838876360641895a29a9f143c1ff4d2d8d0a14c2694c7db0b0e183c0cb85e29a0f1bf437b879699ff32cc3af83a899fb194c2e34ce1a2ea55247ab4cdd833e54e2158c2b106d9) (ReplayFast.packedGroup 6 0xc9483589c314ae2b6c6c580bf0cf656223a2d2510e8a2c02928d15b15061ee433e88e7131622e4a7e9251064a295a928d15b15060c545fd41ff906210e418f80a508b60fcc0ff84390db20f543b48766a43b1da417e519187ae106c21d832908a9456e4b7915aa2cb20dc7dd4315862a07fa4b7c41b2b2521c61e8896e862b21c418a510f8d0e1732883c7b7235d21c6887910710e20ca4a7e8b010db21b4400d80130dc607ac1eb83d515061f3c434824f0f723ce411f950b14ad3ce68bd916504de3ce2887c41f2b2621c2883c315220e28d40ab86d10dc611ac887833f02ca2bc43e780baa21f00245628a8307ae4642883ca3502ae441c5788165221d46be206956ea333104c9b19502a21f00245628a35221e46468ac915b8412270a8acc09903ed443e54183d70629441e23584710d0e171a80cc55512953fa6212874f101927364e6818d145d3d66236846b1ddb15fc99e4d598af650fa4edcd5913b6081c5084d598422082c4e64af98d0649da090caf9022a04847f84af99eb2046c78149f38206042478146299e1e04547dc44b5905e12d435e46139066527a25ac57b013d11be19783e288bb099c90e4345a21e494a08fc6970bfd027e1c78009813e0d1422e80090f26184ca3f4009801211ac22e809f08da047c23791ae813f002404f86250c5227ca04fc009013e12d422e8d5909621b64368846b15f204c409b872b20ea400c3128203224e076451a81fd21a52be6004862510e3270c1048a34868b0d140048871013e0d1457c8345013e3bb4004845d1ab212c4236801b002611c42ff8581013a076480c861f15493bb634b8af9a3322aa22d1d25722de0a747f4409f9dda11b4235811f08ba356425886d90da2006c00985a32522027c09c925504e609b48d391072421168e22e8d590962006c00985a3013d21c63128aae8b4711b4098915888bb00242368eed08ba12d425f92e688c30ca40524345801221c41a28eed08b90d160048871068a11b42358af92322047c23785a308c21e548ad51918f1e0d1257cc871068a3564235813915f21e3c8adc44724912be61a2800915f21e3c2304af980263564258813110e211ac309919120ea080c89345a380123564258801b002602740ef81e515f2189430f85a290e321c400484bf096a0d1423687910f2a4b9a438cd590962006c009809f068a002425a84bf08da21c48ad84470f1e49528adc44724a121c600484bf096a12c436c86d108da21c439592e690e335640988009096a0d14258846d10e2184c8acd07d08da004c8c88203225d21c625a846d0f1e4a421a2c34500123564009801b0962027c8d7861322b64562309c4b11ab2006c43880132322027c00486d90da211b4235948312c2160405d86030c2546be23591af096a4b628d7c46d25f9456e1a28d5908da11ac09c8447235d4566236846b22b543961058215133d4066235847121f12be630b80088b4711b42358af119fa2be2230c46b08c212d4942446188da4a421a2c46d08d60d1222ec46d08d64adc25c92c286bf2a6423a8aa483ff3ea40ff400989621b64368872b08d64b2c6ac8013003612c404f846b26a6456409880c9268a1b4436c846d023e441c9a580a1049e0cfc0d88461243a4064845823300ca09b495181df08ba0d7c89d932521ca168c004535388da4bba9a5c013003612c46ac809f08da11ac776934b25dd4d1625886d90da211b49a2872b25dd4d16009801b0962356404f846b268a3bb49a5d159027249929a2c4b10db21b443958d590026006c258809f08d6456409880a1238209cc95181df290949ae14b901aa2b34c2425992ca9ddb12c436c86d10e553566235846d24d63564776878f22b13bb677684bd09864ada935cd5924d61e3c7cd846d08d63e1425a8f74a333125c54f43a788360e9a6acd1991ab1184e3098af90c1a2bc2935c46d08d645626acc46d08d635647b98f8309663e426acc46d08d6356425d84c125693566236846b258212dc97246b18652395a355c6811ab111be23784710d561ac43335199a33211b4235926b1ede12e47b8526b897e12d47c05199898649aa18dc31b23314cf604c84f09bcb1a146f252dda58e1acc97052ab8836116a56ac7b715a949de34c9360a4d711b423584c5097a4aca048c09101ed34b63308d2ca457168c240510fa4d617748874cfd8b1633f4a9051fb8b8e55442e451bfa6b6035c1ac50b18aba3aaa816c67f0d6d11fe01c847e9ce31a0c858430180d20c02308c587237e18425bdc04920592c5e09c80a28fab1afc76a87d5162d08a61148e71162e2dec10e8b2ea3d3345c7208b7b04162cba4c9c05313264786108820718e9473e2fb93d28dd715dc24744798dd6166c28784789577143c3768abb0ad942c620f90b0a37b15d42c0877d0ef246ae06e90209f9f0a647e751978e0642aa8acd19723563e3a878c29d05aa28f259ecb3d04e209a479d4345a2b24bb495f84bf25e90d0e1a1834521e146be936925b096a493a8d5d2bf09864bd28cbd1971f3e12dc9685197896a12f47bf5159a2b24b44259930ea2b3125425c9158a1fb43f44b34009829200228c5c26923e10ace1598358a2c30acc41e515f91e217a28add297096a4a328acd2c9096a4bb28a3c4971ae544168d091df0b36472a881c65b0d6901ee785807a9e93440c79b8f6904d2))) (q (ReplayFast.packedGroup 6 0xcd41e9836e9c6f1fec33a88d08b5b187c23a86730b5938ce18394109c4f080c8394e138dee4e22379c6f31045382e3f087dd0dcd380e34c88330876208a6f2c69b103d378e4158dc78846203a6a6c7b90786425a021c7150f5e1b9a004c0ad00860022699c3591d8a14d2379c71b10221cbc0c2447f8de6167423f4b8180e612a2580c5350592000257cc69723690d9634085770d750bee0cd819f034d0ae602282b906ca0bea578ce970fcd2b7e41093dd08760f62004c00926712b560048ed093fb00244fe485f8012217a55ac0091c4d12460048490915b0024456460180121802557c0092a09135600484d4955300249d24aa58012353254fc0091e212a660048d32952b00249b44a8f801250d2530c00927e525260048948830b00240c246e780121b9a013c009004d292e9dd86d50a0928be1908062945301b48d94a238092455a50ec03b23a5285e2c3867520612846020848c8ebf1d7c1d4825c93cb525c2ff406b80d623f24edc7191611006e00d8e37186926f62c5862d0b89166641b8e0b08050bce004843d05060cd4179895703f610046f180271d0e380a25ac43b1b8d11b61fe83f306d50d7e0108db903ff082c61a41a78012034476540c7a1423c5c0d98f1e80530024014804e813f003ca3d402f9d56031c6454021841a0864614401b841a084c5d240138aa611d496340098012439401780090026006c010809f03fe160441786992b22384c2cc8b7f08da03f48444009801200be55784b5137900260d38a95001226f40178635155d00be0d38aa9155e069c54a80090c1226f431d802f14222a9455a86770b0e53643db898b12521694ac8835e939b24a448544b58c7e12d2236c01308da4bb42a3931e805f004c0178af8938f1a6440f49bd834e276a4dbc43f10491b7e21b86de9363417c7199278934b4d0c91882d124f5267e1e883fa8dc720b49f546df87a2260a36ccfa504d648a2368cb810d571aac139826723f11aae91d826923d911ae47386152a0d0bbe21d8820834f069c557424d9f3209ac90d41a780264fb208bc0011dea3bba012d2e1264212cc9834013813e07fc00985750d021aac39b8a8e8027027c0ff89b114c2069c0128a1d022e1dec1948325136e292c05f80130cfe2732009c0210026036c56f86d10dc61f3456a901e822f26c40d38025143a027c0ff883b00260084126811727ce037a08bc09f03fe20ec05281a7096a05140f58116849b26c40d38025136e008400980db143a027c0ff883b096a029472981eb04362792012c09f03fe26c441d8025064a4f9a012c09f03fe00944e6867f14c226c436f86d1002611ac01080df0eaa0bbc36c877b133e03044d2824d0a1e400a4d2c0130da21b7c3aa802101be11ac5809010933f004c36886df0eaa008406f846b133e271c4d2873916011b66177809f03fe20ec25a86d10dc602943d0942f0f9a394c4e389a5137a031439c87b720490bbe04f81ff107612d436c86d10652051417787a0939b027c2e081fe804b00940d3c09f03fe12d400980210b021ab4353878101b63792012ca231532298404f81ff136220ec25a846d004a006c514863b0c5a18e45178a17092e154c4e681a7225928a636886e308d61f34514933f25c2143c9904a9994c2027c0ff89b10dbe1b443ba950f0ea9298604f81ff13620d2420f877510d526c65788a1114c208244d84a6195e22a6404f81ff0b02027c0ff87690b8219fc5528b69156a2a7c53084b50da2006c371802101d6276c07e863f071e1f342a987b7210d379600d804f26c12bc68728af11bca384e1c785990aa6082c50e4de5813e07fc25a863f13b5374e8aa916b04de3cb26c5c12f03552c06969851120392bc604f81ff105e1da42c0801300422bc43ba877b064e037c988824d80261b44126800108d6403c14e8a4b0a2a4b0a578caf12542111c9314af193b612d400d802103d603f40a1499f933e008400980db138e26dc36f86d1134a1d540628ef686bf0d7c54a4adb87ae1182438c41b10e12b1623a92e0955f027c0ff4a8f800e49da538c4970a91295e14187458882487204fcf47087620c452b83290e8a15fc2bc801b00260084052952301be3ea43588a710ed203f409d81eb013d1d167a38a571f5220c4194801b00421ac453880a50ed203f40a181eb00121d12541c6a529de254a52bc21714ad29c6418843b0066208434d8e6c81d303a47094a57841a267a51ad1df24fa099c91947458e8a0e3a4e1c3d108b11d161948831003600847ac8099028618dc73681c301f9134621d840283ff134455781ff146911c634281770b990c5633b87bb26bd09462129508845b3c1c7b341ff84a210744e1874522b61b442368025002611ac0ff818302f607940f4800914ae093c5628de51eb213d42788785045907fe12889c303fe456c54183150db21b4400d8013049e09842388a57218242e413390b294af1b4437187cf0fa61a1c41b874f2b4909464e1874503fe456c128447188d611c43d987b90f762c048878af084a31b44009825114ae29c454183150db2009400d8261047e0c148a990a904aa05ec1ea8a8e93871d140ff8a7122b62a0c18a86d90da2009400d8013089e114c1948325049e09844e18dd314ae08fc05f8fbf1f8a05ec12a93ab151d1d163a2830324a22c040ff8a7122b62a0c20883150652) (q (ReplayFast.packedGroup 6 0x281c1dd8a3708561adc3b887b3235e0c3c18589f913fe20bc4f54771846e08ec11a8e6d144a1edc8d78303061e043c4fc81e510111ade274844307b113a651b86d3046e08e4372823509d228ac0d1842f0d6e1f3c50183c31eca08645188819235e0c0c187830b062628d408789f913fe266c21e82f705f204a43b882c2903318d434b86690cea2894a9089bd1bce2cea35bc237047608d41e98cb307de198e1b58177194513a651b84430da61b9421784e907620f4c3e78a031eca08645188f110cc646bc181882f1469198e51b86690cea19e45128a190c7654f215dc82f057513a62748621843228c2274c5d1085e28dc22186db0da608dc00c86e5046a13a43e78a0307863d948fe918f25621884512867f0c764a949cf92950ba6206495788170d6d18861e18267233113a651b86d30dca08d42748a250f9a19d42c381cf0f6e183c1b8898b02ae555a274c4430c7654d478844df8c661af2228c66f15950b4e344903885a31a5c31686b4844717e4323421f8ed228ba0e5c197223905ee11b823522fe462c92141278ede45e2090c23f060a45fa054c75713620b4c1689052809f10ec027409d8b5e148a048c5710c41013e0088239003208ec00f8091083e100c027906b01bd024636986e501220484a7e80a90396106c22889ef0f9e05ec36d86d3002208d400f809d1482036406f81370cc61caca7b84ed14aa3c1c1118235047e279c85991c727fa467a04ec17b0e6e004400c89f5024e28fc39c8a550f42137c04e85790b022b6410f8a1889bf137c27480ba94ab1b6c369872b29ee13b405d4a3f840e28da4f7c12129fa072c20d817b08a202a404887370dc21b6c36986e503d61f3c51f8127017653dc4f78ad509be1e8251fc6d30dca1f3c39b86db002208d400f8a4101b204dc04c872b0f4127be0e594fd08a20484048801913de15e487d49ef8db653dc331c7370f41072ea7e812101221cdc369801104720064372823b003e100c33186590cca013c7a580df026e14c451f817b0f9e072c0f580990b9e0e820e5c6d30dca1f3c39b86651e96006402781370cb2004400f80df0a6227bc0bd89f50db608dc0088019046a0284a7b84e329523b740e58e1c947f1b4c008801900461b9411d823507ae0284241817d175d02a6a7e8a3f07ae02a251fd4fd02421b4c11b801104720064372823b14aa100c0278f4b0f9e04a417b8a3f1dee3a5473f82cf1c21295636986e508a21f3c77b8a3482f7004401181e502f528d611b823514692906520829d053645ea520cfd705323fca090c0911062511c20d8121046e08d477b8ccb05323cec137916893df008c008817b046a3a547178e6505322bca093ca850f7229f2048c00726d602444188126939f08dc11a86d10f063d22093c41b139e290411b8239024e0c147068a5a939f048477b823704721ee409383051c1a29ca093c237046a332a090c6d30dca1f3c11b8235021f3ce47a391ef04d63d6a048c00726d6024420d86db0da6004401186e5046a53f4228810f024e1f3c39594f709da13ac04c86bd02f604844e780bb13ce27bc57e8a3102be08fc85949e7846a279c10f8a551449279e11a89e714ab08fc88242238446280a4e7c9cf13f1049e003936b08360244a7e8451021e049c53b8a7e939f295410f89ce94ff296436986e50f9e1ee499a4a77847e29be11a91d4844729fc10f89d0824f106c2288121013207ac53b951914fe189499441218836280c10389d0821f26844d486d30dca08d43e7823f138a477a07bcdd301eb3d3c13591e28123004400f80ff01b203d404881211fe20474081925f20b649bc00884eb13010246008801f01fe0364087811d020603dc008801f01fe03647d986e10db61b4c372801f012208dc11c82f90ede497207bc2370472006400f87850ee60be407b9058821f043c3c28fee821f03fc37086db0da608dc11c86e5003e3ecc08782f90121043e3b88ff481eb001c9b5841b01ea004400f80ff01b2046c093810f14de3b1c111876f201d088e093823702363f7c11c82f90446404a763c2370472006400f87850ee60be407b8fb694df049c08d90111d8e08dc08d8fe304720be4811822385a229bc11189fe9d8f1df481440f58022007c07f80d9046e08e400c80f51ece046c093810f20223ee48de82f901ed03d607f8019003e3b1c2ba80f51f653d9e36986e50f9e004400f80ff01b23fc493a811d1dee497c06180bf0aea28627b2c7b9146d3d6680d811b24cd3d2e0088019003e03640274ee7847208ec20e82c11dce100a57eca7f0f722bf24e2c9c50f7226a2431ceaf10c628c27a3c27504ce3d2a796c18d21493c6678c81cb03a6075478b4f199e5a3d940e48f189e5b07440e390c8812b10740088239046a007c1928095058127ce07f8f108c5327cc3144de78db600649e641cd8022007c06c81cd1bcd2066788857d071e125c54d820b143d098e131881923493c467888f1f841608544cd4f11941a08244d64f078ade1af2534c2d514d13bde52087b914b127d64e887b913e92bce52089cf02be27e2542ca850f762bca53ec7b714f91cfe39f8ef7104a194c32e881107e61cd277bc3ef07f2204432b87349deb18049ee4eef8fc23792768c769104d1f263e490f29d971c5c1cf40db802a002c06d4ec5832e0edc3ed843326a139b60bb90aa9ca7) (ReplayFast.packedGroup 6 0x4c7c84d902b053a144c5268a470a8614d44d99302845f03cc1938321046e08bc09c812f026a11441809089202e43c490d430181e604e40978451026a1cdc193823506023ef44f98513149a291c2a0853513664202180c0f3064e08dc2a283010b322932228c237046a00048b48301209508be0798321046e006411a801f08961e4c4ff822f22d20c0407e904a860303cc19089f4845f08d411b844b0f2627fc079832708a208bc1808a4d148e151428987b50256281a3dacf1304d6414a228c6db0da61caa117c5070dde08d411b844b0f2627fc4d583b109620c0439680f306520c9c19080ff060608bc5218a4d14b2265451e94e51d0250443ad896312ce237441f8923130e1ed4228856c860308dc11a844b0f2627fc079832906420a745018545140e04ac829826b06022902503cf0504d63f92501c0f306522a6c0e5c20b039527fe11b8235049a00024fcc237263a4cec84c922d13eb151453449f3a1320a7482549c981d629724e2cfff2542144c95641cb839628324d9c6db145126ae59e91ff232609ac7b649a9846e08d491691db04d63eaa4d3d31720424ccc14e8513148d1b6611b8235245e47741358fac8b330a747f2444b8db24752180c2371f4a3d34789877b05aa3eb2112c67f0af618e435a40f38602166418f89a7044a1b9436986e10db603cc192820f041203944e489f908961b4c3728235140608fc7b287cf208d269e10489fe934319bca83950293370f2c883480988423a5a2ccc9f30601113ea4d8e028897106c4fa43d18882287a180c2250b320c944d083d1060226a411f89a90da61b9411a87cf138a0f1c8c7430187a2166411282370022006411a841b06021e444fa809b1d210c062cc841b07a208ec11a836b063e269c37086db0da608dc3728459086e26ac079825520a647fc1018b3d060244321e8c599064a004400f80d913420c7c4d382370896113c2298809047e26a41e889ab04aa4dac003829d1bb9202611a8e6926d51666112880886570f0c8d74225839a089453789ac844b08940e68237002208d400f831f140e107c41b906b134e268406c84591366266c21b80c5135609541de8fdc844b08e411d8225083e112c2cc4225844a5564310832a844b07344d68225133503d611b82351ba628dc07a404986b2012405d4af9aa9e56ac40f472f8f3e1cbc3d04af38c6651ca56cc71715ab01dc9cf4acb8a1e52ac6a747078e0e2dea265c4cb06e9194633c84fd0ca12a4633787b912f6239a542c6f70dea202a200c6990cfe1cac31c857b105e1ad20fcc1f9152a100253fcdef0a6929de34d8a76923f10c448f4a37860628da048c68501211f2631887c8862b059418a4a7d806e48aa23cc4bf08f129de0d18e1e940f0c9450346b7864e1ada168c67f05a11cfe414873e808708ec0214301807a0c02539c62d15f129962208ed0937b19fc4de406b89da01aa52dc6f728a922b61fc88ac94ab1bec6fc42dd886a0b721f3c3e71b69247e185891e858f3a8c1634a07884a3342290c4170a4126fe10b8e4092eb1a6c7058822856b10dc15a46f3883e10ec41686f30dc5134619d819b28a100961818975140e00944ba830309a2107452a4809901226b2112c225137d134618184d114ab0ccc520c80914b900964ba8a41004a218a503c425140d1ade06b8a64804b25d452d8a5514821b6c369801100321b94aac88090b022ac435e86b70c6a18ec31f87cd095a2a8454883a10f6e009252dca4114b529be105899a94b70c2c18689ac94ab2904167c82f10c502a618180a921360b3c9174a41883a0c0c268c2c10e6e001c11c823b09a125d6181804f14860c2c1998a3c8d6f25d410586b6947f08dc537927304ce48a24bac975141928de11b82351463374c13382751e7d28ae773804e940f1d3c1604333846e08e450341cd839a085c1994a25846e08d47e38fdb04d23f9a50fc699104928662ca9478839b07344f94a138ee61e3403141cd839a0d24509877527d9284e11c8235083e0afc02741cd81fe20ac0e64a07888238324fac3d70cc527be210836a93cf18d4a9a4819818a4ffa404c20b0395198e11d82350cc51bae34c82ba8397072c35bc2111391188634c8c7a89d3099c91341cb89d2281c2158a370da608dc3728235077618840e58a250f9a19d43db91fd231e099c8d741cb8396162c318869b0c4213a450383bb146e1b4c37286b70f9e280c7b2832f04323a9c518867f2156171433381572a4e19e450c851f28a51ade0e58631088605dc10c86b71461072e31084e9140e0eec36d801900461b9451587e70fb606bc0e54621946e13a450383bb0c4228ac3ed8771144a110c3758eaf14611dc633a87b70c1e425a375c4e9140e28ac3ed86db0dca1f9c22186d30032008c31d81af032e1bac0bb87cf14063d948a746eb940e28ac3ed80190046065c78881af227a07bc30b80991425188651b84430c42078c0ed821914621bac33a8a250d6f1adc78846eb946e10342748a0708560eec3108187043228c40ed81e30ff6110c369823704721b9478886b7144a1f340e787b70ee226148d78a0310f22304181832f10da0e1416689ff0882287c17b869517091ade36980110cfe162ca1b85c70afa1baa310c621146e1b6c36980190dca1a5c31a86b70cea19e440c8a2514321f3c0bb858b2a4237349dd46b789d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x271a042c46308ca021426449c98f720f0c33c91ae935b20bc6ce89c6935318b431a86970c1226a44f4821d144d26a64d489ad0396198c4e449a9844226a24e6c9852af526b64d6899c8a2f145c4e685a491c724e447149c9947208744fb49b38c6654d24d6c21d132d26a611389ca893b0cd41e9849c934f2b4c3078662930319f433b8af492eb149449985e090bb505c40348058f66201439b885c92c724942d2494f8cfa118c23487b70b49252633e846308d253643db9416926320eca9146d388d2119c349861911a224cc369464b8c96356243ac8d51b65218e34093a68f6b14040c246e5a7e2250a331c46308d21edc33a9417039d192e30486330c7218fc32586628db719d436d464b8c12118c234864b11ea084437287b500ca283c33b81610b4d1ed637286390422019455147ad89da050a372c6330c72192c47a86e50d26084437986690f6a2bd455186790f5a2b4a3dac66908d2119c71b867315662b743d6c56f06cd1bce34985250ff6081c51c46e58dca2baa373c7b70cea1692372c6f30dc9192e31c86330c1224cc373864b0da62bac379c67714591b9e31c86330dce1a543498ae28dcf24cc30486d315d61b6c57d806504222a9a372c60908c611a42d3816114591b6e231846908ce1fec3db94cf12891b4e2348465031a1782331c46908ca119c4f689e90d26198c49985df1a521f5c4ea81ad1c0620ac4ec89f70ff6073c33a95708cc7198c33b89ca8cc7119c2348e3713ee1a0c47a84630b4a1ecc3dd8de313a5117622e91c08c034aa47d28271245112de96c84b725f91496233846911a10efe1dd83bf076e2f5a290c07312ed1356858838e889b1a0c226881110160fbc211870328924c6a226c5251d450dae18482810b96139c290435b851202d2199c12f13010c06220831926e907e60948ca6802300440fc42fb80221bca179c01112e90026008800885cf004477a42cf80220bea160c0111c1508ee00882f2834f00440d3423980221eb211bc011156908d60088600839b004455741c5802213520c2c011155104160088aa481eb004454f40f380222a6206cc0111529026e008894e812b0044530406580222522027c0110309013600886e6804f00440134025809a0b9a011c441087e097a00fcb730033082c5934011802220bc011401180221134431401181e60ccc0798237046a1b440118783003e08e400c801107960f1c1e789d100ca275a00cc0f3004a0d6c147804e8023007c008801901e603d404d80ff046e08d436886db0da61cac26d84e50962008c3bb878f0f0645ac91e9239247e48d40e285411595019643a804e803f007c1e5806501e608dc11a82cf0da21b6c369810501e9019678f801f81e608dc11a82cf0da2008c00f809500ca013a04ac095003e08d416780230da61b9411d836b06da05dca62401f803e03cc11b8235059e1b4401186db0da608e437283ef07ea28ac06c84210846290c3c1872b013203d44e783bd06022a244ca893112c6043a06cc3ef01e628ac04aca75003e03cc11b8235059e1b4436d86d30e5602641e380f480cb1e0c160401f859e007c032809513590196167801f012a0b3c00f81cd00ca10843314065839a2ac4167801f051e00940798237046a1b443728a751bda1ed41e38065231d007e0798011003e013c52180d9135a283418880bf144926560bb863d11d1258e55887b715410d6e1ad896314b90b3e22682ce92c70c14012444d804603cc2268a2a91d302443308dcc872b08fc15e42cf859e008a1adc30f00490d5e13a8f4c845f09bc79d4101820209bc13a9032804703cc117802282f709b41398f288047008c0798025061e0c141998a5c804703cc36d86d3046e08e411a802312c605ec47483e107be0d6c74c8a3f19960e441ab872b09da136c1ca860292c7008c07986db0da608dc11c86e5046a05ec47483e106c60d6c74c8a3f199628d4578872b24fe13b43f4926c91d3008c0798237046a0794665447f8af61af20bdc0f302f507160798237046a45bc8f38269246d0196079823723de09a4920402381e6430c11b80f3046a332c0bd8a3f23e245fc36d86d30032008c39594f7096213b426d924f24da496c23f80650e2223a4a0681c5093e52c488985d124fe077ca7a49238cde18943468559150522ce1839198907f15cc0a247b58f7229d2370c0e32aa51b6633f8644845f542c02741cb8d061604a3240f3845e03cc1908019003e03f437086d90272072c84887910ef627e20e5c7b5039603cc194832113922a6a0e5c0f30652072a36cc6e1045e1b644d446e18f6a03cc36986e1064e1d54194959110c51ed6079832916b2218a2ccd1cd244a09ac7d0422f845e20a411780f3065216643c08b6910c516662cc8237046a112c11787930b3203cc19383210022006400f883f084656143da483f8db61b4c079872b0e6e08bc3c98599064e0c8400880190dca007c41f87d30d0e20441f7882501fa197409e88b301bd20fe39b822f0f26166407983270642004400c801f10161a243dac0df05e9166611780f302722da42cc422f845e1b66417859981e60ca4431445184aa2efa180cab10e722a5a117c737046a08bc18087810ef647540798235046e112c097813506520c9c4d385352b2229444d992fd212a150c98b43018e6e03cc193823523ba1b6409c812f026a) (ReplayFast.packedGroup 6 0xc8c1ac421b84360aa21f5c8312751086e1f5869f04350fae1f58a208a2f162c2418dcd09e205d40b784a5004e069c28093f689973a44746832706b10fae10d86a30d1a11a42328219141e20c41f589131266155c28b875700660bbc34d87d7040617a451643eb8432283c21d86e71062568c502898707d628046f088e714710fae10c8a0f1062086c351868d08c611a4232846701d60fac4688e150eae3b3475e8edb05de1c8426543eb887611a4233843501d623443fd83eb14720b6c416841f13b91b9e10d862713951b6e04c857f0289192e497885117f5169e3b28eee8a931a3480c45258fca299228bc46508ce1a342a442fbaaf60c1c71f421b843628b40428a3308c611a423284670d361a3c2928a0f08760bec28b8a39105a0d244118a270426272c2d3894512521694ad187bb1409169e76685f51dc1145e10d8a2d0d36149450782fb08760214519868f08d2119c3fd88d3131e084c473851713950bee0428a330cd219bc17d8a388aaf1194233868d0a95145e6c08a0484371494507843b0a2e0214519868b043611a42338557030e065c50483d507f628e43fd82bb11aa1f5c4c2898311ce28122abc525141e145c0428a330d16086c11387fb147220b41fd8ee103c6392a28bc517141e149604282191465145e0428a33043611a423285250a2e39ba292c085146619bc51c841f043624ec465843b105a568c9d58a051d8a282228bc085146619bc51c841f0cd21f5c3ed8a09087620b417783d510221dd422b44c98d222b9a10dc21b13950d2634382fa85530214519421d84aa064a10dc085042628ca042c085099228b410e93ed0eae0d2410d8e030fae0aa42648a208437132410d864b0a2e183450a45178992021451644c98a2e1324042869515c5145e2648085043a019457d93ed0eae0d2410d846908ca119c71b89130a922b8a264c4c90d26086c33b821d08c611a423280651c061f5c2ef82bb12661fec47a86f313ee169c6668165150d1326307821a869308742a883490cd20d9a1a4c21d1066021432583491582154435e8609043a01947018ac70fae1fec4e982ba8693154410e83670d021a0c2a886bd0c1208741a484c90d22154c56e8e030ff61f5c15d44c98d022b34341821d0436157c5108ae9137210eca85832908b6293c20d887714f50d260428ad70aa62b8a10ec21d153a08741a48ab316d21544415821b010a2a9c3258a930c1a13240758a5f08820f4498d87570fae0aa2264c085043a2a9c349834915662da42a8882b0436192c549860d08d21194233854b099e2454545938113a206b21a4c21b010a0874553864b1526183434986da8437087410d8a0f043a086c551867f04124d744d7421b843619fc042846908ca119c34c93ed00ca380c41987570fae1aec35c85510c1218ec26483490d2a0aa42a48a2d15f6244c33e8ea4899327b44e589f70d2619f43fd82ba869301940428ae90ff62b8c510867d0da50aa6234846508ce1a442a482a90bbd0aee23484650a49086e0328e030fae289c4c08af50ff6192c55f808515d611a423286170d261492042c085057618b431a851713d1021610d82bb0c6a18240428517129227da042c4c9010a1a5c34183490aa21aea28bc2070435021610d8085057618d428b8207132d145e10d82bb0d2e13241b28635040e278a264c83312e9086e4ba86970a2e132410d8a1a8993145c2648551010a25d44da868106cd145e264864b142a154c51044c9810a25d415d862d0c12192c231846508ce145c5138a15133a0d2433989d51256241448684c90a32160403e80b70652051228bc08512ea1a5c50d899d043720ec1b24085857618d43168609134e155c10d851715a6278c042890111ea1b9c4d18a1a8a2f086c2ab82bb0c6a18b4304851713d202144808909144e118c23380c10cf6146228bc557057618241a486730a2e24ac4ea894f134527563738a388a2f086c2ab82bb0c6a18242318467120a243404285190182272a10dc2bb0c6a192c4ef821b14290d26339897505761824231846908ce0d2473887370f66145a2abc64b134e27542ab8ab893ab269c2af855b1599269e34089750d2e20ec2ba86ba934719dc4ba82bb0c6a182423184690b4e16940b087b31ce227da373c46308d21b9a4bac2bb0c6a08744ec8207141d155e2ab8abc920713fc02642bb92ea03fc15d821d0c96268c9f680651066529c35e89a7142a286c51c89032a161e043b980dd13f61ce47ac49a7a7da542c8de80c1017e29224d1c209141d25d634b82bb12ea20cca8c86bd136a2674a8593eb134603148de4975843a54d44d748398d0620e435c42bb8d2e0aea113c46908ca25d210ed591044e286c10e822113690876ac88699044e54d40e5935d043a2b7433f89a715ad087611386350439274e3488abc843b08744f149cf830a009c24485c6843b087450d49a9a7d21782485c4a709521b2c005848e9207187c51344c7891e26f2113c2272a6a131a331c82f094e53c44e744c7842a082c4ce42278416089c10889ca844f1a64113955913f6192c50a860908c61194233863b144e19cc0e5899d0abe030c28c890b1206131a113c609044e18ec1058a270cc628e2113c9a90c96191433f8227139608849ae899693a31f5c2ef42278c9626a4322867f043a4d74113899c8a4b14948e449cf8eca)) (q (ReplayFast.packedGroup 6 0x560c05283f307360be24b5c23f12d5234e2a48c6e8a13142446949579e6631da42fc3190882255c14184210e8a5534077801101b225cc42f46d38e361b4a2f1c3fd07e60dba0c7c18f0fb6178a513c6871b1e0fd2408c3f3102128962bf81409413282450a805294431bfc38190ca943f03bc0788026943720a44c043c5878a51aa50ac69b0e6528265048213041a2ec2504ced51412283e109820d174d2826029837f0426014c336869d07d60ca4a85886b0036101420d8281141128363dc8cac9413083421a8bbb17562ea43fd832f2a61281e21882551cbd28161068ba888a311444c24a038c4a1a921bfc41f2b250b7e1bf82de856f20c415b42458e960912500c7cb02f23722132c2650bf920b641680c10186308a416ccb11639189e31386250c3a2ffa1f6c82d056d0dfe1bf83ec8ca310242068cd888b30ee422c41818ff61942080c037030103b608080ec93d320c44f449df8aaa277a4cec829133907e603381f88de31bc453e423b884208ea079c8290992108c4ff80f30caa20343a381050582222a4ffc42301e6203a11bc99d0dae08da3e3c4230f8e20324fdc4091c6527e61dd82fb881a0bea4fbcb8b0e722cfa4fad26d2446099c8e549c3886e270a482c905000127ce020849293e309bc91449ed84ea47524f4c761022527963b0804c93c71a1424385c69363097caa787190f3102a605489b09347268c93149df8d1a544a4eeca8f057d24167f6925c88af10dc1ea8456822710ec179410b8216241409281131e252766408880d0d0e34ba4ebc18503ed2756709817d1d51274e37a8df68be7194c2f949d18d362b222c8c591036901a6034806d2a41099613285fe9397279447449c988ba49924d7c0e5135d27066ff82c4937300044dad29904d2485a4d7c0e71a19269e337866d181d268e90d826f1f31267626482c1009a1d946f24997ab2a38a23e4c6870f91260e6a38d4308ea3502495c0e71255260634d8c5e8a5319542944975964e11d45924287850e0132163c48b0e060b1a4afc4730a69253e34684fd0aaa152a4a4c69b14c9149634d8524926319bc3388c76925f19c43358c709257039467a4905a4c6417c0868f5c805700ac5958b1302be2d7a1e6c28329a10efe1e683bf1209242667683b719d10f361df83cd07862f52482cbe707923452480d45d1a4e1edc69048e98caa468a39ac7350099232e6fd8def09e922c63db85a8896f12dc7d246f383421bca3adc1a10bfe01b40f74759877a39ca379c19d004d162625284f088ef1a342aa958681c31a3c075855509fa561c4a8895312222354484854d0a961624070875b0eb211dc23a86f311ee127a1abc35722d12146374882d0aad206611a81c2900b3a6c6db8c1c8f8b187c3dd87f88f6b09649b64091916202444748f0b0f69155e23485570412327a373c63b293d155e2ab820908d1155e2ab86210aae1ba43e286e30d0211a434c8833199a1ae462b80f90dce18ec3dc87d121391f162ab86e908d210ec6228c8912be24c4619475d8aea26ea39ec42f13911ba6374873c8e7f18ec816451988ea146239ec469041231ca2abc4690aae082464e47339062317a222c41d08891c8639080c3018230ca390ccd5017e3222374c21508d102163ae86e901091b260aa8026810b021436446f3810a53822fdc0850bf51b8e371846904122eda373c0e501ce3422371c20f08d11b7e1978e728da71cf4578469f900a200a2abc21708d10cae3dc832a88d31a7c23485570da654a45cf46d3841a2cb2234c69f2a161a7c5d08b4308d22cb41068b9f27da20ccac88775171e037440c446988d21a7e5bc820b165911a623494df27da380c032950f1066106c38d8ba1168602945b0855707aa1cc49de87b9047e092c8bd8621060a2d4a2abcb2d040e2c52234cb2d041a2e7a232c24929120122231c7b71589116646088a308560c2c12a8ace87eb1a6c2c58687101620443e283ef07ea0bcc399882485771c0c245421b8e2e133425340858436083404242a98e521e82113c687012a202a042c085044e2bfc1548aef05762ab420f843b105a116423289f107ae0f54540846315191196103821a855302141138aff05522bdc10d8ae70d220aec556841f105a3eec5408465151a4eac2ab446588d211943ed819727063b122f4c63d0132120c2b984f888cf20a47dd4349887e1f7c41342a9810a089c57f8829010a086c1a4869b104610ec1544349810a1f9454687e1044e2bfc1a48aef08ce20543b082c108c62a0421180f30e8e2032231c21b0cee104419787bb076e0594aaa846288cf021434d822715fe1b8c23344c98ec21cfa1a4c085044e2bfc34d834908cf2ab415dc20b0435089e10d8085044e0aa61058aac844f086c33e87fb010a0aa457b82270da627c2113c08505522bdc34f89c10dce2a3426483d5043619f43fd808508d2119c46a8985044e061c2f487d70576182430b81f501322b0a2f4c21b0cfa021436f88e71501089e10d867d08ce11a43fd88d5130a10642f482270fd2200a373c7db0d26065c2f4469f8412086a2f4c21b0cfa1fec234846508ce457a154c08505522b9a231c21b08c611a40b285aa8553086c04282a90aaf081c4f842a98876086c20c867d0ff60214234846704121a544e088d5130a53749a788e715de1ecc540863102ee0f5c9b780bb14da) (q (ReplayFast.packedGroup 6 0x20a43b481c3009e327464987150e4613f43cf8a2f0aa215fc07184cf1901169e2d3835e809f13240e18c5f0ca6013a2d3c33f1a360c841ec8a1b1052070c2a7c30f047e1cc4125916a876728b40ff42db899220a4387899d05e60b043df8eb4846f319c1d98307099220a42af8c9d0a9e0fbc16d8c990e1e08da16dc28118ce0ecc2af8c9d10521324183854f07de324c075869509fa0cbc19f87bb0b4e1d5c16d945b0aa62294454838f116e220404c86371c62556c10245a78d361324414881f1dde1f741608105101a026c68386f70afe1e64640813308ea0f64830454f85020ab41798757192613f434a80eb05b6516c2a8855311520e3c48780990c6e1ca42a7849509ed157e197952f192502562648829044e02543a3855f020907fe4a188ed0b4e25140ff80f310523eec1058c6711d6326464e89fb11c634a2079c82901e525161058c588b4f23b43b18a7910520cfc105835f18ce0c1c14083b3065e504446d886d04aa08fc7418d891cd503ce2d380f291db23b44a1c20b188d23b6476830706bd23b621787c704160d7c6498c5901d623b23e3c4c9105227fca3787e30f8d23b641493a9193a13241e189fb11b6237c451884b28b61d5c9ee82e70fae1f8c3a38b83044e3262458c7db077a065c694937f043922ae2088e089143104472187bb1bd521de6bd84599c8654fc18a43b988b20ee418588db282121d620686792ad920260468026900f082c65047598fb634a4307891712f105b60b68173004d1c3e318858b144d1b8e66380c518e9157e11a870e855f1fe42eb87f085230a4415782df0eb21b8c41d94a7101201949f6950b0c4221d406e8a0701f246f43db86bd0c660e3c403855f0fbe3ed2403cb11160a13f440346e38eb21b8c33f93ed2a1623b41b347df81ca039c5e746e38dc61d66587820917611b8e43b86e30ffa2024a8586210fbe08243ac8a070b0e2c445838b050d26060439c88a11a3921de0328875963208245dd4809962608245da42df855e0a4416f8329107602941f591b710d5177e0a1835d86ba051216fc291055e019441d95190c120ca42c0950b05be302c6038c0f0d26380c9ae886b0ff61f5c5d886690cfe106c6048bdb0fa205fc2c387b7062a059449290e1122e29bc29e85de85bf0a4431082de900f154c65642df85220abc032858105be19fc1b342df901219e43fd883b2a32182419493ed1c0621ac3ab87d708360b7c349880718222f145e88bdf09fa1ce421a80eb0f7238a44c288791222235410285d90a9d201e34987590cf21fec2c387b710ea13f45378945128624944c29381109a1694403956b0a1e559a43acbb3178621dc5ee48098652307c5e58bbb26ba21ac33f841b18362f9418a953f297d1d6620c8417174916a62a690572ac114662a9838e86bb2bb499842df978e2edc60b887717c10b362c388b0855f0734030422b8b0e21d20e6c75905222d640e68581286e2fcc5d68bf908321fec5f7882f0c4254d49d48bcd0c662f9c21a8bed08ea1edc115832714a22fc427e80eb0aa61a548389247258e26b43ab835d0a9a480448d890f059a220c45582df040908ae3db8bad17de2ef4062838d17e2524c28c41cd8eb20a445fa8b590d262eb45fc84190ff62fbc33d8581105e18849ae9535179a195432c867f0c1210d45f987b70b0e27e41938bf109fa03ac1158a6f110624944c28e67040a16a418a880717ce061c0ab8bd70e6e07340d68809066a05543d080d3055e27524fcd35d0cfe2fcc3db87fb17de2eb433d8bbd17e20e3427e8a6f13091d663ac806091db281c8de47598eb2082c5d848d781b2458c0a2475985221d64aac88d70cf218849ae8a4f0cfe10b41e588ed0f6e0c2c8d748ed84162ed23acc759052114ae39c852b2af51d663ac8b5911ae293441786212752293c4fc88ec949b2d6446b86790c424d74527867f149a0f2c17d4a71861e55fa295c52b131929be3488c7c8a131a4c30785870a11293e1058ba691db082c5d548d784162eea28cc67309fa154c28c475984162e92148c7d51326293ca85829085430ef412a821d0eb2080c4764291981a264c1948bc9082e1fec6dd8be30f720a841c6898b132222e45378beb08660edc197829111ad29be4b9830517a50a8620b87fb0f720e344c2899111820a845f58433065e3b1446b8c1d050228545e942a18f720a841408bd312e710dc418876912e6070a150c38d131a227420b8739047e0a82527c99306523ec461049d38d2213f42a98a708fbf2e945d38b03149e2eea0e6c699105e0c9c2c0843f035a20940e687df0fc61d843d089d3009929a63db880694c31cc43954a5f9106060252ec30b2485296611a81ac8f831f040824a419482129a528cea327be1e82527c36b176529363fd8bbd17862f1c5e284fd0d2238f40e74a2d905228b2524c235104d204e21288131b1a37a2523d2c32612130c7c94a43a7760dd473c4a4197021c7251fd2cb25ae175c893471d8e3a52440314a3d878e51aa51cd28d1ffe14449504a07940e030c0608ba4940f2c0c0628b04926f55f449b48c7918e281a51bc7db152127fe41484c913fe28d63658a348f8f1f7c11a81050f8d057e0af8c5102c6321a0afc15f02c234d251ac76505cd28ce144802690e30ca44384a2d89921da462f83211032194c3a38a850f3128ae1828d8692e7) (ReplayFast.packedGroup 6 0x51b409a87750f16128c011844a8cc3291c25f84c51ee90b7e025848e845b211c79240038006070c193832105be08b43c9879127de1b141e39193138a08fc66b422d85be0c8419381c30cc215fc09981390e1e0b2412582490d96002c9dd86c5078e08b41c7470f8d8a37d41e383938726140a330c321064e1c3c33042d9a0ce140c11f918d05b24552330c2df06420c9c18181c30cc21b1669283cb0d8919861e3839319ce198466b4393847e462216fc321064e000c18181c307620f6416f87930f224fbc3bd93a907c21b141c9812f035619de11f835e8727070c09e8ecb036200bc33b823f00020e4c28987391faa3f2c2a08da287273f4c8eb91a907263cda16fc3d9087e0c9c16f857f0f2a1e0409c93a9104a4f7432d8653073a0e6c1f0844b059211f4a0c85cd0c8207ba16fc321064e0b7c387c24920920bd6006800b05e90b7e0e183270642000c16f46e186a2112a16fc3b106060b7c362cd3f196a34dc67582fb1a490b7e01782df047e19de67386618e7a331a2d5c23f0a050b6616a82d885bf00048e685131fa107360068ad083070d7c017823f239a1ce44034003864e060c00181b107c1008e011896d1041000e16f81c303061b143c5878d0eea2fa439b830307b22b7c21f93a9104a196c32980030132024c09781e503d606ac9bc85c7084e0d7c44f8391047e09fc69f8d3718b2219c730400383860f64362878d027a000c213839083070c9c0c191e10399140e65580eb19bd060e2d5818303862fa43c587870f1a0c843ba84a30a06008c74889b90132024c9bc838f06be00bc2a986611bca18c438780ba8cc30bcc11f8d388a072094410865b0ca6140c04c809326f21c3c2e645ab83861e2c3e88661087e16aa330c1c306421e2c3ba87870f1a128c15688210a06026404682f304c226d41af838f005e08fc2a98d388a072fa437041838f161dd43c3878d0642060c0e18be90f0e128c33b83f900463a44046812f03ce061405a85030cc2195c759467797d21e2c3c3878d06421dd441288210cb6194c33b870f8dfa515233bc6e10132079ca0d418397d2070c25186771dc620840e186e1012602340ec82610b560e9419d81828dc304f45ce8e908cef10fc77185ab9a36227c95845898ebe0e921f6c71b009907fe0d888e28387070c1f691e103fd11662c388f11a510c8e046857f0c6e162214fc1f103da0264320425183ea0d8c0f742378d0e204a0ffc1c3084a377c11b81ff03860c9c3a7842510523fa412886530d0e317ca858d491ae235dc67c80eb0b4e35ec0798323016e31d46a48d771a360a7c692432385860b1438283f91c9908de0e182df03fe109411b8c75012a13243e3874f064e20a46bb8d251fd209449d4946f08b235ea11bc323172d07fe0e184251bbe082c0e18443191620a438782510ca6317a0e1c1ff0846377c1bf85ab046e35240ff8423105203cc7dd8d7b1aee169c0718d7101d633e419081c30ed2013e027872300c5193e2bf81428abf300c0f642378f8e07fe1bf835f06fe08dc2af864f1a4a07fc69b455f86fe08dc327855f0cee352419789ad046e346c2078797064208fc3df86871052204437047bf87b20c844d6823718ea35a40628d490866346c39b8be91caa259413f86e185b61d143708d7a8f2f26b411b86770abe346c67c8d490d120b6c6bd4689865e54bc6b84677846e16ac327c579044f1d3441484c91bbe089c1f7876510421c543cb45ab83fe00ba2afc095046d153e1648e5a899f03bc6ad42d985b2342a1a7c33b02de552a179d0491b1508de1bf8236854b0c1414080c5082a0a944ce8896853f0cbc450423785720a7c68d8829046e0bcc6bb8cf918ea35244c0832f114a35ea179c237053e082c4148d1b188e0c844c081c307b2153a11bc40f053e346c4d68281046e35dc63a8d490f7619dc0b28433065e0d3c45088b5117a02dc371886d123235a432785ab0e9a15e44af423784160c1c2178281099220a42078d1b18ce0cbc2af8237193a00bc3df86890e9a15e41698ddf1a5e0fbc17982ad01362a143ab87a1265604ac1ec8e00853f0a7c15cc9451a490a7e14f82b886a7187c6b042d98a8a410a15cca2d188e082c67c429f859626b441484c9087e4ea451a84cf0e9a15e41698ddf0f660fc404d80b705720b3c4ea8757053e35dc43b8c74853f0f2c183842d0502103c11f829f112e226c45188b91096516c16c835301c6094c0ab81ab075e07bc3eb86090fe9275668382e6813726ec29a809b1045133e01784cf1aee31d43718876935b0dfc4c943f590520fd204ac829099228d404a480d834e20324cec8a311820a824bcd46d209204ea4a1c0990c7a07da487c0e30b4d23b630b94c891d71bdc8bd48e38c322012455c5730c7a120c1f248a5862a55044554873887e228c48b82d904a63b2453193d0901b14d429b84890a02009a3dfc0eb1925022e258808a8e1f07fc267820b18b2311c7698c99192603ac3e38c670b4e03cc64e45a79a524fa473344cf83fe133c414820b067e346c623832707b22972267c1ff0416133a22cc23508b21c14a7344cf867e10943a7882904a23fa44ec868722ce09443438c991fd21d3c19393a928de327411a809b0c1e1bdc38287a1058615fc09b8c810c82129c77c43b3a97e059443941ff83fe0ecc2d3820b18ce0c8462c84231436)))) (q (q (ReplayFast.packedGroup 6 0x15e40d38d29037e31ca211cd8304c9069e4dc833101e2069ca7d802680430fec10c820d0042119c638402187f600841068219084621dc3e38c5d0b4e03ac637442387f6008410682191a2e108c3e3832118ba243c027402187f6083410c833f0042286c63943fb87f60f5c132428d8cca0a32027c7691052013c82649cf8f6e31c24e2c14b10d21c6427b45cd8296173443449b59f4a4aa413b91d48de33b6439543618b6e26d2024c36100910406378938f02011f7693e8faf04de48ca2b3c7690d0a1a6c9f187dd0fc203d42b382c10f96121c9ca49c38e6225824dcc28901de140406880b48b9b1c8c301424788724aaa0bcc179048e3a3a0b8c6850b1e05c40a985cd136b0d642dc8370935b0d6469685cc933b12ec97749898caa558a4bfd27313da3e924b8cfa513e249ca4b5ca331b811806300915d1355234e3eb95988e771bb439690fd0e751f7e52f86c484cb099402947c98fbe4e4a36dc66f0ce22eea23bc41b1385117e109820d176d0cc60a18141011a069a0acc1591b060cc222ec0931011002600481f486630564132c96f1da9056610c802192d6086401040e1a7360992010c021117a03841068c6f042e0834591869d14121f2473d8c770c6205dc0ac8c5d06620d7c1938c6d0b1606fc2aa869b0eb6036457083bd04aa117436d828688bb48548fb922323d615fc3c78e7d08b90cc63fd820d141631b421a82812af6105c4c2886d066231bc01ad57b131e24b44c6890d130a244443c873901d615542a487712ac2117c362894f006a277a143c62518d50656039952081c3008450488bd0d3a3bac10691e91d56282c638861d01e6127463b8c5d11a60d7c1938c6f08421edc3fd869b0d1e03ac23b84fd12a2254c46a88791222261c2c286c5129e1ffc0c38195092a1cdc0708607016e1f843ee8245050e0b12469c8d31d55008610c802112d70834639437985020c14acb4021917a08641068c6f01e631dc68b85790d3a264c10c820d093a31741c0891918e20de401043818d3606fc2c5868502ee18c49d0875b0ca220340fd81b486f3105c14087fb086a1874a6e87b7130a262c43c886d10961b141bc838092cb05dc318815892bf03ac0728b98923315e406b8327107e1d8a481c145028223c603380a091c70504a86814491bf187463848cd81ae0b0a45ec877041a30e2446c8310d6111161ea8444907f026441f4877941e21dc8c8888c914320c4230488d841a085c58e48778432083461e481792562d22409c6d71be5204606080bf195d1146a6c828108620c1422847bf8fb60ef410e897f0fed1e5e0bc87d8855315c4154478d98de156463547718d1a1564501473d87761cf23b1c0d70ea23ba435b415397fa05c40a985ce8ebf1554352473d8fb61dc238dc03b28ad1c3e2bc80d70ea229fc35b46e1828604ec2bc80de8d9318c44eb43418cfa1fec20780c5054e55ec4c2898f10da213c1a0453b865e10c4715853a8d8b10d4a964295865e103c46e8295116e386233bcec512fe3892328c685139d16ae780826f1fc10a9e39c80c5054e55ea14ac7fb11b6237443689870529153e2bc8e5c85c720c43b4904d0882118443583f32a9a0b8c17c43c18126079436443af94b6515437e879887232fa49f78798869345fc9f7927285e7540c3de81651311000e194800285b30f1c81b42b980022fa458041838336383a001c0030571025e33a822a80070c840018579064e070c1e08cc719f235fc11f840f05021fec21a85ab0a9e000432887910efe0f1c0c187b9087e274446782f3065a46241f08097102e26ec6b8812b059e03ac82283af12e240ea04bc43f0692209c3f1839b012e47443e887cf05b21b3421380af072119460018579064e153c1908cf90ca210fc9d482f31ae203ac825812b137620943bd86e08ca3346c36245ab881e0c0c39b87750f161d243a094ff05ce294a1e0c5ab000615e419386510a9e0f0419083030cee1dfc0c1870f195610b4195867d18691c3e21f80030af20c9c1e081c3196e08fc38789fb11ba237c44c884b145602dc4dd882706921f5c3f182d9113e1fc216cc53527aa121c48141838f220c84001832707b20b6474895a103050b663bf8791064215e4193812f0d820b6233bc651064e19dc1af93a9087e000c2bc83270a9e0f040e18cb7047e464c179870f13f6237444c8a2b016e26ec411882507361dec225470f87820c84181842f089223744c39365188d19de32883c1064e19dc362c0030af20c9c2a783d9232519461e081c3064e32dc190800306061cdc3ba878b0e921d0417387630892237444c865119ce25ac689465186060c8400187490f161dd43a082e70ec61cdc1b445ab8386201a281c6611f350e4e007800b035d01d67b481c72199000e194800280474a9c91282711f41000e00181350256070c193832128da008c36283c703061e444d593db00ea0e4c281906c872708fca3b903683070e4c6fa402380060c9ca368321025602dc0e183b10d8a194401187910f0e1dec56f8a5b030616ac6738503111916ae207870e830742642d591da8047000c19383210606008c0c1470f847e1ce46bf871b1a25060e1d881c3016e1b14328946d0e1e0d7c0c187391afd194666b8d690ca2340c11f871b93f62334515470fa39a08fc6738cd7198e19e4209842f2ad9008e0e183270642) (q (ReplayFast.packedGroup 6 0xabe41893aa850f178400485570c161a2c01087d1050e14f42e187bd2a0626844c5898d023a22e444e82bc850f161c305868b0cd6013c010849b0a7a1fec3de950308ce26844c2898b02ae059448b884b050e2c8446a83d510622ca49588343055e41248ef45e1842e00242e1804f041a04ae594840f106e107c6f093ab10d62c7407c8b2106060a040758e150255170e010849a8ab3085c2ac8009170e08340108b1f166215764918b288ab30024a66804f0012156410b804f20d620dc34e820d12ea2c9c2ae85832591156683588371442122a2a4c23f078e464a29ec217041a2cc226ac4d51cea0a6c7e744d5a38649ac933449b842e083458f42d7872607b2004c04f06520b5c304802109aa02642bf864f028a00241ea849b28da156226ac2d70c4a0e3a004c099001245621aec0990afe0d7432742d7809e0b5c34d843b09aa20c4230882307621f5c54882d70d36013c21d883110461f5c23083b109aa19bc01087c70f6e083462a44d585a6008402782d70fa210ec26a8329142a20c41f58461161a14f43dd820d193514f699681eb0fb90d26182834889ab083462d449b80e227121c8c1650ce10126352804913b10b5e1068021009e0b4c16b83911936325c36d888d18c50e46010804f05a60b5c3dd8391193e126c4468c64893756a44c588b901350e46010804f05a60b5c3e8888d050e161c34587bb081e3ab4634887309361fec233822b130a262c0ab8917109620c44b28461265a07ac15742d7841a0b5a16dc3b111410b5e62d8c5518ae105ca6e8985122e20c469486b118950b3e16781ec85a70dfc02742bd878e08fc18882bc855f14f42f0818703da0ec415742878f760edc33b42278f7638b2099c281060a04aa04dc40f047e562a04ad4b9101204f2027c20d1a2e086404d8c6d1852013c071809518ee255c4c2898d1222243463787390cda15542a4894f2ac21824143849508e63bb204ac219013631b46148021189a013c0718829012a31c446f8c6f0f7619b407185550d1a25444aa89111096277c3ab8021044e0f1c09992a10fe61f5c56f422780420e4411f917f000204c4096897f1fb21e1414d91da82570cbc1da88a68137086426a86a30d4230a416d8c3d050210d46378021189a103c02780e30a9e08fc182809b18ee1fec1e388e70f722a4446789850fae0cb419788791146317436282d7087e170a04dc5790e9a13246ef82d3044e20a41f78d2f013604ac8bf44d5843200844ff8c4c85b708642bc8021189a0c843b482db126231dc47387b91316263c425892d09aa1a8c28bc3c70ff1135634795870d4a145c638434f83360d3a24dcc692a06318a16dc74d10521e720a6c0991155013e68b8219041a31bc010849b043208340278c3d09aa3aac336869d06be0a0421a8a0b0d1e27c420780eb09fa025463b89570ff600d44c2886d029a235204ac20d05b602544f68c5d0ebf0cbc1db955289ab08344f8869d06be27e463786a30f1a153c075863d047e40fa027c20d0d1e1a741af821900420c84027864f18ee0a1c26a878d13f118be3128c4e8a2f182475f8287013215cc28b41fb83f6275a252c099090615cc31784f1094a061230dc23f234d126e10c820d11be086430d820d187a31c424d8eab125e254a30dc49b04320c84327838f041a31c430d875e92a7254c3468c6e92a710d434e835f05020834347802113e2103c4a889531222261c4ab882918de155427e80eb1c2a15344368a6f0eae0cbc4f689d118b91d7e106868f0d3a0d7c190864f09aa31dc027c74507e6013a346c68d0ebd193e04c864e89370864010869d06be27c41068c710af227e4637878d0a9e026411f814306421eec61e80eb2096126c82349ff985215e42a7904293f315e44f8869d06be397482149f18432083462649ed841a086463949d9841a314a4ebc6850cce1404328497b9d721a2c2358c8c92cb1b6c63049439de21a2c58f846b1661024631e8090921f163c2e748a59866322464f8c910a9218243128c7f0afe1214278487789fa2832439c68b08d631a236dc615076e28da338c3b72939119e3058a1687f70cbc1db88a4804300841fd84670ce2084c36d46718d3a45944c944678cd619c41098bb487f7008410c83fb1b06119c01043fb9d5a0fec497446788ce24c23dfc8a306f119960bb89428ab31a8c08b438187262bb49da80de82a7102453840498ab20e3a010c20d042608642118bad08460864106802118ee1fec34e835f082e345c347833f009221dc0ac843505020c140a98c7102ee0e0462e83d3087e31bc0758943071e1dc44a8853f90f2228c72c886c87030cfc024887702b218540b8c1970f7d054e30a84350ff61a3ca6e88b10b0e08ac4c2898f18ba24b41e988732b0e14fc63740498846008434e835f0432083463b8d1708821da419084cf0cca05dc0a986091d7e1a8c14381bf12ca1a6c2c5875b013215fc01381f7138a012408b415388461a741af8219041a008463b8d17064211043b484cf0cca31bc2a48eab0af2069c1c08bfd18e6066c62e83bd0fb61f1c3d9815303c605c23e3c97b1ead199610c820d18de345c19084170d1e31c446f866529ba152462e898f1d560cd41e98cdd125a15e40d3816d2b0e066c3c6809903d9135675584d5129519961068219082e345c63888df29ba15244c28eab122e) (ReplayFast.packedGroup 6 0x31443e88c55045614ac3db850b264108661e1832b233219e464b85591911073e618873d184d004e231853d039e002410c8dab19ca160434c882f064e1cfc23f870f1b421f446d38a511b2636643dd80128433002410c84858416327210cc7b9041654d441795910b0218ec31f8c890fa231fc64885532641073e004853d039e201c0e784630a7a082c2c086992a6a4d7439f863f271632543e88c9b1906198c3dd84970aa64baa0e7c4630a7a082c00481cf186a002420384850432326404b8919192613f4645448580121a4c3fd85510af215fc64988671916320427e88e70c2e125c4c28d4d10f2244446a85db13a6152c362875701c64d646234219801210bc387886711ce0cac4c288c11d8a319c004870f10ce239c4c5884b0f72121410c830b188d121600484851901073ea9b87d10b021ee41e1855d0c1e521c0e7455d991e20bcac8847f2642146464345598aee1cfa231c53d0416118a2aac3270aa9118e0048c5918b6309434c83270b0220bca59836508fe29443e88c5518a2118c627455581b205122a7c0092ad2070a29ec00916b2070a10bc217071d14364e887e50eca143229cc009198e372c6bf435380120d4c6bb45178d36110453282f905160b02281c5272305085e2818217148e1304965450d8956180a280c009198e08fc69244e780120f2c1e38d2488ff18fc23f44a581ce1d7a24dc42b0529025e34987fb012d0a8e2e584e705450e167338e0707090a5620982950891121630b851688fb048c00042cd8c1e5054166446b8012039c0728d0a88cf183c166445f801235c21dac837006b00d41eb8906809326bc1da400980121a7422f80491325117e0048d1688b715e41a4444d81d603945944053a6ca38844c24009906210ec00480490652014c22f8423814a116c9d491b687eb0f7405240099daa542c00443ab8e320eaa01ad523064a0fe401a43b592be2d5a1d9c8c706ff0ed436f43799a5e520a04ac093027204bc04a4323865e0a0411f8255076a393c4674265881e08fc1324133881e04ca18cc3f11e690b9e12481cd12f1099619783b5076508de21f84c9104a275417386530e8e202a109ccc1047e347a106cc29047e3132048c19b28d1014e10980490122014c2118a0481230124048805320d620c41068329014a0ec430a87b9290e56a2106c20d1775024602480911412117a048c04904ca0834109832301221a3c5d4823706310c8e1bf80538092014a18cc46b177508de5d88555176501261068048843310f4141831901320d3c10c813f05ee096406c421981e203bc04c863d030a0d3c50f848507ca02ec27c81a31aba296c47440d38d36523a024c009064e08dc2bf8099028a035c34e80492a1600ba024c009064e08dc2bf8099028a034c067950b0cda193c024828310be1da40788301089a0de410c868f18de31342aa846b18e618dc29286f30b9901260048327046e15fc04c8145019e542c336864f112203f406582190d1e31bc2aa89a3022e20a41bc8323189a0124749850d0c7a31c2191c33f08d637bc1918c72846f0e3c11b80092a161a74212802e846f19b4004950b064e0864637877112aa212c1fa828310be31341e389230f8a0de411b8c7087eb19b4637877112aa212c4a88911187a03ac4a78497009231cc62683c712461f141bc8c710e9e0fd2226c829006908ee1e9823a846f1d3c11b4425864e1d4448c80d70af20c6c9ea8141028a1404a8a4379843231da18dc7510d6e064406b831a83f707ec328418f8c32063a1a4c68510190b8e18f82e285e7104417942a7882e0a9a1a1c69111d90b4e21e8b70859b19d416642a988620de2143c5790ec5092e3a482a8842f182433041918e1e153a0bcc31f12e50566313862282571f2c0bc41138daa28d2048c9a70521013e45e8cea80930cfc0ac4035884a386a010c82b0899002601a8287009e0024010832906850086024838f006a00841068c25185e248c61b4049809e00d41bf8286801308340278009006a024461b8021184a0a1c0248c2b124630ba048d06b009d00d61068034809315cc194864f107e02b41254035809e00841a4812b0092085c33787fd13320b4c5938b29130a155443c89430aae28541f58b1d16421b140c88034809304ac20b866f0ffa0d2400480490c7a013c01080910ae21a7c3a48741130a230441881130aae185410b849b0f723b149968b2107aa27543ba80a4825704ac1a4c0090092013c04c83290afe193c0a280ad04960d0e171835c8497026431e8483094a13c476584f8809308341c7824b0092008410b855d09350b4e4738b1e84970124095c04f0042085c29e812b09350126106838f009e0ca4004802105a6012441882e306860d24232860904950d26491812118850d0e624823f0691092e02482d3009e0ca434780090042153c124946d0496412423289790d96051431883750aa222944a5897a80930b4c02783290d1e008462d862f0cde20c41718c5300921ac445e80eb12a2312c21a87be85930f1ca4342bd859211f45f4946d0a71002600482bd041a30c215ec2bd00120a1a15ec61d00120b4c01087d1009e0ca401082bd0f7610ec41884610d624cb417181eb161a1f7215ec20d18490a1e10b820d1635002610b8009050e08345954287842e008402780090bc2156414386370fa218745b288312659))) (q (ReplayFast.packedGroup 6 0x244c48d88f51c6e220c11385ad0b0a08146198157030e18d43ad91850bfd03a62f0883b186206c40c78c370f6e083c58d83290b0210ec0749591255630bc6198c2d184a05fc3e884df02c643842a98c2a831f01942f040e98bc203a4ac88c2c81d330bc34885870bc2019461b87b70cea1fec9f687570c42308c41d84fd11a21844489893302c603a40c78c25163621c461349318c7e356227cc31f09f124be104873e82230444000492d8412170a491c2090bc1245610485e1047e170a25ac7d70fb61d5c25a8468920f08242e548ed8412156246fc0dd018a407227cc329016302c43e3421789f2085a465cde10f8d1ffea4387fe918f045480848bd9e0604747ca48b38c1e1b6a03ac07503a2072478d48ab8df21bfc3d048a78d1a22961058770913f0ef437948999cee520a446c3c304aa1bca439d00321a628fc0fe86a085570aac3cd486387e22f621e0c1df07812116206956c85ff023413040d781ae1d4417f483f89ca01041d0480989822022406cde5094d202e34c83648013002470b40038012000a0e1c00903850a4600482908dc70024371480980122aea0c5c0090315201e004889e8ff3002468d47f58012336a3f9c009128d1f860048d548fbb00245e447cf80122dba3e3c00916a91f160048caa8f7f00245e947b58012344a2b2c0090ac91e360048d9a8ee30024650476d8012365a3b1c009172118ae004862a8adb00242b6456b801215aa3a7c0091b491d060048cf08e7f002463346f380123522372c0091aad1b7e0048b9a8db7002460c46d98012354a36bc0091aed1b560048d0e8d6f00246d446a58012338a351c0091b3d1a860048c9c8d3f00246bd469d801236aa347c00917ed1a360048d7e8d1700246b446898012358233bc009196919c60048d368cdf00245b1466d80122f8a335c0091a7519860048d3c8cbf00246924651801234fa325c009183918be0048bea8c4f00245dc462580123082311c009168918760048cbc8c2b0024673460b8012335a2f0c0091869176e0048c748b97002464545c3801231622dfc009193115ce0048b2e8ad300242b445638012158a2aec0091b4515660048c928a7b00246a8453b80122e8a295c0091a05142e0048c46890b002468844038012342a1e1c00919f10e560048c14870b002469c43698d321af436c86ba86bb084415e40c981b603221a0c2bd16fa082463b42f1905e4ea215ec0091afe0d0415e8d7d0c6a2fe41038c76857b0bc46b191471ae6002415e8bf9031a1a4c1a08d7f105e18841ae8cfb1276220c362435d801218246bf85e70fae1f6c0d68d4a86830024a9a8d7e865b1f843b642fb8c661a5c43142f198ee0bc46be82bd040e2fe2178c009136635fa15ec0091afe160434c935d2a6a564439f86690c7e35ac6bc85870012358c6bf862119f61a4c2e88d730cc613f40758553092e3b04372429587de43fa0adc0091c8902c60048e3a815f00240098c7502b6331c67c81c31afe1fec6bd8d25015e352468d852a815f00240098d71087e33e463a815b198e0a040e18427086a35fc3fd8d25082235ec00182950daa1d943f1882726ca0d0432f8985131635a443c886d125215e4362832d062a061c1d484031aee0af405780b10a0206ac0a242958012004c0e18c7502b6109c14a8d69001234940e18d7f0f72056c66384111af60bc46bb831502ca192a178c0090af235c421f8d25038635fc3dc8cf9198e0a0421a87fb00060d3c198839f09ce140417382fb060a233c72880010a820cb4178917885f700246638cf9000614041738c00852b00240098c7502b633e4001850706ba0a520adc00919f234946bd815b1a92346c344415b801235ec6b88d25038635fc3dc86930cfa1fec0019365130a21e4362870f1ad213f40ad88d50dae1b2c3b287e30bb2176c3e789a50b7e4c120adc0091ae2070c6bf867d0ff635ec69284fd02b635dc18a8a6f1249056e0048d25038635fc3dc850700060d3c14a80990c7a15fc3278555073e002c0388a45119613c40ad810e852b00246928d7b038635fc3dc8d7109fa03ac349867d0ff6358424b86170aa6152c48989151236234442588830d8a176c27387f48433065c43c88c10709004e0048295090a0a5400986990396082c34c8c57193e10bc10c83070c42311214ac013045600240e1850b05f6082c004842f078610246508c670ff61ee4762832f052a211446142fb8012070c28582fb041600241e18ca1193210bc187919885f7142c17d820b00120d3c1e1800303860a3c65087b9085e1da4187823f235e0da46c288670e6e0af42bc83490f3645ec0cf80f114b61ed217dc0090786070c1ca82fb041600246508c67188e1fec295c7db032e14ea1cac42f041600241e18ca1193222cc62342fb801210fc217828f0386109c10580090786070c204828f1942311c3fd87b905f60c1c14089fb19160da446d88dd0af21cdc4368899116e0cb414693d5016e0e52285c009128908ae009820b0456142c34c8581105e54d49ae81cb0e7e11fc30486692716326c64182270d26161c49288c1122e3b1463481ad0fae3bcc64a450b84560f0c310882f2a6a4d74304866911ce35344c887d70fb623940d689fb1875118e03991ba84571a64115820b0396316a115c20b0ffa1fec34c84090b021884417935d2b221a4c39f8c390cd2) (q (ReplayFast.packedGroup 6 0xa412c816d01e2096c2bf8a4105120cd421e8321099e15fc17e83f31b621cac190857f02761b8402382af896e0e3a145c5510af205e407881c48513208411dc39b07460c5a078c321038615fc0bc85790476004c1e0868d0d121a7c32f8867055d00a621e802905064dd417b877d0ef204c44b8402982f215e42a880290efa03c414482d2805310f470681790af21544014828987a607160e180130d1a117c3458db90cbe0e1c43b402985120ff40bc81c319ba13448dc845d004e00a427380131d1a14049f78dd280530ff466e828b05120fcc21e816d1baa36c401488d90f86071416e40f182f210f42bc81c30efa1e3c3f184cf00c60be4098812d01e20fcc203816d07a600a2203c013070e16ac7f74317826207b40fa81850c810b76391871526ea1d543cc42938cfa142a132c09b03230f0c058c20b0a15026e058850b0cfa542c3e282dd0e820cbc19f826509f21ee420987fb1062026c11f88b5132e230439b87390a5615e40c8879d0f4210cc76288cf090a0a4c47589e885bb13e4418850b1cae081c3df42c9aa16248a157c6170591033e19381450286033c448413388ba164c4b14035855e00d415787cf08661f548f485730ff6106420383bd08220f5c33787b9087604cc3e384f9062e188c11f8219142a11a2099c32f0ff604cc31193e706064d9416e898488231f3c2088cbb0cdd104605284f90ff604cc7238622880f20c48f442dd84aa0ef446082dd096a39ca157d1e9086e1f541ea84110c46111429d82af0836101a157d1e9055e1f52222c41f199d10468f484450fa9101e418866f0f720a3c33783c71c4615221dac83b08fd0ece258856c870f1b8c345437f8e7e0954285427f881a105c6dc40bd84fe00d405e837f0c4e0a4483582210d1d0dfe05e803506fe0e1c1da83b287830f0432f840b0b850f0620384110bb50ece4df8034870f26fc491838707660d0c07f80dd106e107c71a8311122a3f1a1d9c38701fe03741a183b3137d0d2e1a58db8876720dc20f84f91c6a248c48a8ddb04121cfc09985c2870f360c4df437f806a02f483589be86970884074434381fe2662132c741076e013a0ccc68b0442172a061c2090ee102f613f8625006a056c6c180350ca21b940ad83bd0aba542c30a80bd16961a7205ec43b10621a6c4c08c0510461ed43ab87d7076500d601a88a7006a14ec372827f0c4a0ca48c88651017a1a743ed80c31192220449c8e67032e038c32783431b29030e76286e4817b00d413f86250a764644061889b106206643eb843b0179066632886e52a16185411f83b7065e103c13288c3116e026c1a587b3100e055c318858b0b9e1e340cc80c50ee10666a85861514560662132c6e506fe066617187b4818700d413f86250dca14ec8c886512a161854450823f08660edc197840f065222e4462809b06961ecc40381570c62162c23285c90ca61d6c418819906fe0e1c1c480c30f6a094c0c3864f145e4614a9041998fd2472a061c3b7065e0dfc1c487b5030e560c07781ef07e20f0201ac27f038650cc0cc8837006a070ca198dd90386188c8358763083e20dc3e7866f081e15cc061823f04ca1b7c34395a5101e1cdc3d9958b1176227468e88ca8333070c0cc49998182030c30543438686157213fc0cd0386081c3b84219865e233c04d827f043222d24b2c7b70c1e566238ec71d0955258e04683c092bf257c4b18964863b10e418e8179045525fe10387b90f76326a4bdc1bb1e35200e1e383cf0cd91ffe30487fe85931ee4164880286af25c49f7822f86ae332c133822e92f30924a36803f028919ae4099482892309cc9424029866a10f43ec836f1b62236401487c30921030e0618763018a15ca061c0c3017e172a263c4c7137a012c855416182c219aa060c0c1018603a21abc35723e115f604c857d028925d6786905104d641024b2c9651f3525ce4db8af892cb257c4b184b91f09258e262899c92bf3e4c98484bd25cd255e108890092ab084463744d989b253024a9c6552301254621688f4929f483c91085dd2215252e85b81fd1fc1251e21f8a488f2f174c2ea9142848710841218796928b4a1c94d85111ff9250e108820718d9246e2d38d64922710bc47ac6751335234665f88d1098212cc7c248d19eea12ec95b48718716512c4e34839885e10d41e1473d81d6117a373c6571a55184600989008bff195ca6b45e191d22cea2d6cd4519ea35b44588d6e8b0b29bc4b145538d963b7a2a6c83327510fd634b863510710ea63418dc684574aac1fa422799de3414679873d1a01073e30a81c30c4506763db8675212d058e0ce816f2abd03a6074882f0bc103a60748c2902c62e942f081cf075230cc115822716350ea60b18ba5075217820e7c163174a17840e783a98c6a03a461485e1042a1af42c08b1a839f03a46148163174a178461982271636160435e863b0752073c5b48c368753178423f8c2b0b021af41e9833507964a84954854d1eda07840f3855f1b9e0fbc4b083a88a9b12ec260929729d24a32113c0e9042a30a20b1c0e9042230a2074c0e902c62e92074c5e101d2063e33f883b0dcd058e2f080e90cfe083c9ae8b1a81d317843108c230bc203a45d2816300ca30da0b1cc310f6e19d42f0883b08fe30ac30f84350d3233349f69591184a1d5c6178c2d01d61a542a984fd0a9a) (ReplayFast.packedGroup 6 0x66443986a50cc2017430d40b1822200d400883d70006542c82481c3011a02640ef81eb03ca1734099827d0162204c16293bb19f90b1640994431452180a13ec7d1100e49c413dc4e923a104ce0019049038619ac13e88070b2609ec099427d8176162c2e782e884f7000c82481c30fa2201c11e84bf00ba09ec3c78887260d09ee0b392ea847b471c90f826724d104ce8cf924b04ce481a058c58b0b92194c4e5401187b2044401a8133064e070c04680930132077c0f581e508420b14008827d17fa3a2c0df83730f52530444c8e770f9a1f9c37e85ab0586066401781370d461464482401183d6077c08880350132023409982c5084208f42178011064e0d5413d8bfd037e43b4a6083cd017a0d4c058830b04aa47ac8f3805d23c90d4e3a086d905bb0c2c47a42c590be097213dc111006a04cc2128111006a024c0468133084209ec04c823d085e07ac73e80bd04160594315427b864e2a3c06c82c5143e284c232423d822200d404681330022024c04c81df03d607941ec842105ba0d4c1aa83cd047a02642ed845f0de602340ef81eb03ca0ec403e83c3111a09ec449887901d6399c34f81bf01b2252c0b38e890c050d4e2108327038609f45fe837306a622644e4427d864e114a099c111006a026413e83d902661974046809303be07ac190871d0cde183433b81bf0b9a180c4b5881d145d19de10586a08cdf0c84a4289db269a28bc3bb89f48cbb077c21781c30126287c5fe88a50c561946187864d841603a2315c8f50a93082c2df413387b2044401a827d011a024c0ef81eb0de60b7410f80e301de287c4fe813317fa1a7c2d386d6866315e419842dda2e2276c2e6814b03321a7a13ec3b100fa0b743798db907862234182827d1126116e451873d05510b760ef8111006a02341ec81c3076201f4217854905ba3a7c169820b0e7d0b4e12a82d285bb070c3e287b511ea0a4c36a884517fa1cdc39c845b0a550b4e22488e1112a09f2088c9bf01fe18ac1d8950b07ae0444188830d0cee02f43e287b905a6262c42587f10fb6285435242d3aa1619dc9b280e882230f5ca85904901fe193408882d30076515c03d82dd01b90b4ea85904901fe3f1c08e810306860ae481a857126cd044607f83d72a164124326862b03ca0c7c27c86c104aa429c0888fc5020607f4169411181fe00eca2b807b01ba40cc2b881108c9b0f5ca8589148c5724bc01a4565888647a2258c4b10ac9188e258862a8ad712c42b5447b896211ea30fc4b1281d127e258849e8ac712c4a16449989621262261c4b10ac50e3e261838e810f021c1c7408181020e3a2adc55b071d185e30f838e898313041c744c5898a0e3a306c617071d12f6306838e897712f41c744b989760e3a259c4b9071d1166259838e86971a4c22c4199869606622f0c6350bc1145e3b485168bfb1a543ef422989c208a22f3c2c9137d179601888088bbb2dfc4b943c583620f12009c443002508de41482368baf04a438d45ab864e23320e5c1cb0385168e15e8b7c8b271be441f43a98752103a196c69b065900461938010854b10c415242a1886a0a82284c6730a11164641789c68ae71ba40328556897f12fc1c7446f8cbe1bcc36b846f0bb515b633a867d0b7d0996132804e8a930c3c18587c482fb073420d817c8a77214437495a50aad14e6595820b16ed13de5ba820b165113ce1048c6c89a31bec43744b7806a4dbc35f434b8f2e44ec2ee932684530a4431d93de833344bc97785d725f5056e6c1834b01fe08a46c1815b033214e44a682210ab10596285830b0bb505860b08164896b51041088207164507de0fb8f190521125eaac81c288eb003c00b80a088cb0c9c06c8a1f0281114e06c89dc888b1c9438c82fc8837007400b80fc877f07b414883bf018d104628989e0881f070c1144407892e0e3a04dc09b0f690f9e86781c71ed50c7641d831c87830f740bf87d1100e200c00490ce852f168c14b8fcb0532402a14bc297053646a21dec59101e905660ac86490fa205fc403800921cd0e8e1e783cb077a2f9a044c089071d0e368df883d05f90c5e4a28ff70a1e3fe217ec4f311a20e3a114c7fd017a0bf44cf822885fb37648f442f788ea0e3a176c5e70c9a179216ec57112fa0002169d50b209200d407485c3047e0b4c3ca845300020f1c08e90370e363f22169d50b01d2170c11f840f09f20a04824803506060a243b887fb05ba10dc1ea843505a6000408e8a2b112e21e4451886d07ce061c0d182050d26155a169c4f905961e4c1698a6721290b762e1823f20920b2c360837f22d10b4e27c82cb2a160b4c01a904917121e4c48a904085a7360c58b428b8b5e14a2144c7fd083e4eac05e425bab220a4212cd335266e1fa499441d78caa440a0b2cb1f018231420b0c81103ad02fe0608c87017e334a004c0090c4e19b40b286da801300240b085c2845b08b4361423b840e31ca0e2c48f232e12320c1c9530bf904ee4af84f7071d03c63fd84fd2ae20e32014c1790af2154407881c5087a0c84144877d099e1e24078802904b2096c2bf816d066a0f4c169813b05da08ec0fb818327c6190450f865d14023adc39a413b86421df416984cf0af20bf41f98ecf02750a2607883210052096421e8769099e0a2c0b6833507a60a24169c131276e300a144c76905160f4c21e8321099e))))) (q (q (q (ReplayFast.packedGroup 6 0x73c18f8329067e0a24360825d00e23c2ca3a82b90f2a15c40438f3a8513248c3dc8413125e10c419141cf81ca08fc192892282b70ca43ea40e586521f546c1892c8187020c83580c28107073c41d832501ca030419480dd01063c14192815b039e41246668325209220ec23b93410d9e0ca4051857b09be113a0adc15b064a0394060832901ba073c41d8fd8839f0c0c19280e502b60ca441887d511da248c14482a30185056e0ad81cf04ff1dec9f641cf81ca056c41d832501820ca48d540839076020c043847f0521056e1078291064a056c48a41719e12004482740e581ca083c14840e5920e0ca418f80f910760ed40b880e50c6a1af43c093ec82e3082464240e5865205c42b980e50ab6101c9f686630f0241ea0b8c31f0412310207dceb701f60dba0a5c4bf1f3903ee0a8888a819f1b04067409583862292001c0fb064210bc04a844300060c9c149802e81f7000c0e1832701fe0ca419085a30d1636e413f87392af6263444e8170812b0c9c1948db9085e03fc0e7814b060623d2001c3290386000c3b8820b0579000e194899306520c840a583030006244c1e140038006052c181895080070ca40a583271b72176c00186f308be03ac228400382960c9c194827f000602540ab849d0d3e0b34a6e409580060c9c19483210296165c18183cd06a60cd41e9843511ea03ec34f81bf034607b42af813507e6025207dc14b064e0ca413f8303000615e41b085970cea0c841e6835307a610d447a94dd131a22744c589290f6e176c2c384670c1e16940fe84731a3a1cdc07d82cf0a690d4e379842d06a50f361b08327065209fc0a58303079a537422d8984879b10c41bb867504fa441a1b0c3270652052c18189511b7103ee0a5859700060c9c09a8d330132024c29a80fb06e10cde105855885a707b40f783b10ffd052e0a583290a921b5a0a5c3270652052c190802f10720d7c149c1c3114e093613f957b0e7226344c8889d11ca054c0b8c3c3070e34720a5c3210652000c19383030af2052c03e81351a6605c40bb813306e211b43d98095069e0cdc05e883904fa101403491af0cfa0a4c169873e82e30ca44c9414b86420ca400183270606052c3bf878b0f2215e40e188a7132605dc4ca824d02e207bc09d807727a606fc1a4417193261824318836107a601a4105850b0e7e05c4350424d932a05dc13f85790d0a17cc9a38529042e0bf423886090c624f4c1c587b30f9607b44138947076210a4a9d806882970ca40018993029617a43c3899482970ca44c98579029609341e692d909823e921e6c0030af21dec3c385f30a5211c437b8961103d093698b92c91f3206241c792ed261e18c481e414b8af20c9c1ac8489090e052c98b80010e561c64126414b864e0d64194800313260c840a5872b0e3218041e983cd1e9a2234105837e879b12e41e6414b82960f4c4da43cda9d21cac8d8871904d6484a0a5cfa5098212e496c92fd06b2052c22543738832105c07443459b721a2c1c38dae80d336e437983c302ee117c07582a91152220473386c50d3e061c34d8631037e162c0fd806903dd09f61e5889e84c7031439c851a84b31e9c1f6423d98e20bdc63b89cf0cea18242c385a5124a19d43fd8c6f09fa29ba110c6350025079649084c28267004405d83b5022300440f580c9017600440f581df10760444a6095190d7a0f5c1ea86830cfe155c3e8813303ca1e4c4ed8a5504c618341a28267129d079641d8258826707ac0ef80bb07aa004441d81110d7a5464341855722e21cc49f6950b12c24d043c0860d1391047e36988248223545c32a88e9292e047a064c699187d02ee05d801103d6356205dc1110176077c0f581e5047a03240998a1104420a6c14e837304fa007a1b9c21504fa13ca110c22106aa0bdc1b9861721a10dce0fe861720010d5610485388443007c11084f2858b0854279429d8c2e0a6e29c821518e109f617b912526ce389a099c01103d6079433f813304fa171a099c0110cfe02ec0f581e5008204cc13ec65b187d08f60f5943f002106660cc820904163a720ccc199042a273c1a041998a721edc59841338cfe47ea088c1eb2a6a004205dc1eb0dd6004600883d5017602648f440bb80220f548f480b98022077c0f5850d017200441e98003038602340f580bb0fa2201c9928a5516ba164c11e92f3259e4f6c22c8029261902ee00883d300060f541a7845d015e10f43b484ce817300441ea83d30c1a004c34f401183d6044401a809903860044a8583d72092000c05880b90fa2201c05d932513b608f205dc6170c1a1d3a05cc0b1022200d400883d70006542c04c81df03d6079409980bb033209f405c82e929ee173c389865b006509f604c94c0833307940f580bb011a024c04c825d0e3e2c2421c86cb099e123c487845c8173000c82489c92092000c0cc827d0966241409880b905360a74306894b0d410a6e8808fd1239a45d42ea829b0d490a76133860d2b3e3fbc14e86a484fb49549088267234d04ce0588111006a00441eb80032a1641240e1808d013207ac409866b161212b44e48133033304dc0948905035612cc92a8267242104ce008950b07ae412408880350386204c5848003013219ac0f589c901624ef404684ad0126077c0f281330e0616c424787ab12c626e40cc87e10d42121412a894a8267) (ReplayFast.packedGroup 6 0x13bc0c181b922f2150424c88f7270a073c8bd847922fe1e0c8bb41cfa2de049c086814709de060c0848001037245e42a0849911f624fc47c892122da073c8b58133028e000408684c30ad614444be81f91f8d073e37b8109021a049c8b981d50fda188c8be917f0b2e1e9c3e68835036d06e60a38127021a09fc27741838e1609fc8bc41698b3a06e43114147821a13ac8ba410d824e45cc086916f22ea12cc166411d8d2e36fa086c4ab0e2e45d2084d175024e45cc30c860d0ba204240c184db09d606ac8b780010ba645f4086917f102a05a2086c099006a04748f48fc72a16175a084c12722e618342e881f3039e051c87a85d522de136c2698f2b021a04248b587ef22f63e8c709817714b5051e0939173028e3cac0ef81d909ca13ac8b589530d7a1fbc87c917b106a384a0f9c12722e6186414881270dd5060e8ba812722e61864306860f0ba2060c36d829109061a140e78715043643d40f9916b0fea20c48bf421ba2ea060c09391730c320a44283860d0c1e1b6c241916d1e5600c423d88f310b6175402a916f0116134c23e41f3a7ae0e742c685c4839f049c8b985d122fa34642e990f515b245ba0c1d1751e56049c2e8802d22de1c5c0c18d1915aa43d20c1c12722ea3cac2e88147021207d20b4d175052245e409384e509d600042a083951e0e17fc3c1881a821300b48b78109043645b2084c14721ea0154016916f0e2e06c40939173071e00c42698169000245ec0918109073104360a390f500aa00b48b784cd22da00c426980010e2e01f40d8812722e642a40f9859d02d245ec1cc88ef11e64e3442d884101161ee4086917f206a1e0c231917722f2143c39d41698f4e4ef437b804d07a6132452d4147805a12bc8b7402d824e45cc01684ba821323cc42d808a805b01f40d8812722e601640e7916d03060b642e885d521ea3f348a98ce104e2137438a916b000204241ce93d7215245ec01689310246167c01a80bd0116193c0a28855015a01bc02393c3004e051c0b442d9a2ea060c0e7916d00b206c426e800105b23f348a982710e2245ac24f810911fe42a442d802d05c3048c04542d980fa049c0fa81ef0213073c8b6812722e6012c0ed90f50baa04248ba86f909ba0e5a167c49f0e163f02084d17f0306016408480ff102a15fc8bc80010e16150424f82b9a83a15aa084c1b100b2073c8b68183059e45ec0939173006a0ae42cf90a90096048c08a810900023f1c81a852728790ae609382b922e50b3e09391730e0606dc2cb82b98c4624f4a06849f0e1645d43bb9178836f1e9c0db93888307073c8b680590362049c8b9917d0ba650a447d88ff0fda1fa449f885b22d645ec8ba862309ba165c00081830447088c144c1230069088e07f81c301161f4401683632151060e0e7916d22fa049c8b981b122ea137400085d3285223ec49f86230b2e1fa48bd86f711f224848bf84950306214407f857d008e124c3bb850722f2150425841838d2e060a0e7c127092a01f423984f5039e13c20dbc40f0fa5049e8ba828922de049c79584ed036e088c000845922da164c020863b0c5a23c40d54223857206de0e781271e5613b4144916f000211648b681b702220b620dbc1271e5613b4144916f000211648b6948b22f6223c8548593036e45ac1b883470cda18c43308407070906de0938f2b09da0a248b781b722da11640008223285e1de43c28579026e04c48bc91771f8e40d428a85470ed9088e0d8916b039242a411181bd21e9088e0938f2b09da19242dd822322f506de0d881271e5613b43238649111e522c2da90a922f60b3c00082d922d606dc87a82238fd6088c8be42d9824e3caca7c9153008213b4144916f285e0b84050871300ce45e45179035208a0b5420142cf911e42a40938f2b05d2394428f85ef036643d2093c127059b073c00042b98d6645fa149d41d0961049e144916f097213848b681230bca0a4c8bb870b024d0a4e25c85e522ee1dbc8bc85410ad650740e0428982ce073c00084d71e561304a74916c84ff1ddc8bf41cf8f1e45fa0add4c11702050a078c40705d9032633f863b0191030e576813c80f71a5425e8587032e101c4d48e6680930ca40618035064a0c7c072804901e22d3c59993ed0ef61dd43c0807b02b62d3203dc3290186564401a404981ca0ca40618035064a0c7c03293ed1c061dec3c081cf0dd601ec07c804907160a220e7cb4717322cc406e8b930a32031480740f18652030c01a827f01e101ee19480c3006a15d4340883b064a028c03d86bb0d7a1b9c3ae863b117e1d24a0940f181e21ff40728329018600d441d8325063e10ec9f68e030f0256441b394450cfe0e2c0e780eb0512028cad187d116ca424a144c2fd06b237d44b68974839f36f4199848d05f9056e28c8739262103c619480c3006a0c949f6877b0eea56445948b3f171627dc46f40e58652030c01a869901ca0ca40618035107608941da857b064a0c7c35d84df28ce19a4234815b16a22d3c5a68b571666161c34887b701e1056e2348291031a081c5988b29164e2cac2c385fc81cb0ca40618035107615eca3840c381065644043c329063e0c9404180e5067e056c061808707aa073c07c846b05b1030e072833f01060c9418f83290186021e72e904904921e542b88dbd010e11ac78940c3864a020c27c80c301ca)) (q (ReplayFast.packedGroup 6 0x176a0efc1d5132607542ed819d0026170c21781c30ee2054c07481fb0e1e05940ef41fb8a4a034e0ea85db033a0844313800302a603a40698165050611043b4885f0ece0cb400940d383aa176c217819d03861dc40a980e901a6142c18d885f03be170a069c1d50bb610bc0ce81c30ee2103439f83bb0892236c43c88f50b7e07ec2ac82110c4e03ac48f8e670fae034c35041fb833a070c3b8815301d207542ed85590422189c0c3842510ce000c0fd80e301d6295c28541fb833a070c0ea873f0ab21a542ed842f0ee210340a980e9040a0ee443d850b130e239c42f85c2833b07548f4419387a60cd42af83ef0b11054e0ea85db032607542ed819d0b86054c39f91e903f6142c187833507a63374217840f0a4a000c3b88769079600a42ac88f5247e48e42df85410cca12a491b41fb83aa176c1e581d50bb60c1c14081530e7e10fc0ce85c3081e1dc43fd840913f6236c2ac869501d6264c1e982b8833b054c39f81d50bb607ec2858525033a15920fdc1d5132607542ed8307085a054c39f8565067e07542ed81c300261dc453b856d0655067619f81d50bb6004c0c9415386ee02f40ea85db02a6064e108862682a7067435081d50bb60eec0cb87db059200d4215830f02a6236c43c88a31182399c150819301c6142c129821e833b07ec0ea85db077610ac30486310b7e15b4883819d060e1f5c4a4850a83f707542ed83bb085607ec2e588670e720c3c42241fb83aa176c1dd842b061e23d413185bf0b8605dc2c5869b037e1d6c0fd42c983aa26fa131c7b9093507560248169aa1603a41318dbb02d207542854263887605a42858263006a542c41880e906122c341bf91f082d30b240b482c9059613e421c841306e6170c42f84b685930b2c27c8fb10ee105a60b4950b01d1020e041803482d30b2c27c84390592189c9b785c30f72098c39f83b708661fec16584f9087208fc10c8168859306c416584f90872098c418822a857310d429f426380920ae40bc850b2a1603a49a481d584c6172c2bc81d48573542c0bc80350ab2039c41880e90092142c07c830920bd0a3e02482b483ab170c001828f12f20752131c50b0502070c3b88507051e0dcc4e68559106210ec43c81c30ee21fec00186c5086a21b495585c3065e1cfc9d486b10d42063414840f19326070c453957b131a243439c8679000615443c480cd0f1e00a452082a3066e13f4ab082630e7e1a8415c87db01e10ae602e92f681e326344868985122e19e427e82630e7e1a840cb80f0854719e42ed845f09fa098a004c7d1001205fc87342899f3209fe0c492ec848f20c4955422385225644024883104e218bc11183950c961f6c14487bf0352062c8a88769048e09fa144c2712a161f740d4818b060a444a13fc625052219b41d784a50f721d7c8a580350a8a15e489b427180924d24a8582230c4a192c33687b90c4e4d3c4c58929062a1b6c33687dd052208fc71c8271009200b2138c30502f21efa111d06b0521086e4938ec483f3135425d829683ab0c140ea41f38a82150c83440e5819a160a041c055010603fca8580dd068603942c18feb0ac2156c3b640e581fe00d407289be83cb20dc20f845681cb0394a85803500aa0d0c06e88311fe9075611f802c819b079407281d50afe15ec2b880cd1b7600d4476950b106200d405283d5017a179c4838915054507962bf857b23d1077e433832a83b720c417741d58af615fc02a8034819b033414841d3824a17920a3c70b0a82051a0e7cc7105ee31b20dcc8ab0d8d06de432877900c5027604e8ed68307422c84184b320f905a650a86a080ab015418882c8824f548c20e83f9138104367be84591f1904267c584591f2d026e3e083a8811729643b089b680ab26fc189862104120c3461e404f842a082463740318136013a016c12722e60434795802d098a0b348ba402d80620434795812722e6074c0164031821a3cac02a805721ea454c018916b278245d2018c10d1e56015c8a9805922de1c9402a90f5024e45cc3f787ed22f64f648be402d821a3cac093917322ea06dc8be87ed0fd245ac8bd81b9005a00c48b684dd099a120c000916f285223fc42d8222806300b4283810d1e5600c40b48001021203fc045885712420eca0b4d17f0f1e45d2084c1b9006a04340918f2a805b06e48ba810d1e560a44016916f09a600041449175021a3cac016916f099a45b42698001030643d401881b9024e45cc0db917d0fd245ec3f6916b021203fc0e1808b10b224fc31181690b2e540485441b9a2ea06dc8bf8109021a06e48b78717099a134c8b68001039e0a440c185e110a20e7c0a14183821a3cac018812722e606dc8be87ed22d604240ed90a90b3a060a0e7d175099a134c340812722fe1e0c2ff8530837345fc8ba8109021a3cac01682910ade00043bb91790a820bec60941b7a2fe043479581b722de00b4148850722ea04240dc84dd00021ddc167917911f215040f241b9821a049c3d141b7a2ea04240868f2b024e45cc266916d036e45ec1cc859b11de24fc31141b7a2ea134c09381b703723e8c70941b98dee1c5420041b7a2ea1bdc0868f2b099a45b401884d3000204240939173036e165c0c1c6231282216c17041478572158a086c10d028e13948ba4147821a051c26d9174828f45b4084814700020434093917322de) (q (ReplayFast.packedGroup 6 0xc19480c3842208ea001c003018654d2097c2df0b661b2c14f80152775030e00185810006030c340935d0005030e03b83cf000601dc0d880c306520bc41ef40c3800618b431980c327be2844246848b00161b2c19082610995030e001862d0c6601dc194812f2506030c17b821e825f01dc194894300ee06c41948204818701dc1948942816b02d41088076816b01dc10380b5031a0c84001858103620ca407f821f187a161c1008b692b22168c2fe8942816b559400140919f3a12e49784077800620bc001880b05b2000c2c0807680f341d4786818920f901de00182910c7618fc03b809100f212348c1813d0642073203cc29100ee01e405a80c3000618d40cf80910c7e0a9c00186350c7618fc194837912ee04243c394af0c21030e4178002816b000c417829100ee01e405a8091000618fc19380c3064204bc09ac13508b212e47bf41359f1e130495f412f85fa4fbc0008f9904d609fc8919201040640bc838410982124bac7cb8189258d030e001863b0c7e12348c1813d039a0bac1e840b5800618fc31a81af012304cc04681e10642024421f85888123000c09a812f07fa0cec22e80b50cae4d7203cc07705220c9c03c808d012207840f38321032502460468139026a04bc001832712a617fc061845d02da0242061c3d3066a02d41ad83f907e6300c0ec8cfe80f30a4403b80790006160400186bd05920f4c0fa819f03ee05cc0d1895b064e06bc1f282cf092501e6148807707a6000c193863f0c7618d47728581064201e4165863b0c7e0f4c19a822701861c54121855281870f4c19a86f10e560fbc6e781dd074901e61938079088a0bf413093ad018508f698884c11f4101de03b8b590005089e3c88787270d01de148807705b2000c31a863b064e08f41138263057a1ce432642bd844e0b4c15e820b193d0b4e1058c9a857b082c634832111623122131c29100060b6431d863500ee08f4113826304163232131c3270522000c16c863b0c6a01dc11e82271556098c1d88303085e112446e89871b5a082c643422786520c9c15e8321054a1ce46b38d431aca22c411342a5998a330c65c88b1194908f60f481eb000618d431d81e30c7e182419482dd054a31cc11e8c6c854b0c9c19482dd057a0dcc19482bd0cfa0b4c1528d431aca34a43db885312650a9619482bd0cfa0c9c15282e119850a9619482bd0cfa0b846a387db054a0c8467b42e18b0e0bdc3db885c85a719f419482d31ae90b761d8820b05ba327c64d875918d10b76217830305ba21d464342dd885e0c0c33a884485a71edc16942d9aa6a000a16bcfa1264612ec97b42cf8d964e7c1cf80c2859b3eac980818925bd0ae67d092d3071e4c8a109c2131f0e3e7402e8f768427084c96684bb2571084e1c7818925e1053e26084c5259901de0018291057201dc09c8b69000654d41908099027204d4097800306520c9c0f3863b1422053c9a681ab0542004c10985ac8543373c1b88e770e55084e3c380030c760c84194832706f2184410982a10a3224240759086829f000c09781390c7604d40f0832106520c9c2e0814f002618443e885ad212603ac10189092235053e32b865503ce0784745845d1d7602d203bc29100060ae403b863f0c760b342c0814f05970b2c17e42cd891a210c16b42cb800616040d7c32709522e04061414f85220c84a508791064e053c0f684d11355053e00183210b020ae4193895d070204f2084c109257612e47bd41098982042203bc2b900060a440fa81f7029e06bc03b85812a320b263c8813a85730a444f38002854f4f4c17e42a1928a104418b429f8d9a121c282426584ca071c0d98f2284cb25ec851411f823e208a131c40b081203a2129c25325a24c3c2608f9e84a7094c96484c51efd094e25f838f1f31090e1f793d0843f081c1088c70840b1464100cbc112a907ee6e7872a83bf460c508814483ab1b5c17b868a817709943da40b781a6082c8f481d50cbe264c0e1868d0006034c9b2898f109e077c05789d1275229dc3b2877d0eee1b5c72180b7028a139c05d82ff0d560bca0efc1c30d1a197c9b2898b125222e43dc8419000610fc29280290ed21a7c27384cf062a1b5c1a7845d03be36e4280834d07d20a9c0d3868a83bf000c141954d0aa907560ef885f1b72264c1e9833519ba12740698003087e00a43b484cf02da07544c2898d131e243442781fb0006069c1a7819b053d07ee6dc80d303861a3433e84190ff61a2c1c387390402117c151851d0a32199436b41d583861a3453594d92af61cdc36b868b069e0d220c0c1c30d1a109434584fd0302161c36b866503a9077e4c980d303be117c1e1849d0d3e1a4c1e981c30d1a10643fd843f01d610946dc82810af20c1415c8985269e29aca6c87b30e6e1b5c53681770d0a26b20efc9930786127434f869307a6034c0e1868d0cfa10643fd868b08be03ac27e80970dae05dc0ef84211ca61ecc9a7898510f2244446a86c50cca176428c854a83bf034c0e1868d0832264c24e869f0d16117c27e80970dae0f0c075869307a636e4abd89850cca24440eac519080e152a0cec1c30069059610380d282a7082c069c1d5132615640ef819d02a603a442f850b01d6034c21f842103aa176c21781c30ee2000c1e981fb05ba05942df90551d0a0d3c1218e87151e3a5a0fdc1d50796) (ReplayFast.packedGroup 6 0x4202019c0cd005215d4008801f02da0bdc27b80f91646081c58580330cc61ba403d840716ce41bc1e98ee4806700445918207161603340148575003e05b417b80f90c6a03cc0cc8617211a0aec839402980fa00462c081c30052229c0198581002200a41af40338b0200a42bc8551020a1a2cabd898d121a0a8a014c58100660ddc2bc8011000605a441880290876000c10380a525560a4403cc0b1161a0d5a019c0330b020044001855102d201e433d80bd0a7a187427e945880f3160400181691a6215e40174033805216042bc8011000605a429588310c1600bc56d867105ce0482017c207052100a600184410ed21604008802900660be405c87190e460cb43cc81db06be15e42c0802e806716041f98801016e1da4220803300f21e3c5ca4079802216042bc83f3100200cc19680030ed200a43cc835f005f03c401740338b0200cc1f980788067160405e83f3100200a43b4844100220334001801710d228bc09880330f320ab45308820806700442c08579019a1e3c017835f0e72077200bc017001600ca043c00308821da4267818502de05d4019c08d006500a63b484410b0200440e18579094618143c482ad104202e4456808700521cc205cc00308821da42c080b8810f16040e185790022128c3b484410006021c1f980b98ece05e405b40878b0201e64008992802301e400887890e961d0c40c89ea802301e4a8585810022217c05c401180221df405d808700f20a0ca858581000602543a9885f0882553405b812d01de06143b382c30d9207b43658393049d004603c853301960044066837c819701e41418003058604b43a240bb800601e40988a56810f542c07640798b0203342bc80112a1602dca48825d04be002c365848f01a6021c03c833708bd021e10583c280f31b04ad094a101d601e2008d50b0b02032c09880e70386000c08780ed002202dc3fc80bb01a6021c8f1820b1119021e043904f06161cf2087c003019604dc2c080ed0022091406980cd012a02dc0bb827d1cc61e143bc878f0e560a545ca40ed8b02264a065d50b0b02264c07385812a1606442c0950b020a117c07580cd016e1bcc065869f080e065c3ed8e670c1a4fa417640cb8b02542c04a80e7020a043c210845f01d615e406680030d3618c44ad8e7d01da04b406582be821f02dc379888d08be03ac00187f907b23a3463c8a31209e07346fd41058b02054a065c41b039a0a1454780cb0329039e3b4830081cb1a4420382ed09fa24da067c003019a20d42a7874d28ce1e8427085f2815f18fc12d4095801201f601a80558412034a019c0030ed211042678a1f0dc1002601980550006002403e83a7012a034c105827d04c102560048003269202da03ec07d12de002203ec3b100aa00cc05b80d304160982004c0550ffa00cc03e88070c860254004407d80fa01540198013019e22841b980030ff602dc05786d70d3e197c6dc85010ff21bcc22087bd08660862067c0b100fa000c02a87fd100e1f4405c843b10621ac417182e7161a043a05cc0b707b102c604c80b8810f0c2c446407daa1600cc04380950c8601f40d4818b0fea0f7c88c409583fe22cc402408780fa01543fd80332a16034c2b68919005e082c37986d70d3e117c27e834a81074a34223924e80fb542c05b4055817a015414780b680ab015403e950b0d1901f604180bd00fa01543f980870c2a1a340249349100e1f440bc80350aba039c3da80f906124172043c43f022600d401984c9046e1da407c846b012a02c4043874d0e8e04143ba8235067a208c32d87b1045a190c0f289be810f1e8404380b68163129c3208182812b1dec15a80b6810702f403e80cd01ca020c83580b6810700cc32080bd00aa1fcc08984a70d6e155c346855d097a01249a48407100e1f44979407d806601540e180bd0d1a1fcc039c6b102ca09c2019c033017a4ea43f98055812a1592019c0d3010600cc02a91e9000602dc3fe8993037e082c3db80b110be246422f868b04fa223403e80cf02b2050c2aa81a100e605c431b82511d26043a0b8c2c70a32064a0acc099026628440ea91f280fb223413e83c308be03ac4c98919019a0b1c0ea815900fa1b04098817082b305649cd95a1294201e20acd2031132481a058c08300aa082c3db80b70de600cc4c981bf23d219f405883c329b226144518db90502000c18282a9068a038c19841118d8a117a058c08300aa1edc05b869b14ca1f5ca6c898b109609f43f8408380aa082c36b4055806610ec024824680671ff4131869b0e6600cc3b289e900aa020c1f583c10d361ccc1f58831009210ec3e888072a1611846f880b105ce043a02ac83100921f44403824b02b201542bc846111560444521810880ab00d407c805508d64172131c0b70ff2034c105846e84c31b5c379869f0fb6259211dc3b3272e187a09ec04928fd02d605a813c844f3d7c0e390c483ef07ac05041f5800605120eecfa1000649bc13a91cd06b24b4c0c492f7292209bc91241d9a58e405428a8ae48327064c7a241af85124b220d1c2091879017602e92c11ee212ec959405d80ba0e3c0c492e480bb3e0402e8f90827b04f49624193a402062490641738be2129a0b6c355053504f697481891f2904e689a81bb1f2902d605a845909723dda05ad2b909823e1a03bc79f08c60bf2001c077016a)))) (q (q (ReplayFast.packedGroup 6 0x44ac22c913883df22ac24741e58006003c46b41dda6264b5422c92f883b7056c17e41d5840a250a0b4c2f702d101762ad8519003100be02e802f00ba07547b984591f05075e0018b5d0a42050a030c4b500c1075602e84b909824ad2027c04f09ed073e912909105aa4cba0e2c0210165070e2fd888904ad06fe37e93888167040c07740098166002205cc0b9001104f609e8008835f0bc400440af815e0022067c0cf001106b611080088117022c004411d823a00220d1c2290011068618e8008833b206c00441998b2200220cbc573001106560eb8008832707140044191898e00220c7c8710011063626f800883171b9c004418786d200220c2c9c70011060e331800883030894004417ba6ba00220bcc6eb001105de168800882eb380c004417194e600220b7cf07001105b61b2800882d34b740044165a15600220b1ce71001105860d6800882b332a4004415796d200220a9c5c100110536aac8008828b56440044137a94e0022099d437001104c69f68008825b1a5c004412b8d520022090c6a70011046e3168008822718ec00441118c720022087c6330011041e33f8008820b18fc0044103905e002207bc82b001103ce419800881e315d400440ef8d7a0022075c6bb0011034e35c800881831ad400440bd8d66002205bc6af001102c6356800881331a0c00440878d02002203cd535001101ce00184d908c6050a034c699001101562a0870b0181014e0048577286e1a0457988bf0a6e0104ab940358c420022018d31b001100b601a802d006203da01aca3104f205ea018c26904ee3cf200dc6d11c0a3a3200bc43b045500260398055006a002400b883105b601a400d8c05031606a41ee911e803701a4004807300aa005c06980bd033a1da4018950b00360a040b2862f00a619b2034c055006a25bc00bc9930013034c04c8055006a00440048073017a054c001819d084a01e43798069034e021c00b865f016e4d9410d869e802f015401a80110012000c04c8069034e163c2128087002e054c03c845f00e61bcc05e856717fa1a7c0a681870fb6101c30682ed126624ec4c38883269e399c3d980e308e2173c856814280d3015401a8099084a054c03c8db900e61bcc00480bd07860a0402980690cbd014e20c87fb00a501e602a8035084a01cc001883108760b8c6c180790149026602a80350022000c04c883105c6542c05280b10bbd026604c8073017a19f402a80350012054c37987f90cbe10cc1978d5f26ca055c4c2887911823b1434f869b0c6203ac0c383890fae299408883c281d7015401a81f1016207ba04cc15300aa00d46c1868b00e61bcc008800902ee03bc42f845f078603ac34f869b037e162c318875b01c2155413e80b10132095428c91f481d7015401a845f01d61a540cb87db1cce21fc43e8883109a23140c083b1043903be0a98055006a360c34580730de602f40018db92af626144c58879109603bc34f87db1cce038c327827d0c1a1fda077c055006a360c0a98db900e61bcc219868b001205dc05e80030d3606fc2c586310eb609342208769065a133c3b38869004e04ac28b40b78b1e18c40b185cf13c61eaa039c0b700aa00d441883eb00e501c60388a2281db004400187a10f3e050c0a2846300ee04ec297863d0a5903a600187171485039e4bb800b215d03967d5931d09724c02065c00302b5019676b80418006010403240c9aa5637ec3d040c580923ec2060c2930ac502ce05980ad273102fe37f89f2812b18d4318809481771cac4b083aa805f131425984bf1edd007e09a81ae8033007c5ad801916e62c9c01a8ccd005d007e00f80bb0522081c59340bb806a02ec0c78b8c81772c9c01a80bb16d64dc45c9841329ba262c49483150a9a11a205dc32f076e02ec5c983e3164d02ee01a83f508d20fec59340b989da3c1a03dc00325da04d497e8ed700cb011c0a24033858600a62d0802900662d1a014c02908d201945a0803500f6153459b407b8cea00d40748207160a33341c88b3480cb00d4014958f08d100a63268b39006a00a459a8ccd160a081c0744029806a00a458280e900662d1c9b2898b12520c540c78b408067019401a4029806a00a40328b4680530f2430c8029006a380c46980e8805300d43d987b91ce22d1a010c0210c4200a2010c0290aea20bc00880cd0aa200849f680651c06012421d950b0eae1de48de87730fae4aac019867f294e0324309857305221824103820f031a2c9c58e8b29089a0392019c5750022058409e804901f203342a8803300f6081c14883d5136204cc08380b9105a031443040b9971603ac5a6407b964e2c74594844d166203a459582f70ce61a5427e87390b5100ce10480bf023603040818c8d0f7a1f4482e4021802200a407c8575019a01f4064816d0066085410482c5009e068c49581cf0ce613f4010834106d603a403d82c7017218d414e907280f70d043fd816d189a1ef403d86e90c6a0a743e8908c80f7161c25e858480670044014857500fa03240b681b101f2033400f84f700f600cc17b861700422d943e89077211a08a48494021819220bc00880cd0d060084a8b80b98cc61ba4203906e80fb12d4148407b89ee03ac58e820b102d00ce008802901f220bc066803304160844581807b0c6a0a74847407b802200a427b80f9105e033433186e9080e) (q (ReplayFast.packedGroup 6 0x662020c105012a00dc06584590a1e1444002900b03c204a4898820320fd00e6008800316ba52343cf4037820a040c04a8011000600dc0ad845925f900de08281030dea1dbc4b081848053000c0088095020a076c08284590022025401481d700f500ce019845909823d82019cf5f09724a02014c01d0022000c0a1893500220074032800302861ddc00280230052116425c8f790e5a150438580331e5e08c4377837901ee03cc084890104e6099c1858f5f1e8202143b587a5021900ce0088dfd03e900a600880650006008c0fa80291ede09d46fe9194805300440328003004607d43bb80050dda13042878f8901ee1f4408480290556086c79894e50072259c4b493bf05ca12043dd824080531c647a18dfd0429008e011845909823d4a011cf510972491200ec023003900960e390dc803b04140088003005200740a1802509c21e843cd80f306a20f846644025815e000c0088143003a00a4012810f0222041407f80330bca00dc4508a3d0376089c7fd9114806f000c008814303ea0f841ee80f3086e1e740c5952506a206740b581c704de42d2019c0030022050c0fa803301e61e743d083511bfa045a019c01107c228f40198ffb0376445a019c1c703a2431a00ec1050022000c0fa8143003a068407987a11bfa40bc001822e803b0444082817f006602bc00881f5004a0444082801d008e035451e8f631e2e089c287815e803b00cc057801d078a031a00ec033002207d40018143015a02bc088806f004e00743e88957006d0076067801c806f0f9c0e48f1c806704141f04029822204140bf8025000603fc0148f150452179485d84e1217d00a6012810f020a004400180ff00521e842708033006e179402081c704450106008800307c228f491c40378006071c11183e1147a48d2019c011000603fc7aa8f510a1e1bb401b823a8053044400180f701e602bc3e8802912ae3d6a014c1c7015d00960128105022205fa012c0af004600440fa802500460044001802901e6062c3d0814309c2049c056819d01bd00a6011810507c201d2012c023021e041404f8264804713b4008800302061e82002c0330046009405a806327be021c76b8047137600a400280ea8053015c012802300524ba425d930a8053015c01184c5012100160128033004602d403193df010e3b5c023804b21da015c0028041010212e480581190f2200a2040d2e92022437c0fe81c7022a2ca45818407012a14ea031c0570066008c01280b5000a027425c84bb26160204053812b00c6231a053c02500460392040c09d020e02040128057097212ec985811b0a76101c01180b50066223c86f8113038e2c4204ec0570066008c01280b525d21314048888f21b2071c0a281a280530b0c14b8028810300cc03c8023004a02d4002804103fd015e0198023004a02d40028f871f2a12cc0488057008207fc0324063808e42bc76b828b0a450106095806503ea01042d78523215d015e0118025016a00cc7c38f9509660244447800500ae02747d5812b0eee3e9c2a080811e36018c781409d80ae3eac0118f87004a3e542598091006602d4002812b117a0206023809c80af008c01280b500664f7c0838152806700940118fa1262212e497b40258046001402b803305ae062401280f1001e0a42031c1fd165100960588121000a06c40e390e9213e16e428f80250ccd003e07880b102420254089848b091a1b3c366800d001e286202dc0f1012a044c28182048067008c019820f042500ce07880630046015c02d895900224d6c3c9811503f200ca031c063036203c40d14063911e02f4011805700b6004487781fd022a509a02dc959201612ec80d80bd2051015e078802300ae0b5c10986f91f3a3e1c00893df12c2041c02d81710ba614ea02bc0bd1f55009602581508047008c23980250572015c05e933280af009411e8022804b008c38b9491204e0dd401280a700ae02040ac87770f22018c0a187c9027213041018f22810302047ca838f2615029e3c78024810311cc0a7814a80af3c3c2609084804b009407f903d025a1c5c1ba8849000a18a402b80d30bd603ac02b80150cce03c428286cd0e55015e04380da804b008c0128011207a04dc38b8375292203c43bc8793003206dc17b80a916a10096a48871700463eac260921904d61cac37d8000804708b4a488193023a4894119805704de02042cc802324de43b4012870705660594874901d094e4f4c5c0944b29e21c248a09091039e016c1c18149014e070a08ec1930322001481e884900163b5c08e851f0265064ea48822d25a648140c986fb04d646720c9c7170e5506461168005025e4b4c81e902703224b14115814e83231e3c96f412f921604b40978193001a002c9dd8a4b0d96122c2de8190845702541158290845b3ddca748fa0825f04bc421418983124b4a115d12903763dda065c011019508a600180112179089686b845921a5088609581fe821b043426084b92579087687686fb05f9086e7a98f8705323cc210cc21904363e3c2598f988437131425d92ec84334c3c7cf84b925e908561338f3084230044077420f817a0b320c4d2f703123e82105c35d0f6e087a102c48b091a1b3c366800f0b2a0812104c0bd055d081609080b1001a002c2828ea0803b003c00e849701bd07fe0778187822604440bb818683e3) (ReplayFast.packedGroup 6 0x144368405b80062892021c04b0ec21d9402683390026040c034808b001e005c1ef8039021e1cdc00380cd103a096402d8421008501860018077027d016e034811f05622212025c00f002e040c034808b07be000c01c8013030200d40668199104a1e7c1fb83ef0e4e13b404d938911b20db40be8051027d010e0a281570ea900ae00180bf278a14bc00ec1cd027d005e00b810300d206040098175018a06fc21d8131009200d4066800f01de06340a29523027a4aac0578197289a03740bf8731073a03e47d98b6500563cb200bc103009205d406680ef021e04c415b80c5002601a40b6944d0e6222841ce839b0e02003c0c0843b255605fc05781bf0ede01ac13d90eb03664442009c10300d2003c02587290116016c00180170026012c066805b00061eb401c4013801e040c034804b0e52022c1d183df00b6060401a801300620fdc1f7817d039a106c0d28039001e007427084ed1b8a035c0638290802700d40e6804b0e4e016c0018013020603343ce87290dba010c12c8069030200d40078039003a05f4758405b801e0184081806900961ca4045800f0092005a027c00f00c1012e0a280cd02061e840018049001e01f201cc0cd016500ce42393c50d85003e010800f016500a60148033200e12ec77e4033898a12cc77d4029a01a402425c8efe804f076498c4013820603343d0879d0e522792007c145002600cc01c804b0206009c0078028809704140314039812a04140c14033812a041481e81b10346004c0818021003d00a600981050206012a007c105001e1e044574027820a044c02d814514a1004e0108103004e07ac09e8013020a051402e804e804f025400981eb027a1ba4082818f027a4bb4203804e802700440ab8075020a025401481030072044c0088003028a077c049808d03ce07840f5801302a6195432c8e8b00f6020403485e30066009c1f883f7023d00ce3d0879f0e5e00cc0ae87010eca013498a87af06dd020644c931680f70044001837105421e8477180d910c627ba03ac10302260044001802903d604f40498013012a1f4406480010c224984139929e806700cc3f581dc8053051404a8011020a044c00181df0052075c081801e80e307c4899406f9baa03ea035c97f040e31543db8c5a808f015c322400d801a42b402b81f5008e0e8436793f52306000c0a1806f015601a4291400d80d607841d6807100760034001803511c501c69f2806ba39e0bf2032c1450521018e10482fc80af040c010818680974c5c97e84b91f4900ce0199298808b0754148403980da00e2020c0110006240a01bc011044100ce94284592521009e1b7837108424d32011c06b0e3207ea009c0110006041404a811300260104011804500ca228401b81e713b6270c019802703321ddc0414027804e1c4c025403380220194001928b0066111c92640339142000c0138715241209b492640278e56520c37d80271b9e00ca01bc105006d011608981050022000c031805703c2008c02080130226025408280031142032c9248071008a01a40818c5f0b5a080c2a1912080e3010445080230026044c04a8105000649240228069028a040c62f85ad0a32359c48d8d4280af02540144023804605ec32980b70115008e01180950052008c020801300220414089800303ce078402b8063828a077a02bc0032492011494280570e0a12448cd40579142004400192d500ae1c043cd87a1102a03dc18c8e531201015e139919a808b111c9424023808222840098113020a004400180650046079c0f080bb0dee373c37d8027035a00ce480919f251209cc9254027813203dc5424023820a004404a81d70226019402080130006008c01980270176087402b40278022044c0828065002602540eb80030046010401981f5028602b40cf819b004e011402bc27904e63cba025c7d70331010608281eb006f044c0018011028a077c04a802903ae040c09a4029820603b2009c113012a0414008800308e6116426080370196010429a91870a52004c0f581e3004600a474583d707a6069c1c6865104360a92009c01108e600dc020819d09f614d406a80d10be614a48c38105012a032c26084590006004c0118f6100e211cc008915d05f9004e08980950022000c04681e703c204a422e81551d1651a41f883f707fa092400984551b8206ac152820d047e072c20a8d211a46025c69340418082041404a8113006e032c22c8473002206c4001804b05fa3b0c92a81eb011a079c0f0809325220894897844702921e84450810101ee09cc13683c703ba469c9088d1f1cee1c148ec404b820a0254089803701961164239801100ae018c025807507ae00a2025c21d1d12012c395407580c607a40828459006e025408980cb0082015c26084730006086c55b8497005222647544063820a116404a80cb08e6000c02b802309823d84031807184e63cc2031c041020a116404a8113019611cc0018057004622842608f61088e359c00881f5028602b46e1804500c607b4790807513060dec0388f4280eb041422c80950226032c0208057000600440a181f5015a11cc01188a109823d842238d67008a018c10e80ba80c73594071806f004e066c2d3898280af07ac0f380570dee373c37d800303d653f408980950022055c3089295235a09cc92c4057820a1cac4b0804b8e26))) (q (ReplayFast.packedGroup 6 0x3c00883e1147a0012004c0790026006400080f30f06003c02b800b03962264006801100060504020853500ce00fc0f28291043e250c10582f725b600242899004803300440068017003e01e400980570016072c00b8011001a2264084800f01e605141058290802f0044074801380f200c400680110006004c0a182fd25fe17d40cc401382060002006c1450022000c0818035000206e417a81ee801701e4007812d006e006a002c017000a4a3c00e929c800b07cc0159292800300440778007001e004c00280230016000422c800f0bf2003400c8b6d2425006600280230002002c22c92fd238a46c4001826724b50036002802300160044000845925fa0034010400b803200140118001004a002c07f92bf20f2017c2a18569123a503401385d10bf2128438692e2804b000428c80168047003c2fb8012800300440019263000a4c5c8e2800100464a849e082672435008e0088005262e4714000800304e6498a005c01103fe001450e800f0c8a062c02982910bf2002c22c92fd0042072400693f921b5002e00881ff000a287400786450316014c50882910bf2000c927800b039200349fc90d48017001496c91c52342002c9e08267241500860018473042213b4002800b08b247149e0925b2426099c8d8400ba52e1164946400580160014010806d230a004400181670f3d00860078013001e00440028023025a05dc010802502da0a42012c079001e06cc01490da804304b40078021000a008c0b68291036606f401240299bae23f2012c079002200a4033802d08b2438c01e8024805b23f486a40298022000c0a0803b002e009422c854320f10096008817700f2003c87192a11bae07da010c005001600660088019025a05dc0b68a108033003c009400b805a0016010802900963e647d280050e2e051409a805727bd00160258fa51f32002c0128f8f207a012c7d2800b1f3200947c7837500963e94002876f1f5a3e6401c8f12800b012c7d2800b1f3200947c780331efe0014287804325fe1dec08581430031010e014804b1f4a002c7cc80251f1e17d44064025892a009409a817727bd002e0258fa5005237447cc8087008604d47c786f9001600942f6812d0cce13fc16040438052021c023400b801600940968177077a010c303404b801e0224032404782e603aa01cc545002d00a6010821904a600a401c9317098a3e9201cc21904a64ca4014d03d025a05dc060808727bd008e01180212271008e014912b0046451401c802922563924174812f1e4e12e48994039805244ac2a88039228a1be40239133096612e489f8f27282605dc0254047a28a00e4014912b0aa2002e424903d001605dc76b4039805244ac011c551004603ba014c029228a11cc2a884c100e2059c793402980723c9c8a2804709ae44cc014914d0ef6444c0e9876f229100a602c80290a0e45142a0870b00aa0704092811911ee444c7e1938522c20ffc884404782de00a201cc02901724512014c55101de00a42398551007245140b38070807313b48a240299e4e130401c80ff0006003c889829103a64524014914509ae44cc03f81470ede453201ccf2702463c9c26080190a1e45240148017228a135c3b791330a824532019d3df02ee039a016c00f014500a62a880ee804713848a2400d876200fc01e800f0006029400683a3147a008c12187d8804b003c0198027007212540108025006200b2012c04d004a1be43638027092a008401480470aae11a40a68720809b00949ef80270b6e011c37481630aad009601380250096017400b4025892a008409d800f0c8a0bf42dc8f93004a012e0138039808e00e2012c0250521004e009801a808f101c00b4027801e009c00d40439476262201cc6e920d6155a019c03100f2028a018c00f008d00be00780a0805b13c40174017804e00b402481c50206003c00b843b08461912016c145001e08041484027820600840ff401b8c8a01e2009c01103fd002629a80270001001e0188009002e004c0818069019a003c00180070ede0f842ee801b0ea2397405c802c8037003c08180690302002400b80070e52022c1f0817f019a006c077402b8a8a418a00ec5410a8e419200dc10f09da06a41df4007801e040c03480090006005c0098035000e05841ed8af90035001e0018103019a1e7c3b2872f00261cdc00380690012005c01a881d003a021c3a487510e9a03d411c84270f5e0a3200ec02b0206000c0098069030200d4066803309c61bfc297801d092500ce015800f019a00d40818013002e0024001879f0eca043c001807305fa381487b83e10da100ae0018103019a1e7c3b280690012005c0098181006a003c0bc80c1032a00ac0198217035e038470283db0da100260048031802e013a004c1030026002438086cb006a033401c810f0e52000c12588ab0e9600c487b8747001e0a4403481030006043c00b80130e6e06040668943043e030c1ae86730ff60dcc4828a690f6e262c4c789290a1100c6001879f05fa018457691ba8013004c0018069020600e40878017030200d4066800f01160f7c02587610eca1dbc0268339008600c41f7806f0f5200240a18737000e073403b81b509250026081800f002e0f7c1d18035019a522c047805101fa04a400480af1472250a028c10300d200d457c800f002e0f7c001801300b6) (q (ReplayFast.packedGroup 2 0x12407980a5001e001c435817500621f948db4001809e001c03c801300ae0034005800f0396226400c800101e6000c9a682870522082c10f804502d2250a001c0790026005c00c800902520014000803b005e0054007878308ea015c00581cb1132000c0a280de8007003c0018d911d51001600080f30eee) (ReplayFast.packedGroup 0 0x1c50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38251 : (runProg 6 (evenMask 217) (s38251,get4 s38251 0) p38251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3180 u64 64),Z6994,(R u1 Z4 1)⟩,⟨(R Z696 u13 13),(R Z4135 u78 78),Z7589,(R Z696 u13 13)⟩,⟨(R u93 Z1496 93),Z5015,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2238,Z6127,Z2238,Z2238⟩⟩,⟨⟨(R u20 Z157 20),Z3465,(R Z7144 u64 64),(R u20 Z157 20)⟩,⟨(R u29 Z1044 29),Z4451,Z7688,(R u29 Z1044 29)⟩,⟨Z1737,(R Z5152 u78 78),Z1737,Z1737⟩,⟨(R u109 Z2357 109),Z6442,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z354,Z3653,(R Z7314 u52 52),Z354⟩,⟨Z1200,Z4704,(R Z7790 u64 64),Z1200⟩,⟨(R u109 Z1906 109),Z5552,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2555 113),(R Z6725 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z509,Z3866,Z7512,Z509⟩,⟨Z1376,(R Z4860 u103 103),Z1376,Z1376⟩,⟨(R u120 Z2076 120),(R Z5753 u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2876 120),Z6848,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 (R Z3259 u125 125) 127),(R (R Z7026 u52 52) u64 64),(R u65 Z30 65)⟩,⟨(R u16 Z791 16),(R (R Z4159 u78 78) u103 103),Z7616,(R u16 Z791 16)⟩,⟨(R u93 Z1531 93),Z5049,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2257,Z6194,Z2257,Z2257⟩⟩,⟨⟨(R Z191 u84 84),Z3534,Z7177,(R Z191 u84 84)⟩,⟨Z1117,Z4526,(R Z7711 u64 64),Z1117⟩,⟨Z1791,(R Z5185 u78 78),Z1791,Z1791⟩,⟨(R u16 Z2450 16),(R Z6510 u52 52),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u16 Z370 16),Z3691,Z7353,(R u16 Z370 16)⟩,⟨(R u120 Z1237 120),(R Z4756 u78 78),(R Z7816 u64 64),(R u120 Z1237 120)⟩,⟨Z1956,Z5601,Z1956,Z1956⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z547,Z3990,(R Z7530 u64 64),Z547⟩,⟨Z1404,Z4892,Z1404,Z1404⟩,⟨Z2154,(R Z5826 u103 103),Z2154,Z2154⟩,⟨(R u120 Z2892 120),(R Z6869 u52 52),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R Z7089 u52 52),(R u65 Z65 65)⟩,⟨Z908,Z4318,Z7640,Z908⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5106 u78 78),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2289 u124 124),(R Z6270 u52 52),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z262,Z3572,Z7235,Z262⟩,⟨Z1143,Z4567,Z7741,Z1143⟩,⟨Z1831,Z5455,Z1831,Z1831⟩,⟨(R u49 Z2490 49),Z6571,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3732,(R Z7383 u52 52),(R Z403 u80 80)⟩,⟨Z1315,Z4806,(R Z7848 u64 64),Z1315⟩,⟨Z1983,Z5653,Z1983,Z1983⟩,⟨(R u120 Z2763 120),Z6808,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z573,Z4031,(R Z7546 u52 52),Z573⟩,⟨(R u20 Z1424 20),Z4957,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨Z2979,Z6918,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z7118,(R u1 Z102 1)⟩,⟨(R Z985 u84 84),Z4380,Z7664,(R Z985 u84 84)⟩,⟨Z1659,(R (R Z5130 u78 78) u103 103),Z1659,Z1659⟩,⟨(R u109 Z2322 109),Z6382,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3617,Z7269,(R Z299 u78 78)⟩,⟨Z1175,(R Z4625 u103 103),(R Z7767 u64 64),Z1175⟩,⟨Z1858,Z5488,Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R Z6651 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z472,Z3773,Z7496,Z472⟩,⟨Z1348,Z4832,Z1348,Z1348⟩,⟨Z2045,Z5712,Z2045,Z2045⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6830,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z600,Z4084,(R Z7566 u64 64),Z600⟩,⟨(R (R Z1465 u84 84) u124 124),Z4985,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2211,Z6058,Z2211,Z2211⟩,⟨(R u127 Z3042 127),(R Z6965 u52 52),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3196,Z7002,(R u1 Z18 1)⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z4143 u78 78),Z7595,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1502 29),Z5022,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2242,Z6142,Z2242,Z2242⟩⟩,⟨⟨(R u20 Z161 20),Z3500,(R Z7151 u64 64),(R u20 Z161 20)⟩,⟨(R u93 Z1082 93),Z4470,Z7694,(R u93 Z1082 93)⟩,⟨Z1756,(R Z5159 u78 78),Z1756,Z1756⟩,⟨(R u109 Z2363 109),Z6458,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3672,(R Z7319 u64 64),(R u16 Z358 16)⟩,⟨Z1204,Z4738,(R Z7797 u52 52),Z1204⟩,⟨Z1925,(R Z5560 u103 103),Z1925,Z1925⟩,⟨Z2575,Z6735,Z2575,Z2575⟩⟩,⟨⟨(R u15 Z513 15),Z3875,(R Z7516 u52 52),(R u15 Z513 15)⟩,⟨Z1383,Z4866,Z1383,Z1383⟩,⟨(R u45 Z2089 45),(R Z5763 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2880 120),Z6852,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u120 Z3292 120) 127),(R Z7030 u64 64),Z35⟩,⟨(R u16 Z795 16),(R Z4164 u78 78),(R (R Z7622 u52 52) u64 64),(R u16 Z795 16)⟩,⟨Z1553,(R Z5091 u78 78),Z1553,Z1553⟩,⟨(R u60 Z2262 60),(R Z6210 u52 52),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,Z7203,(R u1 Z200 1)⟩,⟨Z1121,Z4532,(R (R Z7722 u52 52) u64 64),Z1121⟩,⟨(R Z1813 u103 103),(R Z5423 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2467,(R Z6530 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z380,Z3710,Z7357,Z380⟩,⟨(R u120 Z1247 120),(R (R Z4760 u78 78) u103 103),(R (R Z7822 u52 52) u64 64),(R u120 Z1247 120)⟩,⟨Z1966,Z5608,Z1966,Z1966⟩,⟨(R u120 Z2666 120),Z6793,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z561 u79 79),Z3998,Z7534,(R Z561 u79 79)⟩,⟨Z1409,(R Z4908 u78 78),Z1409,Z1409⟩,⟨Z2159,Z5845,Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z6876,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,Z7093,(R u65 Z69 65)⟩,⟨(R Z930 u84 84),Z4335,(R Z7646 u52 52),(R Z930 u84 84)⟩,⟨(R Z1628 u64 64),(R Z5113 u78 78),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2294 u124 124),(R Z6290 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z269,Z3578,Z7241,Z269⟩,⟨Z1147,(R Z4589 u103 103),(R Z7747 u64 64),Z1147⟩,⟨Z1840,Z5464,Z1840,Z1840⟩,⟨(R u49 Z2505 49),Z6590,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,(R Z7391 u64 64),(R u1 Z408 1)⟩,⟨Z1327,Z4815,Z1327,Z1327⟩,⟨Z1998,Z5658,Z1998,Z1998⟩,⟨(R u120 Z2772 120),Z6813,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4050 u78 78),Z7550,(R u16 Z577 16)⟩,⟨(R u60 Z1429 60),Z4961,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2185,(R Z6006 u52 52),Z2185,Z2185⟩,⟨Z2991,Z6948,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,Z7124,(R u65 Z116 65)⟩,⟨(R u20 Z991 20),(R Z4390 u103 103),Z7670,(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5136 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2329,(R Z6398 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z310,Z3632,(R Z7278 u52 52),Z310⟩,⟨Z1181,(R Z4643 u103 103),Z7771,Z1181⟩,⟨Z1862,Z5510,Z1862,Z1862⟩,⟨Z2522,(R Z6666 u52 52),Z2522,Z2522⟩⟩,⟨⟨Z483,Z3817,(R Z7500 u64 64),Z483⟩,⟨Z1353,Z4839,Z1353,Z1353⟩,⟨(R Z2054 u56 56),Z5720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6834,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z607,Z4095,Z7570,Z607⟩,⟨(R u29 Z1477 29),Z4992,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,Z6074,Z2215,Z2215⟩,⟨(R u60 Z3055 60),Z6973,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u125 125),Z7011,(R u65 Z22 65)⟩,⟨(R u16 (R u15 Z783 15) 16),(R Z4148 u78 78),(R Z7599 u52 52),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1506 29),(R Z5029 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2246,Z6158,Z2246,Z2246⟩⟩,⟨⟨Z176,Z3506,(R Z7158 u52 52),Z176⟩,⟨Z1096,Z4514,(R Z7699 u52 52),Z1096⟩,⟨Z1762,(R (R Z5166 u78 78) u103 103),Z1762,Z1762⟩,⟨(R u45 Z2393 45),Z6474,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3680,Z7340,(R u16 Z362 16)⟩,⟨(R u20 Z1213 20),(R Z4743 u103 103),(R Z7803 u52 52),(R u20 Z1213 20)⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6745,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,Z7520,(R u15 Z524 15)⟩,⟨Z1390,Z4871,Z1390,Z1390⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2884 120),Z6856,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u120 Z3299 120) 127),Z7065,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4170 u78 78),Z7630,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5095 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2272,Z6238,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z232 65),Z3551,(R Z7209 u52 52),(R u65 Z232 65)⟩,⟨Z1128,Z4546,(R Z7731 u64 64),Z1128⟩,⟨Z1818,Z5436,Z1818,Z1818⟩,⟨Z2475,(R Z6546 u52 52),Z2475,Z2475⟩⟩,⟨⟨Z386,Z3716,Z7365,Z386⟩,⟨(R u29 Z1266 29),(R Z4766 u78 78),(R Z7835 u52 52),(R u29 Z1266 29)⟩,⟨Z1971,Z5612,Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z6797,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,Z4008,(R Z7538 u64 64),Z565⟩,⟨Z1413,(R Z4912 u78 78),Z1413,Z1413⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨(R Z2942 u125 125),Z6887,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3339,(R Z7101 u52 52),Z88⟩,⟨Z934,(R Z4340 u103 103),Z7652,Z934⟩,⟨Z1645,(R Z5118 u78 78),Z1645,Z1645⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6354,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z277,Z3593,Z7250,Z277⟩,⟨Z1155,Z4593,(R Z7753 u64 64),Z1155⟩,⟨Z1849,(R Z5473 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2509 113),Z6610,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R Z7397 u64 64),(R u65 Z441 65)⟩,⟨Z1331,Z4819,Z1331,Z1331⟩,⟨Z2030,(R Z5682 u103 103),Z2030,Z2030⟩,⟨(R u120 Z2776 120),Z6819,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4070,(R Z7554 u52 52),(R u16 Z582 16)⟩,⟨Z1440,Z4972,Z1440,Z1440⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨(R Z2995 u124 124),(R Z6953 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3427,Z7129,(R u65 Z126 65)⟩,⟨(R u20 Z997 20),Z4404,(R Z7675 u52 52),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5141 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z332,Z3639,(R Z7291 u64 64),Z332⟩,⟨Z1190,Z4656,Z7777,Z1190⟩,⟨Z1866,Z5527,Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z6682,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z495,Z3824,Z7504,Z495⟩,⟨Z1357,Z4849,Z1357,Z1357⟩,⟨(R u120 Z2068 120),(R Z5727 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2868 120),Z6840,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4103,(R Z7577 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5004 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,Z6090,Z2220,Z2220⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z6977,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3244 127),(R Z7016 u52 52),(R u65 Z26 65)⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z4154 u78 78),Z7607,(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1510 29),Z5037,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 Z2252 60),Z6178,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z185,Z3528,(R Z7166 u64 64),Z185⟩,⟨Z1108,Z4520,(R Z7706 u52 52),Z1108⟩,⟨Z1786,(R Z5173 u78 78),Z1786,Z1786⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6490 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z366,Z3686,Z7346,Z366⟩,⟨Z1230,Z4749,Z7809,Z1230⟩,⟨Z1946,(R Z5590 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z6757,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z536,(R Z3977 u78 78),Z7524,Z536⟩,⟨Z1394,(R Z4881 u103 103),Z1394,Z1394⟩,⟨Z2145,Z5805,Z2145,Z2145⟩,⟨(R u120 Z2888 120),(R Z6862 u64 64),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3306,Z7085,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4183 u78 78),Z7635,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5102 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2279,Z6254,Z2279,Z2279⟩⟩,⟨⟨Z255,Z3566,Z7224,Z255⟩,⟨Z1138,Z4555,Z7736,Z1138⟩,⟨Z1823,Z5443,Z1823,Z1823⟩,⟨(R Z2484 u80 80),Z6562,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z398,Z3722,(R Z7376 u64 64),Z398⟩,⟨(R u93 Z1287 93),Z4802,Z7844,(R u93 Z1287 93)⟩,⟨Z1975,(R Z5627 u103 103),Z1975,Z1975⟩,⟨Z2754,Z6803,Z2754,Z2754⟩⟩,⟨⟨Z569,(R Z4019 u103 103),Z7542,Z569⟩,⟨(R u20 Z1418 20),(R Z4916 u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2177,Z5974,Z2177,Z2177⟩,⟨(R u60 Z2959 60),Z6896,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R Z7112 u52 52),(R u1 Z92 1)⟩,⟨Z979,Z4362,Z7657,Z979⟩,⟨(R Z1655 u80 80),(R Z5122 u78 78),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3613,Z7260,(R Z294 u78 78)⟩,⟨Z1170,Z4602,(R (R Z7758 u52 52) u64 64),Z1170⟩,⟨Z1853,Z5479,Z1853,Z1853⟩,⟨(R u113 Z2513 113),(R Z6626 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z460,Z3763,Z7492,Z460⟩,⟨Z1344,Z4828,Z1344,Z1344⟩,⟨Z2035,Z5708,Z2035,Z2035⟩,⟨Z2803,Z6824,Z2803,Z2803⟩⟩,⟨⟨Z593,Z4079,Z7559,Z593⟩,⟨(R (R Z1461 u84 84) u124 124),Z4981,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨(R u60 Z3007 60),(R Z6958 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R Z7136 u64 64),(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),(R Z4438 u103 103),(R Z7684 u64 64),(R u20 Z1006 20)⟩,⟨Z1733,(R Z5148 u78 78),Z1733,Z1733⟩,⟨(R u45 Z2337 45),(R Z6426 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3645,Z7310,(R (R Z350 u79 79) u103 103)⟩,⟨Z1196,Z4676,(R Z7784 u52 52),Z1196⟩,⟨Z1870,Z5537,Z1870,Z1870⟩,⟨(R u113 Z2551 113),Z6719,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z505,Z3858,Z7508,Z505⟩,⟨Z1363,Z4853,Z1363,Z1363⟩,⟨(R u120 Z2072 120),Z5736,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2872 120),Z6844,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4130 u78 78),(R Z7582 u52 52),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5010,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z6984,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3181 u64 64),(R Z6995 u52 52),(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z729 15) 16),(R Z4138 u78 78),(R Z7591 u52 52),(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5016,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2239,Z6130,Z2239,Z2239⟩⟩,⟨⟨(R u20 Z158 20),Z3467,(R Z7146 u52 52),(R u20 Z158 20)⟩,⟨(R u93 Z1070 93),Z4452,Z7689,(R u93 Z1070 93)⟩,⟨Z1749,(R Z5155 u78 78),Z1749,Z1749⟩,⟨(R u109 Z2358 109),(R Z6447 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3654,Z7316,(R u16 Z355 16)⟩,⟨Z1201,(R Z4733 u78 78),(R Z7793 u64 64),Z1201⟩,⟨(R u109 Z1917 109),Z5554,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2556 113),Z6726,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3868,Z7513,(R Z510 u78 78)⟩,⟨Z1380,Z4861,Z1380,Z1380⟩,⟨(R Z2078 u103 103),Z5754,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2877 120),Z6849,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R Z3260 u125 125) 127),Z7027,(R u65 Z31 65)⟩,⟨(R u16 Z792 16),(R (R Z4160 u78 78) u103 103),(R Z7617 u64 64),(R u16 Z792 16)⟩,⟨(R u93 Z1533 93),(R Z5088 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2258 60),Z6198,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R Z192 u84 84),Z3536,Z7183,(R Z192 u84 84)⟩,⟨Z1118,Z4527,(R Z7712 u52 52),Z1118⟩,⟨Z1799,Z5418,Z1799,Z1799⟩,⟨(R u16 Z2453 16),Z6514,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u16 Z371 16),Z3694,Z7354,(R u16 Z371 16)⟩,⟨Z1241,(R Z4757 u78 78),(R Z7818 u52 52),Z1241⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨(R u113 Z2616 113),Z6774,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,Z3991,Z7531,Z548⟩,⟨Z1406,Z4896,Z1406,Z1406⟩,⟨Z2156,(R Z5830 u103 103),Z2156,Z2156⟩,⟨Z2893,(R Z6871 u52 52),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z7090,(R u65 Z66 65)⟩,⟨Z926,Z4326,(R Z7642 u64 64),Z926⟩,⟨Z1606,(R (R Z5107 u78 78) u103 103),Z1606,Z1606⟩,⟨(R Z2291 u124 124),Z6274,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z263,Z3574,(R Z7237 u64 64),Z263⟩,⟨Z1144,Z4571,(R Z7742 u52 52),Z1144⟩,⟨Z1833,Z5457,Z1833,Z1833⟩,⟨(R u49 Z2492 49),(R Z6578 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3733,(R Z7386 u52 52),(R Z404 u80 80)⟩,⟨Z1321,Z4807,Z7849,Z1321⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨(R u120 Z2764 120),Z6809,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z574,Z4032,Z7547,Z574⟩,⟨(R u60 Z1426 60),(R Z4958 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨Z2982,(R Z6931 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,Z7119,(R u1 Z103 1)⟩,⟨(R Z986 u84 84),Z4382,(R Z7666 u64 64),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5131 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3618,(R Z7271 u64 64),Z300⟩,⟨Z1177,(R Z4627 u103 103),(R Z7768 u64 64),Z1177⟩,⟨Z1859,Z5494,Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R Z6654 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z475,Z3810,Z7497,Z475⟩,⟨Z1349,Z4833,Z1349,Z1349⟩,⟨(R Z2051 u56 56),Z5715,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2817 120),Z6831,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z601,Z4087,Z7567,Z601⟩,⟨(R u29 Z1469 29),Z4986,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2212,Z6062,Z2212,Z2212⟩,⟨(R u127 Z3043 127),Z6966,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3205 u125 125),Z7004,(R u65 Z19 65)⟩,⟨(R u16 (R u15 Z780 15) 16),(R Z4145 u78 78),(R Z7596 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1503 29),Z5023,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2243,(R Z6146 u52 52),Z2243,Z2243⟩⟩,⟨⟨Z163,Z3501,(R Z7152 u52 52),Z163⟩,⟨(R u93 Z1083 93),Z4471,Z7695,(R u93 Z1083 93)⟩,⟨Z1759,(R Z5160 u78 78),Z1759,Z1759⟩,⟨(R u45 Z2383 45),Z6462,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z359,Z3674,Z7325,Z359⟩,⟨(R u20 Z1206 20),Z4740,Z7798,(R u20 Z1206 20)⟩,⟨Z1928,(R Z5561 u103 103),Z1928,Z1928⟩,⟨(R u49 Z2587 49),Z6736,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3876,Z7517,(R u15 Z518 15)⟩,⟨Z1384,(R Z4868 u103 103),Z1384,Z1384⟩,⟨(R u109 Z2110 109),Z5768,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2881 120),Z6853,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3293 127),(R Z7033 u64 64),(R u1 Z36 1)⟩,⟨(R u16 Z796 16),(R Z4166 u78 78),Z7625,(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),(R Z5092 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2264,Z6214,Z2264,Z2264⟩⟩,⟨⟨(R u1 Z201 1),Z3543,Z7206,(R u1 Z201 1)⟩,⟨Z1122,Z4534,Z7725,Z1122⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2469,Z6534,Z2469,Z2469⟩⟩,⟨⟨Z382,Z3712,(R Z7361 u64 64),Z382⟩,⟨(R Z1248 u84 84),(R Z4761 u78 78),Z7825,(R Z1248 u84 84)⟩,⟨Z1967,(R Z5609 u103 103),Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),Z6794,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z562,Z4002,Z7535,Z562⟩,⟨Z1410,(R Z4909 u78 78),Z1410,Z1410⟩,⟨Z2161,Z5855,Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z6877 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R Z7094 u64 64),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),Z4336,Z7649,(R Z931 u84 84)⟩,⟨Z1637,(R Z5115 u78 78),Z1637,Z1637⟩,⟨(R u45 Z2297 45),(R Z6291 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z270,Z3579,(R Z7242 u52 52),Z270⟩,⟨Z1148,(R Z4590 u103 103),(R Z7748 u52 52),Z1148⟩,⟨Z1845,(R Z5465 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2506 113),(R Z6598 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3739,Z7392,(R u1 Z420 1)⟩,⟨Z1328,Z4816,Z1328,Z1328⟩,⟨Z1999,Z5661,Z1999,Z1999⟩,⟨(R u120 Z2773 120),Z6815,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4051 u78 78),(R Z7551 u64 64),(R u16 Z578 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z4964,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2186,Z6010,Z2186,Z2186⟩,⟨Z2992,Z6950,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7125,(R u65 Z117 65)⟩,⟨(R u20 Z992 20),(R Z4392 u103 103),Z7671,(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2330 45),(R Z6399 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u15 Z320 15),Z3633,(R Z7280 u52 52),(R u15 Z320 15)⟩,⟨Z1184,Z4651,Z7773,Z1184⟩,⟨Z1863,Z5516,Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R (R Z6670 u52 52) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z485,Z3818,Z7501,Z485⟩,⟨Z1354,Z4840,Z1354,Z1354⟩,⟨(R Z2055 u56 56),Z5723,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z2828 127),Z6836,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z611,Z4096,Z7571,Z611⟩,⟨(R u29 Z1481 29),Z4997,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2217,(R Z6078 u52 52),Z2217,Z2217⟩,⟨(R u60 Z3056 60),Z6974,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3209 u125 125),Z7012,(R u65 Z23 65)⟩,⟨(R u16 (R u15 Z784 15) 16),(R Z4150 u78 78),(R Z7604 u64 64),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1507 29),(R Z5030 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2247,(R Z6166 u64 64),Z2247,Z2247⟩⟩,⟨⟨Z178,Z3508,(R Z7160 u52 52),Z178⟩,⟨Z1099,Z4515,Z7701,Z1099⟩,⟨Z1763,(R (R Z5167 u78 78) u103 103),Z1763,Z1763⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6478,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z363,Z3682,(R Z7342 u64 64),Z363⟩,⟨(R u20 Z1218 20),Z4744,(R Z7805 u52 52),(R u20 Z1218 20)⟩,⟨Z1940,Z5579,Z1940,Z1940⟩,⟨(R u113 Z2602 113),(R Z6747 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3881,(R Z7521 u64 64),(R u15 Z525 15)⟩,⟨Z1391,Z4874,Z1391,Z1391⟩,⟨(R u109 Z2122 109),Z5777,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2885 120),(R Z6857 u52 52),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3300 127),Z7082,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4171 u78 78),(R Z7631 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5096 u78 78),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2273,Z6242,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z233 65),Z3553,Z7212,(R u65 Z233 65)⟩,⟨Z1133,Z4547,Z7733,Z1133⟩,⟨Z1819,Z5437,Z1819,Z1819⟩,⟨Z2478,Z6550,Z2478,Z2478⟩⟩,⟨⟨Z389,Z3718,(R Z7369 u64 64),Z389⟩,⟨Z1278,Z4799,(R (R Z7836 u52 52) u64 64),Z1278⟩,⟨Z1972,Z5615,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6798,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4014,Z7539,(R u16 Z566 16)⟩,⟨Z1414,(R (R Z4913 u78 78) u103 103),Z1414,Z1414⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨Z2946,Z6889,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z7106 u64 64),(R u1 Z89 1)⟩,⟨Z936,Z4348,Z7653,Z936⟩,⟨Z1650,(R (R Z5119 u78 78) u103 103),Z1650,Z1650⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z285,Z3594,(R Z7251 u52 52),Z285⟩,⟨Z1158,Z4595,(R Z7754 u52 52),Z1158⟩,⟨Z1850,Z5474,Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z6614,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3759,Z7489,(R u65 Z447 65)⟩,⟨Z1333,Z4820,Z1333,Z1333⟩,⟨Z2031,Z5688,Z2031,Z2031⟩,⟨Z2780,Z6820,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z583 16),Z4071,(R Z7555 u52 52),(R u16 Z583 16)⟩,⟨Z1442,Z4974,Z1442,Z1442⟩,⟨Z2197,Z6030,Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z6954,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,Z7130,(R u65 Z127 65)⟩,⟨(R u20 Z1000 20),Z4414,(R (R Z7677 u52 52) u64 64),(R u20 Z1000 20)⟩,⟨Z1712,(R Z5142 u78 78),Z1712,Z1712⟩,⟨(R u45 Z2334 45),Z6414,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3641,Z7307,(R Z347 u79 79)⟩,⟨Z1192,Z4666,Z7779,Z1192⟩,⟨Z1867,Z5533,Z1867,Z1867⟩,⟨(R u49 Z2532 49),(R Z6686 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z499,Z3825,Z7505,Z499⟩,⟨Z1358,Z4850,Z1358,Z1358⟩,⟨Z2069,(R Z5730 u103 103),Z2069,Z2069⟩,⟨(R u120 Z2869 120),Z6841,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z615,Z4104,Z7578,Z615⟩,⟨(R u93 Z1486 93),Z5005,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2222,(R Z6098 u64 64),Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z6979,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3254 127),Z7017,(R u65 Z27 65)⟩,⟨(R u16 Z788 16),(R Z4155 u78 78),(R Z7611 u64 64),(R u16 Z788 16)⟩,⟨(R u93 Z1527 93),Z5040,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2253,Z6182,Z2253,Z2253⟩⟩,⟨⟨(R Z188 u84 84),Z3530,(R Z7169 u64 64),(R Z188 u84 84)⟩,⟨Z1111,(R Z4522 u103 103),Z7707,Z1111⟩,⟨Z1787,(R Z5176 u78 78),Z1787,Z1787⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6494,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u16 Z367 16),Z3688,(R Z7347 u52 52),(R u16 Z367 16)⟩,⟨(R u120 Z1231 120),(R Z4753 u78 78),Z7810,(R u120 Z1231 120)⟩,⟨Z1948,Z5593,Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6759,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z541,(R Z3978 u78 78),(R Z7525 u52 52),Z541⟩,⟨Z1395,Z4884,Z1395,Z1395⟩,⟨Z2150,Z5809,Z2150,Z2150⟩,⟨(R u120 Z2889 120),(R Z6863 u52 52),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z3310 120),Z7086,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4184 u78 78),(R Z7637 u52 52),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5103 u78 78),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2281,Z6258,Z2281,Z2281⟩⟩,⟨⟨Z256,Z3568,Z7228,Z256⟩,⟨Z1139,Z4556,Z7738,Z1139⟩,⟨Z1825,Z5444,Z1825,Z1825⟩,⟨(R Z2485 u80 80),(R Z6566 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z400 u80 80),Z3724,(R Z7377 u52 52),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),Z4803,(R Z7845 u64 64),(R u93 Z1292 93)⟩,⟨Z1976,Z5633,Z1976,Z1976⟩,⟨(R Z2755 u56 56),(R Z6805 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4020 u103 103),Z7543,(R u16 Z570 16)⟩,⟨(R u60 Z1420 60),(R Z4919 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨(R u60 Z2962 60),Z6898,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7113,(R u1 Z99 1)⟩,⟨Z980,Z4370,(R Z7659 u64 64),Z980⟩,⟨(R Z1656 u80 80),(R Z5125 u78 78),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2318 109),Z6370,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3614,(R Z7264 u64 64),(R Z295 u78 78)⟩,⟨Z1172,Z4604,Z7760,Z1172⟩,⟨Z1854,(R Z5481 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2514 113),(R Z6627 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z462,Z3765,Z7493,Z462⟩,⟨Z1345,Z4829,Z1345,Z1345⟩,⟨Z2037,(R Z5709 u103 103),Z2037,Z2037⟩,⟨Z2806,Z6826,Z2806,Z2806⟩⟩,⟨⟨Z594,Z4080,(R Z7560 u64 64),Z594⟩,⟨(R Z1462 u124 124),Z4982,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2205,Z6047,Z2205,Z2205⟩,⟨(R u60 Z3009 60),Z6959,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z7137,Z139⟩,⟨(R (R u20 Z1013 20) u52 52),(R Z4439 u103 103),Z7685,(R (R u20 Z1013 20) u52 52)⟩,⟨Z1734,(R (R Z5149 u78 78) u103 103),Z1734,Z1734⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3647,Z7311,(R (R Z351 u79 79) u103 103)⟩,⟨Z1197,Z4687,(R Z7785 u52 52),Z1197⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z6722,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3860,Z7509,(R Z506 u78 78)⟩,⟨Z1368,Z4854,Z1368,Z1368⟩,⟨(R u120 Z2073 120),Z5738,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2873 120),Z6845,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4131 u78 78),Z7583,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5012,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6986 u52 52),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3182 u64 64),Z6998,(R u1 Z8 1)⟩,⟨(R u15 (R Z750 u13 13) 15),(R Z4139 u78 78),Z7592,(R u15 (R Z750 u13 13) 15)⟩,⟨Z1500,Z5019,Z1500,Z1500⟩,⟨Z2240,Z6134,Z2240,Z2240⟩⟩,⟨⟨Z159,Z3495,Z7147,Z159⟩,⟨(R u93 Z1076 93),Z4462,(R Z7691 u52 52),(R u93 Z1076 93)⟩,⟨Z1753,(R (R Z5157 u78 78) u103 103),Z1753,Z1753⟩,⟨(R u109 Z2360 109),Z6450,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z356,Z3656,Z7317,Z356⟩,⟨(R u20 Z1202 20),Z4736,Z7794,(R u20 Z1202 20)⟩,⟨(R Z1920 u103 103),Z5557,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6730 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3873,Z7514,(R Z511 u78 78)⟩,⟨Z1381,Z4862,Z1381,Z1381⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨(R u120 Z2878 120),(R Z6850 u52 52),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R Z3261 u125 125) 127),Z7028,(R u65 Z32 65)⟩,⟨(R u16 Z793 16),(R Z4162 u78 78),(R Z7618 u52 52),(R u16 Z793 16)⟩,⟨(R u93 Z1535 93),(R Z5089 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2259 60),Z6202,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z193 u84 84),Z3538,Z7185,(R Z193 u84 84)⟩,⟨Z1119,Z4528,Z7715,Z1119⟩,⟨Z1800,Z5420,Z1800,Z1800⟩,⟨(R Z2456 u64 64),Z6518,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z372,Z3707,Z7355,Z372⟩,⟨(R u120 Z1242 120),(R Z4758 u78 78),(R Z7820 u52 52),(R u120 Z1242 120)⟩,⟨Z1962,Z5603,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6776,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3992,Z7532,(R Z559 u79 79)⟩,⟨Z1407,(R Z4906 u78 78),Z1407,Z1407⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,⟨(R u49 Z2895 49),(R (R Z6873 u52 52) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z7091,(R u65 Z67 65)⟩,⟨Z927,Z4333,Z7643,Z927⟩,⟨(R u16 Z1620 16),(R Z5109 u78 78),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2292 u124 124),Z6278,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z267,Z3575,Z7238,Z267⟩,⟨Z1145,Z4572,Z7743,Z1145⟩,⟨Z1836,Z5458,Z1836,Z1836⟩,⟨(R u49 Z2494 49),Z6582,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3735,(R (R Z7387 u52 52) u64 64),(R Z405 u80 80)⟩,⟨Z1322,Z4808,Z1322,Z1322⟩,⟨Z1987,(R Z5655 u103 103),Z1987,Z1987⟩,⟨Z2769,Z6810,Z2769,Z2769⟩⟩,⟨⟨Z575,Z4042,Z7548,Z575⟩,⟨(R u20 Z1427 20),Z4959,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2183,Z5998,Z2183,Z2183⟩,⟨Z2989,Z6946,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,Z7120,(R u1 Z104 1)⟩,⟨Z988,Z4386,(R Z7667 u52 52),Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5132 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2326 109),Z6390,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u15 Z308 15),Z3619,(R Z7272 u52 52),(R u15 Z308 15)⟩,⟨Z1179,(R Z4630 u103 103),Z7769,Z1179⟩,⟨Z1860,Z5497,Z1860,Z1860⟩,⟨(R u113 Z2519 113),(R Z6658 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3811,Z7498,Z478⟩,⟨Z1351,Z4836,Z1351,Z1351⟩,⟨Z2052,Z5718,Z2052,Z2052⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6832,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z605,Z4088,Z7568,Z605⟩,⟨(R u29 Z1470 29),Z4989,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2213,Z6066,Z2213,Z2213⟩,⟨(R u127 Z3044 127),(R Z6970 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u125 125),Z7009,(R u65 Z20 65)⟩,⟨(R u16 (R u15 Z781 15) 16),(R Z4146 u78 78),Z7597,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1504 29),Z5024,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2244,Z6150,Z2244,Z2244⟩⟩,⟨⟨Z172,Z3503,Z7155,Z172⟩,⟨Z1091,Z4495,(R Z7696 u64 64),Z1091⟩,⟨Z1760,(R Z5163 u78 78),Z1760,Z1760⟩,⟨(R u45 Z2384 45),Z6466,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z360,Z3675,(R Z7331 u64 64),Z360⟩,⟨(R u20 Z1207 20),Z4741,Z7800,(R u20 Z1207 20)⟩,⟨Z1930,(R Z5564 u103 103),Z1930,Z1930⟩,⟨(R u49 Z2589 49),(R Z6742 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3877,Z7518,(R u15 Z519 15)⟩,⟨Z1385,Z4869,Z1385,Z1385⟩,⟨(R u109 Z2115 109),Z5769,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2882 120),Z6854,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3294 127),Z7039,(R u1 Z37 1)⟩,⟨(R u16 Z797 16),(R Z4167 u78 78),(R Z7626 u64 64),(R u16 Z797 16)⟩,⟨(R u29 Z1555 29),(R Z5093 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2269,Z6218,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z221 65),Z3547,Z7207,(R u65 Z221 65)⟩,⟨Z1125,Z4535,(R Z7726 u64 64),Z1125⟩,⟨Z1815,Z5433,Z1815,Z1815⟩,⟨Z2472,Z6538,Z2472,Z2472⟩⟩,⟨⟨Z383,Z3713,Z7362,Z383⟩,⟨Z1254,(R Z4762 u78 78),(R Z7831 u64 64),Z1254⟩,⟨Z1968,Z5610,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6795,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z563 u79 79),Z4006,Z7536,(R Z563 u79 79)⟩,⟨Z1411,(R Z4910 u78 78),Z1411,Z1411⟩,⟨Z2162,Z5919,Z2162,Z2162⟩,⟨(R u113 Z2933 113),(R Z6880 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,Z7095,(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R Z4338 u103 103),Z7650,(R Z932 u84 84)⟩,⟨Z1639,(R Z5116 u78 78),Z1639,Z1639⟩,⟨(R u45 Z2302 45),Z6350,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z273,Z3589,Z7243,Z273⟩,⟨Z1149,(R Z4591 u103 103),Z7749,Z1149⟩,⟨Z1847,Z5467,Z1847,Z1847⟩,⟨(R u113 Z2507 113),(R Z6599 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3741,(R Z7394 u64 64),(R u1 Z426 1)⟩,⟨Z1329,Z4817,Z1329,Z1329⟩,⟨Z2001,Z5665,Z2001,Z2001⟩,⟨(R u120 Z2774 120),(R Z6817 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z579,(R Z4052 u78 78),(R Z7552 u52 52),Z579⟩,⟨(R u60 Z1432 60),Z4968,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2187,Z6014,Z2187,Z2187⟩,⟨(R Z2993 u124 124),Z6951,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R Z7127 u64 64),(R u65 Z118 65)⟩,⟨(R u20 Z994 20),Z4396,(R Z7672 u64 64),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5139 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2331 45),Z6402,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z323,Z3635,Z7285,Z323⟩,⟨Z1186,Z4652,(R Z7775 u64 64),Z1186⟩,⟨Z1864,Z5521,Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z6674,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z488,Z3821,Z7502,Z488⟩,⟨Z1355,(R Z4841 u103 103),Z1355,Z1355⟩,⟨(R Z2056 u56 56),(R Z5725 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u127 Z2831 127),(R Z6838 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4099,(R Z7572 u52 52),(R Z612 u80 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5002,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2218,Z6082,Z2218,Z2218⟩,⟨(R u60 Z3062 60),Z6975,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3242 127),Z7013,(R u65 Z24 65)⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z4151 u78 78),Z7605,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1508 29),(R Z5031 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2248 60),(R Z6167 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z180,Z3512,(R (R Z7162 u52 52) u64 64),Z180⟩,⟨Z1102,Z4516,Z7702,Z1102⟩,⟨Z1765,(R (R Z5170 u78 78) u103 103),Z1765,Z1765⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6482,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3683,Z7343,(R u16 Z364 16)⟩,⟨(R Z1225 u56 56),Z4745,(R Z7806 u52 52),(R Z1225 u56 56)⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6752,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u15 Z529 15),Z3915,Z7522,(R u15 Z529 15)⟩,⟨Z1392,(R Z4877 u103 103),Z1392,Z1392⟩,⟨Z2133,Z5781,Z2133,Z2133⟩,⟨(R u120 Z2886 120),Z6858,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z3304 120),Z7083,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4172 u78 78),Z7633,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5097 u78 78),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2275,Z6246,Z2275,Z2275⟩⟩,⟨⟨Z244,Z3563,Z7217,Z244⟩,⟨Z1134,Z4548,Z7734,Z1134⟩,⟨Z1820,Z5438,Z1820,Z1820⟩,⟨Z2482,Z6554,Z2482,Z2482⟩⟩,⟨⟨Z391,Z3719,Z7372,Z391⟩,⟨(R u93 Z1281 93),Z4800,(R (R Z7841 u52 52) u64 64),(R u93 Z1281 93)⟩,⟨Z1973,Z5618,Z1973,Z1973⟩,⟨(R Z2731 u125 125),(R Z6800 u52 52),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z567,Z4015,(R Z7540 u52 52),Z567⟩,⟨(R u20 Z1415 20),(R Z4914 u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2173,Z5962,Z2173,Z2173⟩,⟨(R u60 Z2947 60),Z6893,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z7107,(R u1 Z90 1)⟩,⟨(R u20 Z941 20),Z4350,(R Z7654 u52 52),(R u20 Z941 20)⟩,⟨(R Z1653 u80 80),(R Z5120 u78 78),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2314 109),Z6359,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z286,Z3595,(R Z7256 u64 64),Z286⟩,⟨Z1167,Z4596,(R Z7756 u52 52),Z1167⟩,⟨Z1851,Z5475,Z1851,Z1851⟩,⟨(R u113 Z2511 113),Z6618,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3760,Z7490,Z455⟩,⟨Z1335,Z4821,Z1335,Z1335⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨Z2785,Z6821,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z584 16),Z4075,(R (R Z7556 u52 52) u64 64),(R u16 Z584 16)⟩,⟨Z1445,Z4979,Z1445,Z1445⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z6955,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R Z7131 u52 52),(R u65 Z128 65)⟩,⟨(R u20 Z1001 20),Z4426,Z7679,(R u20 Z1001 20)⟩,⟨Z1723,(R Z5143 u78 78),Z1723,Z1723⟩,⟨(R u45 Z2335 45),Z6418,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3642,Z7308,(R (R Z348 u79 79) u103 103)⟩,⟨Z1193,Z4667,(R Z7781 u64 64),Z1193⟩,⟨Z1868,(R Z5534 u103 103),Z1868,Z1868⟩,⟨(R u113 Z2549 113),Z6690,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z500,Z3830,(R Z7506 u52 52),Z500⟩,⟨Z1359,(R Z4851 u103 103),Z1359,Z1359⟩,⟨(R u120 Z2070 120),Z5732,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2870 120),(R Z6842 u52 52),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4114,Z7580,(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),Z5006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2223,Z6102,Z2223,Z2223⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z6981 u64 64),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3255 127),(R Z7022 u52 52),(R u65 Z28 65)⟩,⟨(R u16 Z789 16),(R Z4156 u78 78),(R Z7612 u52 52),(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),Z5042,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2254 60),Z6186,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z189,Z3531,(R Z7171 u64 64),Z189⟩,⟨Z1114,(R Z4523 u103 103),Z7708,Z1114⟩,⟨Z1788,(R Z5178 u78 78),Z1788,Z1788⟩,⟨Z2435,Z6498,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z368 16),Z3689,Z7351,(R u16 Z368 16)⟩,⟨Z1235,(R Z4754 u78 78),(R Z7811 u64 64),Z1235⟩,⟨Z1949,Z5598,Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z6761,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z542,(R Z3979 u78 78),Z7526,Z542⟩,⟨Z1396,Z4887,Z1396,Z1396⟩,⟨Z2151,(R Z5817 u103 103),Z2151,Z2151⟩,⟨(R u120 Z2890 120),Z6864,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z7087,(R u65 Z63 65)⟩,⟨Z883,Z4314,Z7638,Z883⟩,⟨(R u93 Z1590 93),(R Z5104 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2283,Z6262,Z2283,Z2283⟩⟩,⟨⟨Z257,Z3569,Z7230,Z257⟩,⟨Z1140,(R Z4559 u103 103),Z7739,Z1140⟩,⟨Z1827,Z5449,Z1827,Z1827⟩,⟨(R Z2486 u80 80),(R Z6567 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z401 u80 80),Z3725,Z7381,(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z4804,Z7846,(R u93 Z1293 93)⟩,⟨Z1978,Z5638,Z1978,Z1978⟩,⟨(R Z2757 u56 56),Z6806,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z571 16),Z4024,Z7544,(R u16 Z571 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z4955,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2179,Z5982,Z2179,Z2179⟩,⟨Z2965,(R Z6900 u64 64),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7115,(R u1 Z100 1)⟩,⟨(R Z983 u84 84),Z4378,(R Z7661 u52 52),(R Z983 u84 84)⟩,⟨(R Z1657 u80 80),(R Z5127 u78 78),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2319 109),Z6374,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3615,(R Z7266 u52 52),(R Z297 u78 78)⟩,⟨Z1173,Z4615,Z7761,Z1173⟩,⟨Z1856,(R Z5482 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z6630 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z466,Z3767,Z7494,Z466⟩,⟨Z1346,(R Z4830 u103 103),Z1346,Z1346⟩,⟨Z2041,Z5710,Z2041,Z2041⟩,⟨(R Z2810 u56 56),(R Z6828 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z595,Z4082,(R Z7563 u64 64),Z595⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z4983 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨(R u127 Z3037 127),Z6960,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R Z7139 u52 52),Z141⟩,⟨(R (R u20 Z1014 20) u52 52),Z4442,(R Z7686 u64 64),(R (R u20 Z1014 20) u52 52)⟩,⟨Z1735,(R Z5150 u78 78),Z1735,Z1735⟩,⟨(R u45 Z2339 45),Z6434,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3649,Z7312,(R (R Z352 u79 79) u103 103)⟩,⟨Z1198,Z4702,(R (R Z7786 u52 52) u64 64),Z1198⟩,⟨(R u45 Z1873 45),(R Z5543 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2553 113),Z6723,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3861,Z7510,(R Z507 u78 78)⟩,⟨Z1369,Z4857,Z1369,Z1369⟩,⟨Z2074,Z5741,Z2074,Z2074⟩,⟨(R u120 Z2874 120),Z6846,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4132 u78 78),Z7585,(R u16 Z682 16)⟩,⟨(R u93 Z1493 93),(R Z5013 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2236,Z6122,Z2236,Z2236⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3183,Z7001,(R u1 Z15 1)⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z4142 u78 78),Z7594,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1501 29),(R Z5021 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2241,Z6138,Z2241,Z2241⟩⟩,⟨⟨(R u20 Z160 20),Z3496,Z7149,(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),Z4463,Z7692,(R u93 Z1077 93)⟩,⟨Z1755,(R Z5158 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2361 109),Z6454,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z357,Z3671,Z7318,Z357⟩,⟨Z1203,Z4737,(R Z7795 u64 64),Z1203⟩,⟨Z1924,(R Z5559 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2558 113),Z6734,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,Z3874,Z7515,Z512⟩,⟨Z1382,Z4863,Z1382,Z1382⟩,⟨(R u45 Z2084 45),(R Z5762 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2879 120),Z6851,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R Z3263 u125 125) 127),Z7029,(R u65 Z34 65)⟩,⟨(R u16 Z794 16),(R Z4163 u78 78),(R Z7620 u52 52),(R u16 Z794 16)⟩,⟨(R Z1552 u78 78),(R Z5090 u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u60 Z2261 60),Z6206,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,Z7202,(R u1 Z195 1)⟩,⟨Z1120,Z4531,(R Z7718 u52 52),Z1120⟩,⟨(R Z1812 u103 103),Z5422,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2466,Z6522,Z2466,Z2466⟩⟩,⟨⟨(R u16 Z373 16),Z3708,(R Z7356 u52 52),(R u16 Z373 16)⟩,⟨(R u120 Z1243 120),(R Z4759 u78 78),(R Z7821 u52 52),(R u120 Z1243 120)⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨(R u120 Z2660 120),(R Z6778 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z560 u79 79),Z3994,(R Z7533 u52 52),(R Z560 u79 79)⟩,⟨Z1408,(R Z4907 u78 78),Z1408,Z1408⟩,⟨Z2158,Z5841,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6874,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,Z7092,(R u65 Z68 65)⟩,⟨Z929,Z4334,Z7644,Z929⟩,⟨(R u16 Z1623 16),(R Z5110 u78 78),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2293 u124 124),Z6282,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z268,Z3577,Z7240,Z268⟩,⟨Z1146,Z4583,Z7745,Z1146⟩,⟨(R Z1839 u52 52),Z5459,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2498 49),Z6586,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z406,Z3737,Z7390,Z406⟩,⟨Z1323,Z4811,Z1323,Z1323⟩,⟨Z1996,Z5656,Z1996,Z1996⟩,⟨(R u120 Z2771 120),(R Z6812 u52 52),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4044,Z7549,(R u16 Z576 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z4960,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2184,Z6002,Z2184,Z2184⟩,⟨Z2990,Z6947,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R Z7122 u52 52),(R u65 Z115 65)⟩,⟨(R u20 Z990 20),Z4388,Z7668,(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5133 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6394,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u15 Z309 15),Z3620,Z7275,(R u15 Z309 15)⟩,⟨Z1180,(R Z4631 u103 103),(R Z7770 u52 52),Z1180⟩,⟨Z1861,Z5501,Z1861,Z1861⟩,⟨(R u113 Z2521 113),(R Z6662 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z481,Z3816,Z7499,Z481⟩,⟨Z1352,Z4838,Z1352,Z1352⟩,⟨(R Z2053 u56 56),Z5719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2820 120),(R Z6833 u52 52),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z606,Z4094,Z7569,Z606⟩,⟨(R u29 Z1473 29),Z4991,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,⟨(R Z3049 u124 124),Z6971,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u125 125),(R Z7010 u52 52),(R u65 Z21 65)⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z4147 u78 78),Z7598,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1505 29),Z5027,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2245 60),Z6154,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z174,Z3505,(R Z7157 u64 64),Z174⟩,⟨Z1095,Z4496,Z7697,Z1095⟩,⟨Z1761,(R (R Z5165 u78 78) u103 103),Z1761,Z1761⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6470 u52 52),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3677,Z7336,(R u16 Z361 16)⟩,⟨(R u20 Z1212 20),Z4742,(R Z7802 u64 64),(R u20 Z1212 20)⟩,⟨Z1936,Z5567,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6743,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z522,Z3878,Z7519,Z522⟩,⟨Z1388,Z4870,Z1388,Z1388⟩,⟨(R u109 Z2116 109),Z5772,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2883 120),(R Z6855 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u120 Z3298 120) 127),Z7054,(R u1 Z38 1)⟩,⟨Z830,(R Z4168 u78 78),(R Z7629 u64 64),Z830⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5094 u78 78) u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2270,Z6222,Z2270,Z2270⟩⟩,⟨⟨(R u65 Z226 65),Z3550,Z7208,(R u65 Z226 65)⟩,⟨Z1127,Z4536,Z7730,Z1127⟩,⟨(R Z1817 u103 103),Z5434,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2473,Z6542,Z2473,Z2473⟩⟩,⟨⟨Z385,Z3715,(R Z7364 u52 52),Z385⟩,⟨(R u29 Z1255 29),(R Z4763 u78 78),(R Z7833 u52 52),(R u29 Z1255 29)⟩,⟨Z1969,Z5611,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6796,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4007,Z7537,(R Z564 u79 79)⟩,⟨Z1412,(R Z4911 u78 78),Z1412,Z1412⟩,⟨Z2164,Z5939,Z2164,Z2164⟩,⟨(R u113 Z2934 113),(R Z6882 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z87,Z3337,Z7096,Z87⟩,⟨(R Z933 u84 84),(R Z4339 u103 103),(R Z7651 u64 64),(R Z933 u84 84)⟩,⟨Z1643,(R Z5117 u78 78),Z1643,Z1643⟩,⟨(R u45 Z2307 45),Z6351,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z276,Z3591,Z7245,Z276⟩,⟨Z1154,(R Z4592 u103 103),Z7751,Z1154⟩,⟨Z1848,Z5468,Z1848,Z1848⟩,⟨(R u113 Z2508 113),(R Z6606 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,Z7395,(R u65 Z434 65)⟩,⟨Z1330,(R Z4818 u103 103),Z1330,Z1330⟩,⟨Z2003,Z5667,Z2003,Z2003⟩,⟨(R u120 Z2775 120),Z6818,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z580,Z4062,(R Z7553 u52 52),Z580⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z4971 u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2188,Z6022,Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6952,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,Z7128,(R u65 Z125 65)⟩,⟨(R u20 Z995 20),Z4402,(R Z7673 u52 52),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5140 u78 78) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2332 45),Z6406,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z329,Z3637,(R Z7286 u64 64),Z329⟩,⟨Z1187,Z4655,(R Z7776 u52 52),Z1187⟩,⟨Z1865,Z5523,Z1865,Z1865⟩,⟨(R u49 Z2529 49),Z6678,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z489,Z3823,Z7503,Z489⟩,⟨Z1356,Z4844,Z1356,Z1356⟩,⟨Z2067,(R Z5726 u103 103),Z2067,Z2067⟩,⟨(R u120 Z2867 120),Z6839,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4102,Z7575,(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z5003,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2219,Z6086,Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R Z6976 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3243 127),(R Z7015 u64 64),(R u65 Z25 65)⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z4152 u78 78),(R Z7606 u52 52),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1509 29),Z5036,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2250 60),Z6170,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z182,Z3527,Z7165,Z182⟩,⟨Z1107,Z4518,(R Z7704 u64 64),Z1107⟩,⟨Z1770,(R Z5172 u78 78),Z1770,Z1770⟩,⟨(R u109 Z2409 109),Z6486,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z365,Z3684,Z7345,Z365⟩,⟨Z1229,Z4746,(R (R Z7807 u52 52) u64 64),Z1229⟩,⟨Z1945,Z5588,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6753,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3975,Z7523,(R u15 Z531 15)⟩,⟨Z1393,(R Z4878 u103 103),Z1393,Z1393⟩,⟨Z2136,(R Z5791 u103 103),Z2136,Z2136⟩,⟨(R u120 Z2887 120),Z6860,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z3305 120),Z7084,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4182 u78 78),Z7634,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5100 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2277,Z6250,Z2277,Z2277⟩⟩,⟨⟨Z247,Z3564,(R Z7221 u52 52),Z247⟩,⟨Z1137,Z4553,(R Z7735 u52 52),Z1137⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R Z2483 u80 80),Z6558,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z392,Z3721,Z7374,Z392⟩,⟨(R u93 Z1286 93),Z4801,(R (R Z7842 u52 52) u64 64),(R u93 Z1286 93)⟩,⟨Z1974,Z5620,Z1974,Z1974⟩,⟨Z2734,Z6801,Z2734,Z2734⟩⟩,⟨⟨Z568,Z4016,Z7541,Z568⟩,⟨(R u60 Z1417 60),(R Z4915 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2176,Z5966,Z2176,Z2176⟩,⟨(R u60 Z2958 60),(R Z6895 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z7110,(R u1 Z91 1)⟩,⟨Z962,Z4352,Z7655,Z962⟩,⟨Z1654,(R Z5121 u78 78),Z1654,Z1654⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z289,Z3596,(R Z7259 u52 52),Z289⟩,⟨Z1169,Z4599,(R Z7757 u52 52),Z1169⟩,⟨Z1852,Z5476,Z1852,Z1852⟩,⟨(R u113 Z2512 113),Z6622,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3762,Z7491,Z459⟩,⟨Z1336,Z4824,Z1336,Z1336⟩,⟨Z2034,Z5700,Z2034,Z2034⟩,⟨Z2787,(R Z6823 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z585,Z4078,Z7557,Z585⟩,⟨Z1451,Z4980,Z1451,Z1451⟩,⟨Z2199,Z6038,Z2199,Z2199⟩,⟨Z2999,Z6956,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z7134,(R u65 Z129 65)⟩,⟨(R u20 Z1003 20),Z4430,Z7680,(R u20 Z1003 20)⟩,⟨Z1729,(R Z5146 u78 78),Z1729,Z1729⟩,⟨(R u45 Z2336 45),Z6422,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3644,Z7309,(R Z349 u103 103)⟩,⟨Z1195,Z4675,(R Z7782 u52 52),Z1195⟩,⟨Z1869,Z5535,Z1869,Z1869⟩,⟨(R u113 Z2550 113),(R Z6698 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z501,Z3854,Z7507,Z501⟩,⟨Z1360,Z4852,Z1360,Z1360⟩,⟨Z2071,Z5733,Z2071,Z2071⟩,⟨(R u120 Z2871 120),Z6843,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4115,Z7581,(R Z617 u80 80)⟩,⟨(R u93 Z1489 93),Z5007,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z6982,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R Z3258 u125 125) 127),(R Z7024 u52 52),(R u65 Z29 65)⟩,⟨(R u16 Z790 16),(R (R Z4158 u78 78) u103 103),Z7615,(R u16 Z790 16)⟩,⟨(R u93 Z1530 93),Z5045,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2256 60),Z6190,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3533,Z7174,(R Z190 u84 84)⟩,⟨Z1116,(R Z4524 u103 103),Z7709,Z1116⟩,⟨Z1789,(R Z5181 u78 78),Z1789,Z1789⟩,⟨(R u16 Z2448 16),Z6502,(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z369,Z3690,(R Z7352 u64 64),Z369⟩,⟨(R u120 Z1236 120),(R Z4755 u78 78),(R Z7814 u64 64),(R u120 Z1236 120)⟩,⟨Z1951,Z5599,Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z6768,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,(R Z3980 u78 78),Z7528,Z546⟩,⟨Z1401,Z4889,Z1401,Z1401⟩,⟨Z2152,(R Z5823 u103 103),Z2152,Z2152⟩,⟨(R u120 Z2891 120),(R Z6868 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z7088,(R u65 Z64 65)⟩,⟨(R u20 Z894 20),Z4316,Z7639,(R u20 Z894 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5105 u78 78),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2286,Z6266,Z2286,Z2286⟩⟩,⟨⟨Z261,Z3570,(R Z7232 u52 52),Z261⟩,⟨Z1142,Z4563,(R Z7740 u64 64),Z1142⟩,⟨Z1829,Z5454,Z1829,Z1829⟩,⟨(R Z2487 u80 80),Z6570,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z402,Z3729,(R Z7382 u64 64),Z402⟩,⟨Z1307,(R Z4805 u103 103),(R Z7847 u64 64),Z1307⟩,⟨Z1980,Z5645,Z1980,Z1980⟩,⟨(R u120 Z2762 120),Z6807,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z572 16),Z4030,(R Z7545 u64 64),(R u16 Z572 16)⟩,⟨(R u60 Z1423 60),Z4956,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨Z2978,Z6903,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R Z7117 u64 64),(R u1 Z101 1)⟩,⟨(R Z984 u84 84),Z4379,Z7662,(R Z984 u84 84)⟩,⟨(R Z1658 u80 80),(R Z5128 u78 78),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2321 109),(R Z6378 u52 52),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3616,Z7267,(R Z298 u78 78)⟩,⟨Z1174,Z4616,(R Z7762 u64 64),Z1174⟩,⟨Z1857,(R Z5483 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2516 113),Z6634,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z471,Z3769,(R Z7495 u52 52),Z471⟩,⟨Z1347,Z4831,Z1347,Z1347⟩,⟨Z2043,Z5711,Z2043,Z2043⟩,⟨(R (R Z2812 u56 56) u63 63),Z6829,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z599,Z4083,(R Z7565 u64 64),Z599⟩,⟨(R (R Z1464 u84 84) u124 124),Z4984,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2210,Z6054,Z2210,Z2210⟩,⟨(R u127 Z3038 127),Z6963,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3464,Z7140,(R u20 Z149 20)⟩,⟨Z1042,Z4450,(R Z7687 u64 64),Z1042⟩,⟨Z1736,(R Z5151 u78 78),Z1736,Z1736⟩,⟨(R u109 Z2356 109),Z6438,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z353,Z3651,Z7313,Z353⟩,⟨Z1199,Z4703,Z7789,Z1199⟩,⟨(R u109 Z1905 109),Z5546,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2554 113),Z6724,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3864,(R Z7511 u64 64),(R Z508 u78 78)⟩,⟨Z1374,Z4859,Z1374,Z1374⟩,⟨(R u120 Z2075 120),Z5745,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2875 120),(R Z6847 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z688,(R Z4134 u78 78),(R Z7587 u64 64),Z688⟩,⟨(R u93 Z1494 93),Z5014,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨(R Z3179 u64 64),(R Z6991 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38251 ok38251)
