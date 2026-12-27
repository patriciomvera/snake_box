import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s30532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 10478164998020038606868) (lf 7822239221555506102288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288703129) (lf 1130512367516958732) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668572) (lf 114358739402766) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1140924423) (lf 3539297) (lf 1140924423) (lf 1140924423)) (node (lf 12416508041) (lf 7084333436405832597532) (lf 12416508041) (lf 12416508041)) (node (lf 35738222010417) (lf 13154607172) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781959) (lf 114361021104176) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 774708756574732316) (lf 10671480967) (lf 10671480967)) (node (lf 91277957943850287122169894) (lf 7822239236948668891180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832672909) (lf 1071953478740197424) (lf 14832672909) (lf 14832672909)) (node (lf 141303419363537) (lf 9002839867066505691184) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136283269) (lf 963886881576763476) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579221) (lf 8855446061760190873654) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 6124994647185017716744) (lf 118211661586583) (lf 118211661586583)) (lf 140753999036600))) (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 999886538786652302) (lf 8264843990133075312664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 828747553117241358) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 101165002326036) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1044936279761125512) (lf 8855392004271011168284) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1153027620096901296) (lf 17181139072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1126030764565946538) (lf 108864805060676) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 10035389090457605750796) (lf 1008895937332641822) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450033) (lf 7822230230848925761582) (lf 1450033) (lf 1450033)) (node (lf 130856783577286) (lf 936856485035114564) (lf 130856783577286) (lf 130856783577286)) (node (lf 9445818464107209818288) (lf 8707908134668730171440) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 131955623329876) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510256153) (lf 9445471630853560107016) (lf 6510256153) (lf 6510256153)) (lf 17248952513))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 8855220865286147522584) (lf 55528357404677) (lf 55528357404677)) (node (lf 1548349) (lf 1130493676355878932) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 6494001593950499291158) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731940485) (lf 3473791) (lf 9731940485) (lf 9731940485)) (node (lf 1417261) (lf 8855220868584682405918) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 1130534359360454692) (lf 15503909063) (lf 15503909063)) (node (lf 7449927727) (lf 135253889826896) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 11543273516) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8855392014166615818286) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 1098987171132375110) (lf 16175079633) (lf 16175079633)) (node (lf 16443662549) (lf 8781695128555888640080) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026205551489900690) (lf 6420169578360718196752) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 792718755695558664) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 9445831918823750402056) (lf 1728667) (lf 1728667)) (lf 3178761))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 8265105198911463276568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592287) (lf 891797948437413910) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 127554355527716) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750407) (lf 10939924496) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577765) (lf 117658348077086) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436383241) (lf 1071947981182058534) (lf 5436383241) (lf 5436383241)) (node (lf 70926084202545) (lf 9445525689442251440164) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840614172431630340) (lf 12080144436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8855301943827497320592) (lf 8265096207105371308084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134705007206597) (lf 1130537662458789992) (lf 134705007206597) (lf 134705007206597)) (lf 16577781943)) (node (node (lf 84122774184073) (lf 6715389541134645952528) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 1130538755527983112) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 135249326424076) (lf 778327) (lf 778327)) (lf 3178773)))) (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 846763051944411276) (lf 100065222246416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622745) (lf 1062934733606715404) (lf 12416622745) (lf 12416622745)) (node (lf 843877) (lf 135249460641806) (lf 843877) (lf 843877))) (node (node (lf 9731907719) (lf 3178857) (lf 9731907719) (lf 9731907719)) (node (lf 11879620745) (lf 95667980976156) (lf 11879620745) (lf 11879620745)) (node (lf 11806492703664705601592) (lf 13959913552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 134152230699056) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 954852741669879836) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 7896071249239915102252) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960239304844) (lf 1130511270958104632) (lf 120960239304844) (lf 120960239304844)) (node (lf 132507057856721) (lf 7674728336952530599984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230218758660702340) (lf 14228414548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 8265096213702441074752) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 90169080578056) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658018415))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 86871619387416) (lf 1335331) (lf 1335331)) (node (lf 2056381) (lf 891797947900542990) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 134150351650836) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3162487) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485291) (lf 123155772080156) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 792723704772952100) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 135253084520516) (lf 16175177963) (lf 16175177963))) (node (node (lf 97316511015049) (lf 10603749406) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622097) (lf 7084369475098456277038) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783495310) (lf 1130533261996294212) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577896691) (lf 9445831940813982957616) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 16107724912) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 698134917183275016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 7674638242969750470664) (lf 778333) (lf 778333)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 8264952076524132401176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 882790749048438804) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 9076590800270807924758) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 774708755769425936) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399685) (lf 1153059504323035172) (lf 5436399685) (lf 5436399685)) (node (lf 16175194343) (lf 135255500439656) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 954870335063883822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783057) (lf 117659421818926) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 1044949473161969744) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 9445831958406169002064) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 8264843985735028801552) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 1130511267736879112) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321693) (lf 9445399575458545303564) (lf 6510321693) (lf 6510321693)) (lf 3195149))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 123155503644696) (lf 15503581351) (lf 15503581351)) (node (lf 516151) (lf 1130533258909286422) (lf 516151) (lf 516151)) (node (lf 7986864231) (lf 140748495257636) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387275) (lf 810737553325326360) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486564) (lf 7084333445201925619756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 860241) (lf 1153012774474874918) (lf 860241) (lf 860241)) (node (lf 70926084186161) (lf 6789194543922755797030) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (node (lf 7717953587) (lf 8855401024664405458996) (lf 7717953587) (lf 7717953587)) (node (lf 990909030104334484) (lf 1153059509154873452) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577896681)) (node (node (lf 828746454143238280) (lf 94567664025616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1405158271937314840) (lf 698136016963354636) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843423) (lf 7305703363693911605260) (lf 1843423) (lf 1843423)) (lf 3326231)))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1138821) (lf 1138821)) (node (lf 8117414155484147122316) (lf 105562780467216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515673) (lf 1153006726154289164) (lf 1515673) (lf 1515673)) (node (lf 876647) (lf 8560081961807954444302) (lf 876647) (lf 876647))) (node (node (lf 10268844169) (lf 3244397) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 98966515908636) (lf 15637717129) (lf 15637717129)) (node (lf 141300197744825) (lf 15838961772) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175145189) (lf 108863999754296) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 8265096202707324796972) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966988999) (lf 1130517868027969592) (lf 14966988999) (lf 14966988999)) (node (lf 132507057660081) (lf 8707755012281399296048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 17044108140551) (lf 14362001443) (lf 17044108140551) (lf 17044108140551)) (node (lf 93091568025198314593337380) (lf 8855446067257749012544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 108860778528776) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1720445433782452286))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 1130531059349127182) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 9445624759837960749076) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3449251) (lf 86321394720907) (lf 86321394720907)) (node (lf 7181033515) (lf 7084324430306089467934) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 882795697320525860) (lf 1613893) (lf 1613893)) (node (lf 132507057823917) (lf 129755660517446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 792713258540826760) (lf 810742501865848876) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62126769446957) (lf 8855256906177794457646) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965201) (lf 1130538759554515012) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 9445624786226239815748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 6420151563962208682000) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 1130484879457419272) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037)) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 8855256894083166552088) (lf 15369347237) (lf 15369347237)) (node (lf 12953559213) (lf 1130517865612050452) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 9445624760937472376854) (lf 16443613413) (lf 16443613413))) (node (node (lf 6346382602072256233604) (lf 864780748316999696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90671650296583557193433100) (lf 7822284265248361283614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 663623) (lf 1130511269750145062) (lf 663623) (lf 663623)) (node (lf 16040911023) (lf 140753327095916) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 11678277678) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686289) (lf 7896026217641687826484) (lf 11879686289) (lf 11879686289)) (node (lf 16309182611) (lf 1130534362313244752) (lf 16309182611) (lf 16309182611)) (lf 7986896983)) (node (node (lf 31337759301641) (lf 6641539514444890226704) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 1130517864806744072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 96766418878476) (lf 15101304989) (lf 15101304989)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3391835) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 86871887822876) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 16845668388) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 878307490654584856) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488437388) (lf 8855220876281263800364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1486246156182241290) (lf 1130511270421233712) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 111225898279995991999184976) (lf 9445615762534310641702) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 99516339658901) (lf 1008911876090257472) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 1153055655428358260) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248985321)) (node (node (lf 253979) (lf 7895990169053459496976) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 1130493675819008012) (lf 12416639157) (lf 12416639157)) (node (lf 1826975) (lf 9445669791436188024844) (lf 1826975) (lf 1826975)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399830) (lf 8855446040869469945872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516147) (lf 738675560569667598) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 9445831922122285285390) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 15637880969) (lf 7822284264148849655836) (lf 15637880969) (lf 15637880969)) (node (lf 9445602264933595545776) (lf 16846323828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 130854232637496) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 864780749256523806) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781442908838841073806) (lf 117659287601196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845511) (lf 1130537659237564472) (lf 16040845511) (lf 16040845511)) (node (lf 141303419117745) (lf 8707800048277673082928) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 30238650327059) (lf 1080987066810892384) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322573477) (lf 8855401042256591503444) (lf 134702322573477) (lf 134702322573477)) (node (lf 794711) (lf 130851011411976) (lf 794711) (lf 794711)) (lf 8657969217))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 7084333434206809341976) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 1153006726288506894) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 101165136543766) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246859) (lf 3359103) (lf 10537246859) (lf 10537246859)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 15369543813) (lf 1044925283906158628) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 954870334929666092) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11216124835161333661712) (lf 8855301942174068244526) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1712273) (lf 1130531063107223622) (lf 1712273) (lf 1712273)) (node (lf 1675403390463148084) (lf 9445831951809099235396) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 118208171532423) (lf 8855121781696298680336) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 738675560167014408) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 8560226073697495678984) (lf 1827027) (lf 1827027)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 8855301930079440338968) (lf 125906229502117) (lf 125906229502117)) (node (lf 12684992669) (lf 16845553686) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 96768029491236) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 954870333050617872) (lf 17043571204103) (lf 17043571204103)) (node (lf 90673421238059478307602444) (lf 8855392005370522796062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 581641) (lf 1130517866820010022) (lf 581641) (lf 581641)) (node (lf 62129856946257) (lf 140753863966836) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004465157) (lf 954862087988478004) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (node (lf 7852433429) (lf 1153035864219058256) (lf 7852433429) (lf 7852433429)) (lf 13798700558169410289718)) (node (node (lf 1677893641) (lf 7895918111459421437968) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 1071941932593037320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911)) (lf 3375377))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 15637733541) (lf 7084324429206577840156) (lf 15637733541) (lf 15637733541)) (node (lf 12819292319) (lf 11812429872) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 140748629475366) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 1080953530968047640) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060943) (lf 8264952087519248678956) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906611409) (lf 1130517867491098672) (lf 15906611409) (lf 15906611409)) (node (lf 141303419363565) (lf 7674674293757002055728) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136316053) (lf 12885426211) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308920467) (lf 116560447045686) (lf 16308920467) (lf 16308920467)) (node (lf 7986667543) (lf 78074452492296) (lf 7986667543) (lf 7986667543)) (lf 140753999134952)) (node (node (lf 1269907) (lf 7084360451406527102992) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 1130504670935449612) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 90169483231246) (lf 141302345490641) (lf 141302345490641)) (lf 3359007))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 90117) (lf 90117)) (node (lf 10478164998020038606860) (lf 7896026197850478526480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526453) (lf 936833944040112140) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564942032) (lf 129751902421006) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1677860873) (lf 3162467) (lf 1677860873) (lf 1677860873)) (node (lf 15637880999) (lf 7822203199355556839452) (lf 15637880999) (lf 15637880999)) (node (lf 70922862534705) (lf 16845930564) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577781927) (lf 127555160834096) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 91277957880799342247591950) (lf 8264961094718503436332) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906414733) (lf 1130537658700693552) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363505) (lf 9076626843361478115376) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6641530511650192507012) (lf 1008922877850550356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 7305586267904576503816) (lf 135804653068487) (lf 135804653068487)) (lf 140753864818872))) (node (node (node (lf 1335435) (lf 3506477) (lf 1335435) (lf 1335435)) (node (lf 999903581552459926) (lf 85772107743256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 1130504671069667342) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 107762072190996) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3482023) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936280432230536) (lf 116558702215196) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 565315) (lf 17181925504) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416622125) (lf 8264952088618760306734) (lf 35737416622125) (lf 35737416622125)) (node (lf 122059750949006) (lf 1130517868833275972) (lf 122059750949006) (lf 122059750949006)) (node (lf 9445818464106941382832) (lf 8781695110963702595632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 123159664394326) (lf 134702322458773) (lf 134702322458773)) (node (lf 696345) (lf 7305658325498614562824) (lf 696345) (lf 696345)) (lf 17248821441))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 95667712540696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575925) (lf 1130494775867523092) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 7305658333195195957270) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 95668115193886) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430036103) (lf 1130537657895387172) (lf 14430036103) (lf 14430036103)) (node (lf 13503521126143666995246) (lf 140751448047696) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 810743601377476654) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 116559910174766) (lf 12953460911) (lf 12953460911)) (node (lf 16174948497) (lf 1130537660177088582) (lf 16174948497) (lf 16174948497)) (node (lf 16443662517) (lf 9445777915210640457808) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 6641530507245635469328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 828747552714588168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967398977690) (lf 78074720927756) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3244363) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 8855401009271242670104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 532543) (lf 1130512368188047382) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 129753378816036) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961376916589078724614) (lf 9664225296) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304812884133) (lf 8855446048566051340318) (lf 130304812884133) (lf 130304812884133)) (node (lf 860229) (lf 1130534359494672422) (lf 860229) (lf 860229)) (node (lf 62129856716849) (lf 9445561718239270469668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657363) (lf 864791194952532022) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1130538761970434152) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 101715094462601) (lf 7084324422609508073488) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 1152996279987691528) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 140746884644876) (lf 6376054815) (lf 6376054815)) (lf 3277077)))) (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 990878240020267148) (lf 7822284257551779889168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526425) (lf 1130533258238197772) (lf 12953526425) (lf 12953526425)) (node (lf 876645) (lf 140747018862606) (lf 876645) (lf 876645))) (node (node (lf 10268778631) (lf 3211625) (lf 10268778631) (lf 10268778631)) (node (lf 15637815461) (lf 7084360458003596869660) (lf 15637815461) (lf 15637815461)) (node (lf 11806492703664705601584) (lf 16846028880) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1621357445551800420) (lf 135251742343216) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9346855575561) (lf 1080953531236483100) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458762415) (lf 8265006130714777223212) (lf 131404458762415) (lf 131404458762415)) (node (lf 129756332327052) (lf 891813891691561016) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507057856689) (lf 8560172052492199690288) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 8855392024062220468288) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 96766150443016) (lf 999917328870719638) (lf 999917328870719638)) (lf 1720445434319454302))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 6420241640352802766872) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 936833944174329870) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 135249863294996) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251147) (lf 131951865233436) (lf 3020251147) (lf 3020251147)) (node (lf 1614019) (lf 1130500274499485732) (lf 1614019) (lf 1614019)) (node (lf 132507057873069) (lf 140750642741316) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114908697059465) (lf 783720904101576748) (lf 114908697059465) (lf 114908697059465)) (node (lf 62126769446959) (lf 7822239238048180518958) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 1071964473856475204) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9445840948013237714992) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 5756068777307456864272) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 1130480481410842632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 9445525674049088651272) (lf 761939) (lf 761939)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 8855247886883911794712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 891797948303196180) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 9445525681745670045718) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246853) (lf 783715955024183312) (lf 10537246853) (lf 10537246853)) (node (lf 59926672416805) (lf 8264961087021922041886) (lf 59926672416805) (lf 59926672416805)) (node (lf 581701) (lf 792724804284579878) (lf 581701) (lf 581701)) (node (lf 132507192058031) (lf 140753058660456) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 963865988708352046) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 8855446057362144362542) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1130531063778312272) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 8781713156148537688168) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13745439023113) (lf 85771570872336) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 891797947497889800) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 9445408582657800060940) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3277145) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 131951596797976) (lf 12282290311) (lf 12282290311)) (node (lf 4228243487) (lf 1153006726825377814) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 96768163708966) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 819744752580083736) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 7822203208151649861676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 663561) (lf 1153059504457252902) (lf 663561) (lf 663561)) (node (lf 62129722499121) (lf 9076590809066900946982) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 117659824472116) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653364884) (lf 1130537662861443182) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249001705)) (node (node (lf 101165338640520) (lf 6715398548333900709904) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288719541) (lf 10403020812) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 9445525676248111906828) (lf 15101321375) (lf 15101321375)) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 8855391997673941401616) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 1153059502712422412) (lf 516157) (lf 516157)) (node (lf 942183) (lf 9445561706144642564110) (lf 942183) (lf 942183))) (node (node (lf 684626317392527492) (lf 3162479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416589961) (lf 7822239228152575868956) (lf 12416589961) (lf 12416589961)) (node (lf 141300197744817) (lf 15973179502) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175145189) (lf 114361557975096) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361898505) (lf 783715955963707422) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 8855392013067104190508) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730823) (lf 1130531062167699512) (lf 16040730823) (lf 16040730823)) (node (lf 141303419314385) (lf 9076689893756261417008) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 30238650343447) (lf 14362632278) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 123158187999296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272597) (lf 114358336749576) (lf 6510272597) (lf 6510272597)) (lf 1720439936224313406))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 8855211858086892765208) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 1062934733740933134) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 9445669795834234535956) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 90068884478223274941366282) (lf 7822194193255813709854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940565910645915652) (lf 1130511269615927332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177901) (lf 134153707094086) (lf 16175177901) (lf 16175177901))) (node (node (lf 936828446616682632) (lf 819749701120606252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62125695672337) (lf 100067235512366) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 936857584546742342) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8560226106682844512324) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 6641512492847125954576) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 1130485978969063432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 8560172030501967134728) (lf 1810643) (lf 1810643)) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 100065759117336) (lf 12148056197) (lf 12148056197)) (node (lf 12953559197) (lf 1044920335634071572) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 9445669796933746163734) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 864770297789153296) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 8265006123018195828766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094343) (lf 891803996086911014) (lf 7047094343) (lf 7047094343)) (node (lf 1080995317913796782) (lf 135255903092846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004497941) (lf 11677491246) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 8264961099116549947444) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1098992668690514000) (lf 1744981) (lf 1744981)) (lf 7986896951)) (node (node (lf 1677910025) (lf 6715326490739862650896) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 1044920334828765192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810645) (lf 101164465455116) (lf 1810645) (lf 1810645)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 11141341222) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 130853024677926) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 954852741401444376) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 14832771269) (lf 891809493645049904) (lf 14832771269) (lf 14832771269)) (node (lf 111225898279995991998988336) (lf 9445624769733565399078) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525703317) (lf 1008913531800387648) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308936883) (lf 7896071254737473241142) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1153059509691744372) (lf 1761367) (lf 1761367)) (lf 17248985273)) (node (node (lf 221203) (lf 8855220860888101011472) (lf 221203) (lf 221203)) (node (lf 12953526455) (lf 747682759690207244) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 9445795892225754628108) (lf 1843297) (lf 1843297)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516139) (lf 1130493675953225742) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 82473304375316) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3309935) (lf 11476770955) (lf 11476770955)) (node (lf 828759099600830600) (lf 8265006121918684200988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620231151800) (lf 16510050422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960523) (lf 134152767569976) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398541) (lf 864777994370547742) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651726) (lf 8855446056262632734764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 1130538758749208632) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464107210014928) (lf 8781587024572645507120) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47830836371475) (lf 1080987068958376032) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322573461) (lf 117661971955796) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272537) (lf 134149546344456) (lf 6510272537) (lf 6510272537)) (lf 8657838145))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 7822203197156533583896) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 1153059502846640142) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 130851950936086) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3383707) (lf 11610988683) (lf 11610988683)) (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276495052932) (lf 1130531060825522212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211051) (lf 129756331606096) (lf 7584211051) (lf 7584211051))) (node (node (lf 936845489248239752) (lf 1008900885470511148) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879702701) (lf 105564793733166) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 1130533262130511942) (lf 16175079633) (lf 16175079633)) (node (lf 13724904574675183108148) (lf 9445669823322025230406) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 83572547584016) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 1130493675550572552) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 9445669789237164769288) (lf 2056415) (lf 2056415)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 105563317338136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1130493676490096662) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 101166076067876) (lf 15369543845) (lf 15369543845))) (node (node (lf 25839664226311) (lf 963849490866397200) (lf 25839664226311) (lf 25839664226311)) (node (lf 130304007577771) (lf 116558836432926) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047012361) (lf 1044926383417786406) (lf 7047012361) (lf 7047012361)) (node (lf 62129856946225) (lf 140753998184566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 1008905283517022260) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817457) (lf 8855301945472603127860) (lf 16174817457) (lf 16174817457)) (node (lf 64327135043605) (lf 1153059507275825232) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279)) (node (node (lf 3825410069) (lf 86871082516496) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1130534357481406472) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 127552744914956) (lf 6510338135) (lf 6510338135)) (lf 3408145))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 12416589991) (lf 7822194192156302082076) (lf 12416589991) (lf 12416589991)) (node (lf 12819226783) (lf 16845766704) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 101166881374256) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 1080971123154092056) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810471) (lf 8855247897879028072492) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832771213) (lf 1044931880975925296) (lf 14832771213) (lf 14832771213)) (node (lf 132507192107217) (lf 8560118009296671146032) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 8265105215404137693238) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 9445372551661757775880) (lf 65426781003799) (lf 65426781003799)) (lf 1153056760913526968)) (node (node (lf 1269899) (lf 7822230214356251344912) (lf 1269899) (lf 1269899)) (node (lf 1515703) (lf 882790748511567884) (lf 1515703) (lf 1515703)) (node (lf 141302345474257) (lf 91268994875406) (lf 141302345474257) (lf 141302345474257)) (lf 3408159))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 85837127663780156267462668) (lf 8264961079325340647440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416622745) (lf 1130517865075179532) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668560) (lf 130851414065166) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9739988966106397196292) (lf 3195235) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 7895990175650529263644) (lf 15637733513) (lf 15637733513)) (node (lf 11806208975238779568176) (lf 13288824902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 129754184122416) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 810737553593761820) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906611341) (lf 1153018272033013808) (lf 15906611341) (lf 15906611341)) (node (lf 132507191877809) (lf 9445561724836340236336) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 1080980471888609364) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987412517) (lf 131953610063926) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068439) (lf 7674521149379438624776) (lf 135804653068439) (lf 135804653068439)) (lf 2056435))) (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 999903581552459918) (lf 7895918115857467949080) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 882790748645785614) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 108861583835156) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582149) (lf 3195253) (lf 24740152582149) (lf 24740152582149)) (node (lf 1044936280432214152) (lf 117658213859356) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 581699) (lf 747687708499165220) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 127556503011396) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457605734408) (lf 1080953531370700830) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941189365777) (lf 8855247898978539700270) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855843971214) (lf 1044942876092203076) (lf 130855843971214) (lf 130855843971214)) (node (lf 9445818463007429755056) (lf 8781713125362212110384) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118207768879251) (lf 16107462768) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794649) (lf 9445480638052814864392) (lf 794649) (lf 794649)) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 7822230218754297856024) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575917) (lf 792718756500865044) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 6789194535126662774806) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537279629) (lf 3539327) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131661) (lf 7822230222052832739358) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 1130538757407031332) (lf 15503777927) (lf 15503777927)) (node (lf 16175194347) (lf 129757942218856) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 11879702673) (lf 8265105211006091182126) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1130538759688732742) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 8781713142954398154832) (lf 16443547861) (lf 16443547861))) (node (node (lf 7896026205551489900678) (lf 6715317483540607893520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 1130504670667014152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 9445372553860781031436) (lf 1810525) (lf 1810525)) (lf 3260681))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (node (lf 12282355879) (lf 117657945423896) (lf 12282355879) (lf 12282355879)) (node (lf 4228309039) (lf 936833944711200790) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 134151425392676) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448974183116652550) (lf 734172511369134104) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 565257) (lf 1130537658029604902) (lf 565257) (lf 565257)) (node (lf 62129722695761) (lf 9445615761434799013924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 1008906383028650038) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1130534364192292972) (lf 134704470204565) (lf 134704470204565)) (lf 1112522164304265398)) (node (node (lf 84122707067016) (lf 7822194185559232315408) (lf 84122707067016) (lf 84122707067016)) (node (lf 1405154423445291032) (lf 1153006725885853704) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778271) (lf 9445471633052583362572) (lf 778271) (lf 778271)) (lf 3162391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 8265006115321614434320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581241) (lf 1130534357749841932) (lf 1581241) (lf 1581241)) (node (lf 942181) (lf 9445471634152094990350) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (node (lf 12416491657) (lf 7822230220953321111580) (lf 12416491657) (lf 12416491657)) (node (lf 11806492703664705568816) (lf 15570526312) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16175145191) (lf 140749300564016) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854093) (lf 10940022812) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221903) (lf 8855301941074556616748) (lf 131403519221903) (lf 131403519221903)) (node (lf 129757137731724) (lf 1130512370469748792) (lf 129757137731724) (lf 129757137731724)) (node (lf 141303419347153) (lf 9445615768031868780592) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7822230220957885309060) (lf 1008923977362178134) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 101164197019656) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720445434319454270))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 6641602569237720039448) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 1130517865209397262) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 140747421515796) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3277175) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7181017131) (lf 6420241643651337650206) (lf 7181017131) (lf 7181017131)) (node (lf 1630403) (lf 828752501791981604) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 114362497499206) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697043081) (lf 783720897659125804) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695688721) (lf 7896026214343152943150) (lf 62125695688721) (lf 62125695688721)) (node (lf 7584096337) (lf 1130534361507938372) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 9445615772429915291704) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 5829855753602429288464) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 698136016694919176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 7674674271766769500168) (lf 778267) (lf 778267)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 98966247473176) (lf 12148121765) (lf 12148121765)) (node (lf 4094009373) (lf 1130512368053829652) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 7674674279463350894614) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988677) (lf 819744752043212816) (lf 11610988677) (lf 11610988677)) (node (lf 59926672416781) (lf 8855256897381701435422) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047012421) (lf 1130504672680280102) (lf 7047012421) (lf 7047012421)) (node (lf 16175194287) (lf 134156257230956) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 15944596496403) (lf 15944596496403)) (node (lf 132503030849681) (lf 123156980039726) (lf 132503030849681) (lf 132503030849681)) (node (lf 16309215443) (lf 1130533262801600592) (lf 16309215443) (lf 16309215443)) (lf 1103514964915290292)) (node (node (lf 31337759301653) (lf 6346391609265000529936) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 1130512367248523272) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 90169349013516) (lf 15101305045) (lf 15101305045)) (lf 3293453))) (node (node (node (lf 10134560903) (lf 3342681) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 7822131141761518780444) (lf 15503646887) (lf 15503646887)) (node (lf 516143) (lf 1153059503383511062) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 101166210285606) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365063) (lf 864780748853870616) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 7895990184446622285868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047094281) (lf 1130504673351368752) (lf 7047094281) (lf 7047094281)) (node (lf 62129454063665) (lf 9445525690541763067942) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 7717969971) (lf 8855446060660679245876) (lf 7717969971) (lf 7717969971)) (node (lf 1098995421161226388) (lf 1130538762373087342) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249001657)) (node (node (lf 101165338624136) (lf 7084333429808762830864) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639157) (lf 16845471756) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 9445561705045130936332) (lf 1827031) (lf 1827031)) (lf 3375389)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 10551816850382935736334) (lf 116557896908816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499763) (lf 10403037198) (lf 499763) (lf 499763)) (node (lf 942187) (lf 9445615749340171108366) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3211631) (lf 1138699) (lf 1138699)) (node (lf 15637881009) (lf 8264961085922410414108) (lf 15637881009) (lf 15637881009)) (node (lf 141300197728433) (lf 16846274670) (lf 141300197728433) (lf 141300197728433)) (node (lf 1908965) (lf 127555697705016) (lf 1908965) (lf 1908965))) (node (node (lf 44533509398543) (lf 810737553727979550) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 116559775957036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027382927) (lf 1130533261190987832) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314353) (lf 9445624775231123537968) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 47830836387863) (lf 14362001475) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740197) (lf 131954281152576) (lf 101716973740197) (lf 101716973740197)) (node (lf 712789) (lf 127552476479496) (lf 712789) (lf 712789)) (lf 2105473))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 1071941932995690510) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 9445831925420820168724) (lf 1876069) (lf 1876069))) (node (node (lf 9731940491) (lf 3219847) (lf 9731940491) (lf 9731940491)) (node (lf 11745468587) (lf 7895981169550786134046) (lf 11745468587) (lf 11745468587)) (node (lf 15369674949) (lf 891802896575283236) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 135253218738246) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638247921714299016) (lf 864785697394393132) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62126769446929) (lf 7896071250339426730030) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843409) (lf 1130517868967493702) (lf 1843409) (lf 1843409)) (node (lf 1675403390463279188) (lf 9445669822222513602628) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 118208171532435) (lf 7822104113566684741648) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 10402988040) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 9445615746041636225032) (lf 2056413) (lf 2056413)) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 7822284261949826400280) (lf 15369412773) (lf 15369412773)) (node (lf 12685058221) (lf 1130537656821645332) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 9445831926520331796502) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 878307490117713936) (lf 17043571204107) (lf 17043571204107)) (node (lf 90673421184014633310388236) (lf 8855301933377975222302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436399625) (lf 1130512369261789222) (lf 5436399625) (lf 5436399625)) (node (lf 1974385) (lf 140753461313646) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 819754099167117364) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607917) (lf 8855256909476329340980) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433477) (lf 1130537660848177232) (lf 7852433477) (lf 7852433477)) (lf 7986798647)) (node (node (lf 3825410071) (lf 7084261372214724771856) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 1130531058946473992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 107761535320076) (lf 14832803997) (lf 14832803997)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3539291) (lf 11208351879) (lf 11208351879)) (node (lf 11879637157) (lf 6641602571436743295004) (lf 11879637157) (lf 11879637157)) (node (lf 12953575583) (lf 16845684774) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 134151559610406) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 1008895936929988632) (lf 10671497359) (lf 10671497359)) (node (lf 26941189316623) (lf 7084360466799689891884) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513093) (lf 1130512369932877872) (lf 15906513093) (lf 15906513093)) (node (lf 111225898279995991730552880) (lf 9445669805729839185958) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516071190661) (lf 1080969474624847936) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 7986667591) (lf 76974940848136) (lf 7986667591) (lf 7986667591)) (lf 16443580601)) (node (node (lf 1286299) (lf 95667175669776) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 1130494775330652172) (lf 106115288719513) (lf 106115288719513)) (node (lf 8657838161) (lf 9445831921022773657612) (lf 8657838161) (lf 8657838161)) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 1335431) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 131951059927056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417835) (lf 747682759824424974) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 91269397528596) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3342703) (lf 11476787339) (lf 11476787339)) (node (lf 1044936280432230564) (lf 105563585773596) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1153027620231151792) (lf 16846340214) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040960235) (lf 135252279214136) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 954870333990141982) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 891820488761327684) (lf 16040648847) (lf 16040648847)) (node (lf 9445818464107210014896) (lf 9002947953457562779696) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 47832447049751) (lf 15033172003) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 8855446078252865290324) (lf 103915996881045) (lf 103915996881045)) (node (lf 712729) (lf 135249057988616) (lf 712729) (lf 712729)) (lf 70926084087873))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 7895990173451506008088) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056347) (lf 16845537300) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 135249997512726) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 7822203200455068467230) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 1062939682415673380) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 130855843250256) (lf 7584210991) (lf 7584210991))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 7896161322331974303790) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206673) (lf 1071965573368102982) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 9445831952908610863174) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6715326495144419672198) (lf 5829873768000938803216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 747682759421771784) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 9445795890026731372552) (lf 1826971) (lf 1826971)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 1130504671606538262) (lf 4362592311) (lf 4362592311)) (node (lf 9003074085041038983332) (lf 108862657576996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 1080953530431176720) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 8265105202209998159902) (lf 130303739125925) (lf 130303739125925)) (node (lf 663621) (lf 1130531060959739942) (lf 663621) (lf 663621)) (node (lf 62129856913489) (lf 6789194542823244169252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801122309) (lf 1080962877555081268) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686353) (lf 105565196386356) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 1130533264412213352) (lf 134704470319301) (lf 134704470319301)) (lf 16577880247)) (node (node (lf 3825410057) (lf 6420241635954756255760) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558581) (lf 1098963530357309448) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 129751768203276) (lf 794719) (lf 794719)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 11879637129) (lf 8264916049926136627228) (lf 11879637129) (lf 11879637129)) (node (lf 864796144030826654) (lf 12348489755) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911047) (lf 107763951239216) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 10939990040) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 98967589650476) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513037) (lf 1130531061630828592) (lf 15906513037) (lf 15906513037)) (node (lf 141303419363561) (lf 8707691961886615994416) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 81372987424776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753999134904)) (node (node (lf 1286173) (lf 8855247882485865283600) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 1130511268005314572) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564942032) (lf 96766553096206) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440927))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 103914386137229) (lf 8855256889685120040976) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515701) (lf 1130531059214909452) (lf 1515701) (lf 1515701)) (node (lf 140752589652176) (lf 134149948997646) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 84122371432583) (lf 3309923) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416589989) (lf 8264925057125391384604) (lf 12416589989) (lf 12416589989)) (node (lf 96718788228421268288241712) (lf 16845946950) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266164902) (lf 130853695766576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 819744752848519196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 7822284272944942678060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129757137731780) (lf 882806692436803640) (lf 129757137731780) (lf 129757137731780)) (node (lf 141303419347177) (lf 7305793455477668479024) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957885309074) (lf 14227767331) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 7896161332227578953792) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 9445408580458776805384) (lf 135804116066455) (lf 135804116066455)) (lf 2056427))) (node (node (node (lf 1335443) (lf 3408175) (lf 1335443) (lf 1335443)) (node (lf 8191210140077751713934) (lf 8264852997332330070040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 1130511268139532302) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 1130494776941264932) (lf 614467) (lf 614467)) (node (lf 13429734148749317144620) (lf 134153572876356) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724190736521) (lf 10940039198) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695688749) (lf 98967723868206) (lf 62125695688749) (lf 62125695688749)) (node (lf 130856783577230) (lf 1130531062973005892) (lf 130856783577230) (lf 130856783577230)) (node (lf 7986913395) (lf 9445804919216218685488) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 16107044931) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549291054145634328) (lf 7231916385199915925512) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141303352131776))) (node (node (node (lf 11074084997) (lf 3473723) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 7896017195049270280216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575901) (lf 1130504671472320532) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 7305703369191469744150) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611021453) (lf 1335363) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 8264952079822667284510) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 1153011674963247140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192090799) (lf 134155988795496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 8855401021365870575662) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 1153059506604736582) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 9445804936808404729936) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551422750854) (lf 7822122127965194256400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 882790748243132424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 81373255860236) (lf 6510321749) (lf 6510321749)) (lf 3293449))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 8855446045267516456984) (lf 11745419399) (lf 11745419399)) (node (lf 4228309023) (lf 1130531059885998102) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 135250937036836) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 774708756306296856) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936768500368374268044) (lf 131951999451166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7046995977) (lf 1130538757541249062) (lf 7046995977) (lf 7046995977)) (node (lf 62129722695729) (lf 9445624768634053771300) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 1080963973643788342) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 8265105214304626065460) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 1130537662727225452) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249001717)) (node (node (lf 101165338640532) (lf 8855211853688846254096) (lf 101165338640532) (lf 101165338640532)) (node (lf 1405158271937331224) (lf 1153059502443986952) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101321431) (lf 9445480640251838119948) (lf 15101321431) (lf 15101321431)) (lf 3277079)))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1106053) (lf 1106053)) (node (lf 990895282651873420) (lf 8855301925681393827856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 1130538755796418572) (lf 12953526425) (lf 12953526425)) (node (lf 827427) (lf 7305703364793423233038) (lf 827427) (lf 827427))) (node (node (lf 10268778629) (lf 3342697) (lf 10268778629) (lf 10268778629)) (node (lf 15637880997) (lf 8264952078723155656732) (lf 15637880997) (lf 15637880997)) (node (lf 11806492703664571351088) (lf 16846225512) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1908967) (lf 107764488110136) (lf 1908967) (lf 1908967))) (node (node (lf 44531361898509) (lf 10469531676) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 105564659515436) (lf 96218744414351) (lf 96218744414351)) (node (lf 129757137633420) (lf 936849887965347896) (lf 129757137633420) (lf 129757137633420)) (node (lf 141303419347121) (lf 8560181059691454447664) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 1080981571400237142) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 117660629778496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108003719927611542) (lf 107761266884616) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720445434319323198))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 7084324427007554584600) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 1044920335231418382) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 8560172037099036901396) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3342711) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154468875) (lf 6715389548831227346974) (lf 3154468875) (lf 3154468875)) (node (lf 1728707) (lf 1130504672546062372) (lf 1728707) (lf 1728707)) (node (lf 16175177957) (lf 127556637229126) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559497) (lf 878297596391964716) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416605713) (lf 8264961095818015064110) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223377) (lf 1130537660042870852) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 9445777902016500924472) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879239) (lf 6346364587667236257808) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 698139315229851656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765570287955020955674) (lf 9445561702846107680776) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8264961083723387158552) (lf 11611185285) (lf 11611185285)) (node (lf 12953559221) (lf 936833944576983060) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 9445615753738217619478) (lf 15638241445) (lf 15638241445))) (node (node (lf 11611119757) (lf 819734301515366416) (lf 11611119757) (lf 11611119757)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 4765294601) (lf 882796796832153638) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 135255768875116) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 1080959579020197934) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 131953073193006) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 1071971070926241872) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 1677910037) (lf 6420178585559972954128) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 936833943771676680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 91268860657676) (lf 1843421) (lf 1843421)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 8264852999531353325596) (lf 100617059360903) (lf 100617059360903)) (node (lf 516127) (lf 11007123492) (lf 516127) (lf 516127)) (node (lf 7986798631) (lf 107763280150566) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387271) (lf 864774695835664408) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709974640019669132) (lf 8264925065921484406828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 860169) (lf 882802294390292528) (lf 860169) (lf 860169)) (node (lf 70926083956785) (lf 9445561719338782097446) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 86321931657349) (lf 963875879145463872) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 1153059509289091182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577798329)) (node (node (lf 237595) (lf 7822203192758487072784) (lf 237595) (lf 237595)) (node (lf 101717107974297) (lf 738675560435449868) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 9445624755439914237964) (lf 14967038111) (lf 14967038111)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 10551960965571011592206) (lf 117657408552976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499755) (lf 16845488142) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 9445669792535699652622) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3244399) (lf 1006739467) (lf 1006739467)) (node (lf 15637815433) (lf 100066027552796) (lf 15637815433) (lf 15637815433)) (node (lf 869299194305118384) (lf 16375832692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1974505) (lf 129754720993336) (lf 1974505) (lf 1974505))) (node (node (lf 26939175837705) (lf 819744752982736926) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715651750) (lf 8265105209906579554348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 1130534360702631992) (lf 16040730767) (lf 16040730767)) (node (lf 132506789224625) (lf 8560226095687728234544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 8265105231896812109908) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167513) (lf 129751499767816) (lf 5839167513) (lf 5839167513)) (lf 8657969249))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 6715398552731947221016) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 1130534357884059662) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 96767089967126) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 8855211861385427648542) (lf 11611234443) (lf 11611234443)) (node (lf 14295801989) (lf 1130512369127571492) (lf 14295801989) (lf 14295801989)) (node (lf 1080994218402152620) (lf 140750776959046) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 936845489248256140) (lf 878307491996762156) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11216124826914795126800) (lf 8265006131814288850990) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1974481) (lf 1044943975603830854) (lf 1974481) (lf 1974481)) (node (lf 1675403390463279156) (lf 9003056050843736145988) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 100615985488007) (lf 7895891089861657165840) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 16845438984) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 9445624753240890982408) (lf 1810587) (lf 1810587)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 7896071238244798824472) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 1153006726691160084) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845))) (node (node (lf 25839664226315) (lf 954852740864573456) (lf 25839664226315) (lf 25839664226315)) (node (lf 90673421238059478307651596) (lf 105563719991326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 860231) (lf 936839992360697894) (lf 860231) (lf 860231)) (node (lf 62129856946281) (lf 135256305746036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 7822284277342989189172) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704818709) (lf 1130538760359821392) (lf 5704818709) (lf 5704818709)) (lf 7986667575)) (node (node (lf 31337759285257) (lf 7822131135164449013776) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1130533257969762312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810589) (lf 108861046964236) (lf 1810589) (lf 1810589)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 11208532105) (lf 6715389547731715719196) (lf 11208532105) (lf 11208532105)) (node (lf 12819292335) (lf 11811553307) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 135251071254566) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 1008889885857701912) (lf 11745239183) (lf 11745239183)) (node (lf 61026184060967) (lf 7822230229749414133804) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027366541) (lf 936845489918836784) (lf 14027366541) (lf 14027366541)) (node (lf 132507192107241) (lf 7305739412282139934768) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108257235077) (lf 1080971125838446656) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308953267) (lf 105565330604086) (lf 16308953267) (lf 16308953267)) (node (lf 5839052823) (lf 9445363544462503018504) (lf 5839052823) (lf 5839052823)) (lf 17248886969)) (node (node (lf 1302683) (lf 6715425569931664982032) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 792718755963994124) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695248) (lf 9445408583757311688718) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 6420169582758764707864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11584834534455200006170) (lf 792718756098211854) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876131) (lf 96766955749396) (lf 1876131) (lf 1876131))) (node (node (lf 765696608578928779) (lf 3375473) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1044931881714614408) (lf 7896161312436369653788) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620231119024) (lf 17180917787) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726059) (lf 140749837434936) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 963859941058854942) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781505959233624260750) (lf 131952938975276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 1130512371275055172) (lf 16040845455) (lf 16040845455)) (node (lf 8892402629997261095088) (lf 9445669811227397324848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517546404981246148614) (lf 15033720928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859460773) (lf 123159530176596) (lf 134702859460773) (lf 134702859460773)) (node (lf 794709) (lf 140746616209416) (lf 794709) (lf 794709)) (lf 17248952545))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 8264925054926368129048) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150015983770) (lf 738675560972320788) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852630117) (lf 9445471638550141501462) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 1130533259848810532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960495) (lf 134154378182736) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422724115) (lf 11544059948) (lf 3422724115) (lf 3422724115)) (node (lf 97318524526737) (lf 8265096203806836424750) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948497) (lf 1130534361642156102) (lf 16174948497) (lf 16174948497)) (node (lf 1675403389523623988) (lf 8707908152260916215888) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7895918115861830975622) (lf 6346382602065745772560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633258007) (lf 1130494775062216712) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 9445804897225986129928) (lf 2056403) (lf 2056403)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012479320070) (lf 116558433779736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592303) (lf 1130511268676403222) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 114360215797796) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750411) (lf 1080943082922860560) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390243469) (lf 8855401012569777553438) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094341) (lf 1130533259983028262) (lf 7047094341) (lf 7047094341)) (node (lf 62129856913457) (lf 7305703376888051138596) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980732527781374738436) (lf 12080930868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607889) (lf 7896161325630509187124) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (lf 16577781975)) (node (node (lf 10330428896601853558792) (lf 6641602564839673528336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813337) (lf 1130537656016338952) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338079) (lf 134149814779916) (lf 6510338079) (lf 6510338079)) (lf 3490065))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 15637815463) (lf 94568469331996) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 16845832248) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 108863462883376) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 10201096216) (lf 96217938911367) (lf 96217938911367)) (node (lf 91276186993368266130636814) (lf 7084369473998944649260) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906611397) (lf 1062946279485440048) (lf 15906611397) (lf 15906611397)) (node (lf 132507192074449) (lf 8781478938181588418608) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 117659958689846) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 9445399573259522048008) (lf 135804116164807) (lf 135804116164807)) (lf 135256306679992)) (node (node (lf 10478020865789331144716) (lf 98965710602256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526453) (lf 891797947766325260) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095056) (lf 101164599672846) (lf 123709958095056) (lf 123709958095056)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p30532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98a81bc22d0cce42021e6c079046a0f3481b509781fa00aa807c22d201d4256333906aa12704f40e7819ea1231f0404250778b0641da452c51b0b85161e256807b0b0e131a39ac8b5114a1cd20e6c0650399423e2e9856aa11b002c07244bb80a612ec2b185c2a10b01748425023876e3fe481147cf91661f3a44bc8ab112d203e4078336a1172064426889ca1130b3405648439176210c20f50878d2a18ca835c22d20d5421633790230e4e1d6445788188ae31d8c1ea456d8ada16cc2b85083895612ea809c5d50415203e809880e8fcb11c41e78423092d183e45987e48c13183c3049081876a098a811c22d204541fe34c86a6a0fb189483dc627005541e628085c2a0ef15fc2e15075836207aa457c84d115d221645a88850c2d22a645988a8a0e7000c0724005800a067a838c22d00ba408e3379022a0df1f7c3fd506d845a19c4131506b85ea0982447c88f103141767fc905ca0d318a4369500f85ee09822c8c4ad201d163e2c785b90b21419e2a3858c9f0b12ac7c2506587824172447c84d111e1a2a3e3c8770f8d0f5e3408071098d0f561ea842b07ad3fee1158ffaa0bb08b482e506390261f4e45587d2a0c3004c00781bca0bf003c0df505d8cce019413141cd845a04f40e683b504c6067c40a87e791321f9a1d7c25303020eae1d784230755416e0d585ef0b19180e29d85e90c0541665ae90578886111457e41c583ba076471041c1838a006c0e050559db239a41c68e2c9c37415471081d51c3541560ed81cf1c71414e0a08182a0a3008405c8f8c9043228c410504f85520c12826c65b04b5412e1678af6a093157c2e1504781320342822c0fb0055410e35c852084e711e423d8272a08311dc1e7461b8c32186c3694f7d9efa0c12123c22b00720b3c123503f8282062281ec17f075140ee04c81069e3717b42e14f199e323c6c36b8f169f3707dc7cd85c2a07308d481bc68304e5128623984a0a06b16c42905033869e181e206849e8c0b181c2d886049097231420f8859109540c61e388bf917e20ee458883a844b11ec112502f8ab22912107c1f5041d40b62068496a05711cc36945eb8bd617fa814c5490e61409e45a88a4a04b08dc15b802aa0470edc131502188e6125a80fc01d0c65407618586d28e7b1cf480dc80b114f22644535019884e10e41735017846a19fc31947c19f021f0280ac06b0139201e40388b50f8520c64558830a02722cc416501189da134c5e64c559a320e1c62a500f809212ea806c6330f0a1cb42e1500b88be121a804c4470911401e2db8508a00b001c05650038456091a800c06b00e2148a395c7850e553ffe3e5880885b70b6c21f4ffd8bd217fa395c72b0b853fee1c3863d007a09227fcc3e5101e22cc41e409d856a02740834ff79fee046c0868e009fef370c08a8dd89feb05040c24ff3835617bc1134f8788f23e1a7f8c1f108ce064c10c4fef8bee122c43e887f10a9088e0fb822289430ad419e831a831b2e4c3cc8ba6830f061c009818c893f1284210849e8f5f153c28a858a8f5b00343d787ac9fdb17dc3c88feb9ed221e27f4c33d1f511fae45887ea8ac318f4123455d8aba15842e1430f813a0c3c0834fe786ee10fa7f2c5d30a193f8e3a4877e9fc312b433b84c69fbf0dbc1e84fdd9faa20fa7e9c1f51fa5210644c88409fb712ac119805500553f662a385c2986f174c2e148939166224a61acc37186a170a7ebc88b1fab22d44034143828610fa04fc1fb013d21ae446889910d53f4e2e1842904213f463cb8b1e9f9f093c0154fc38a2a144c18d47bf900617dc3df88808ff33f0c3fc4fcd8d720c6a7e5c23504e53f260a081bc9f8f041418d4fc588b208327e1c8bb10f13f060be816b00553efe0b38177005508362ea820c9f7b174c2b442258be207dc08282249f6f07d47db4fbb846a1a141394fb988a2126a3e5c8ab0f951f8e44c87e2912322ac44848698fbe21ea40fc8b7103d1ee63dc88689f6f175c229820e90bb217443b880c9eb7175c7ad4fb5906a22c43f84fb38d3a1ada7d8c3431f4d3ebe45c86f29f5b0ad418b4fab8dea22e645c88bb113d22860c084b70ae11eee3dd88a09f53114424b4fa78816125a7d2c4011ec50f661ec8433063d3e8e065820e9f4308dc11c843e9f3f0ad4176481b884a0c5a3f7c8510fbf22dc3f747bd90aa04843de87de8f57115415a833b049a3e7427e82e885671eac40d82b29f3b093422a82e69f37051c1114f9990a220ce45b88329f2f12bc2e14f95819a095c1774f9386de3e4615a8455087d3e3e22b817109193e36107820b08ae06227c5c3f903d53e260bc81ec9f0f07dc0d482229f0b195c25d4f83900a3e06459880e9eff3d7420948578f7e215a441c7ab1106185a7bec791118220a64518828904b22ec4124f7b828200aa7bcc1f704493dde2a3856a9eeb094c1504f7383e20cd4230848b04363dc64278f6f91761fe27b6c8c3100321fc4004f6b8fb23da645d88b89ecf125c21183d09ecb0ffc7b1c44f092d3d8622a82e89ebf122c7aec8b91176213a7adc1f5019e11641074f5988be111c0f783230916029c42a82031eaf1ef43fa4f5583de029c1018121091f1fbc45b87da841b07d40b9820c891b07d41064413891e104c2464f5383de172422382009ea307c42ef846104313d3e1f0845d09193d3635084390b85) (ReplayFast.packedGroup 6 0x46828dbc2a905ad46d60508132a36709941ea517ba1560c5a2e8c5d11f1d1e963d2917aa36311cc18b51af881646aa8d6c54f029146ae1ad88aa9f6311cc7d85193881e464a8d4c587110e0f428d3c6bd234b11bc2f28790a34711cc1a48496a34305c41044fa588e63e92834c62320d1467e238849685870b0c1c748bf917e1e4a8cecf6d04393f360698fcca33720ac182519988e6465e201849aa21f1034887482b900220aa2f3c5cd0bcd46561328316a327114c24d519186b6127a8c7c0c51f6d46361a1849ca31711cc1a5849c9f4b0d247d251558ba245528c4c53f0271461e20e82c30721461620886970549460e048840503d9460635886ab0c6545fe231878ea2fb1e7c8bdc53b0c09430e23890c2a2f303dc18a5177881e22ca8bac7a1226545ce1f98496a2e30d5424f516b817e45aa8b7c24d074945b635e8790a2d702cc015516981d6027a8b3c351049a0a6a8b2c36f0751458e3299082a2c3062c0f6515f8e9e063c1ea515d917e1e3a8adc0c7027545660bc856aa2af20ec3fe51558bd214ec2ff51538a96052289cc5d122714546205914f811607aa8a6c24d074d4466228833d2231452e2a3858aa2930d548a3c7a1228b103c24f514382f20ea28a0c075005544fe35e8faea27b022c152513b8ba21e8c89cc5e90c01180e2e88602a26f1e8424e51358d66031c17651338806127a898c0f7094144be03d8fc89f5f3ebc3c846038f4a180a896c8290601446e3ab8365223544ae23883f7093544a6237878f1eda086a893c153040144961d6912388660ba2890c497085a0ba288fc17f0919447643288c2a237212c3c9511988e6127288bc7570f1d44561b288428bcf179c300511382b60812888c40b221f0d6424f4f6388e20fac7b14e43831e1d3c1e94da384ca0c526c1c47107ea126a6c0c7dd0ffd019e7218d8300d2019c6c04d839c86368c0328d829c87016c02e805f1c85443632390eca21743cc1c48fdca213016408880848977193425d4f7b80e63dea883c67104c10c4e03a8312a20b210c40e82d6a207144c2865101909e122a121c387048543d632d90f4a1ff19141c68085100e092287ec5ef1ef11f163e290fb90820f9287cc7c7010943de31e90eca1eb0154841456580a61592807c66b201d43ce1c48645049143c61b783d2a1df09247eecfdd07c9439e03190e6a1db00e41649002a1d700fc1c38248a1d301941da8262a1cf025c08688aca1cb0dbc23b83d2a1c716c42c650e1834a052286fc5471e35427e2a3909e87d30e1c7fd8fdd07d1437642083e8a1b7114424b842d05d943662f68526a1af17b42c450d58be2088a869c3db03cd43460b88457219f175c24650cd8d661c7a865d0350a110c4e18990c98cfe3f2a863c02b0366041a862c47907a5430e1fa849681371a7c04d50c188e21262422c82110890af615e8632a17f16e429350bd8b7a148a15fc2f90d85026e04d82bea1771d242b350b98bae42c281bc065206d42de2f987a6a16b05b40a450b391123e0413147d38fa60392456c2f5115942c6229848ca15f11e410f48bb86e2052245bce5f1176397c0388fe1116d42b62eb820a8fa71f4c3d845658aca3e1284ac0711fc1421665a8cb70b850f6623b83d8a0c715943bf50238be208827d1c7b5102d3e3603190949eab19f426347298f061ca43c04f4d8b72148a730c47707a122ee2688e5c916f13a473048b5816200aa459c7a3093d22c63d2849e915b0394831826091571e8424f48a388f222862f88f7891331dc424f48878d0a131a25dc4ab097521fe0fa8f8c90fb11347aa487780ba408a43ac7871e9921ce1db90848c130194304456184561582438c5d3114108060f78200842b07c410a421b83e2086a42cc5d71f4509161158244849708ac12542438456090a124c22b0491080e0f78202840b07bc10241ff83de07fa259c4a3096508760f8821c843307c410c421783e2085a12fc22d04bd09861168260897f129425f480390b2200a3fbc8590fed219643f8864909b21fc43e47b7909a1eda3ebc84d0fad211e43b88468f6b21dc3da47d590ee1f523e6c8770f991f7645187dc906b22c441a4863916e218a3d9c8b70f65219e45d8866906f22ec41b486f913222b2424c8ab10911f2645a87c88f5322cc3d44617910e185a2d7c8750b5d219e43785ae90cb21cc2d7486390e216ba278c86709e1212643184f0908f2194278441f9092107a422c847083d1ece422841e801b1ecc00647b18f6200323d4c7a900191ed63da800c8f6f1edc006501383ea404a2f5c5d10bd541b6034906c87af12b41eb4273846a09ca826c233209940a63c29028848f19041234ff383ee3fca7f4c4731fd10c3e03a830e829307e40a447318f0a1cc215fc237057d08260fa8208841707d4105421183ea084212dc23304b51a863c386a0898f12b4263437b84720dea110c1f70441089e0fb8226843f07dc10f45878d02161a7ddc07d1f7542ae219842d07a142a60d0802a8c171a243bf42f18c161b0a175c2eb084a0bc2853c6570aba1642852c6c30c161a2a851c18300420342850c0f7026d3fb62d885229f2711dc7c947f58fea107c43f88489033213440c48af8bba3fb23f4c759115e1fa284fc5ed0b1942762f88520a0a3175c828509b846a0a8284cc7ef090942060a285c2a093158c8244263845a)) (q (ReplayFast.packedGroup 6 0xc5c68046ff805e00d45fd455b800e31e427a855b17ee1bec00384f50ab610e421789f30dfe0c6a57bc427085e125a4f9c9f3084e10bc8164a0f8b7a14a24f9cd01000e1c2463c8131115b22b44f689e3064e283a4f6c3230656279a456c9dd13e60cc44f646ff8a2a30822adc6fb17b22ea463c8439085e156c5de83170cd634048738bac8dc3018c456455b98f21bec00386490e122ea435b81fb03f218b4315802b0ab62f641418ba918f209e45dc82c90ee21b82056cfff0159156e2ad828304f22f0c5ee8427086a2ee41d382c915ed156e5e38bdd0c862f6421c8427085e16dc21a85c1177a0c5c17b8d01175a018c37f8051051e2ebc2b783a90ab62f0a37fcbbd177243b47c1900e8ab7156c1c58b208dc32f0c213842f17ca126437086fe8df7001c34e86fb179630d432486b6986b2fbc6464c3380a247725e5c42708720b9c0fd81f91fb6144c6108bcb09962f1a610c4e509b234725f7c007184230cc27a8513186a139c26d8bee986b2f2c2668bc69867308463c81f903f630d47ed84ef17522ee45e782c9007243dc269880917961f2c28e81d7175930860fc81fb184230cc7ed8c35986a139c2768d20986b2f3c26f8bc69867308463c81fb03ee13bc5d48bd917722f3c36f82c921ee046c4048831186a0cdc5d682f3185304ec0834c2189de308463c8ba917b22ee436f86610c7a47bc87b4c2198f210e40fc842f03f63f6c2778ba917b22f1c36f84cd179614545d6831b021a0be429b853913e5307e08e811718052fde08b8bea97df144c68e4bc18d3a405a3d4c233046a0a723bac389076e2552202c1f903f641f2003cc33000e33fc5fb91f9080a33ba374c6d70d1510160298c4500922f0402a8ca9005a076426c84eb19e633dc28a8c1f00b2042c12383cb900e0212003c007192102ae20283a4800f30cc00385b71979001e0038bef186602ac8ff82cd005a47e4802824710121f2c0eb85171759075e04b810d0159053664284cd191902ae2db8cbd1751001e5f58bef1866001c8ff81d70156136c28b8c2e8157017c2528117059a00b404b84db099e349402a80531972314c1158247100a202440687a90f961f1c055814d0109075e0168513022e0b3469b86e70dd21f0c408882f066e0bcc3ba80531896145c6148f8d2212334c0e581d70cfe3f2c63083cb1a151dd62db850e8dd307e42de85b70b8207ec7ea8247210a3f6c2738d1c800f16dc28686e917de30cc289800709b21dd257bc38915f91dd621382cd08720bb46a0823b084e16dc21a85c109ca347402983ad189615ac1c6855915ed001e32090ed101a1f1c40487cb022e0b3401680ad000e025c042877509b20774685851d184130fe26c84eb1a651bfe2418b0c8dd32fbc61981f90b6e07ec65691f3059a01fc213843905da0a6c2db91ff0dfe143c0298c3f08221ddc66381d90dd228ca656ccad17de045c1668c33005a09e465a8c19012e33848814cb58a2e147472f84d51969440e01681dd2211338667087c2995b09e41418caca00b401402a8049177140165e38047196133863e480ac981340140424befa3ea31bc5f791f519261a6460486db0c8233841234bef986647d46498c090d321b6c5f78641005a400c670c80911221a9a665c1fb03ee47da65ec0490a1d30d617c810d066d30ce8fa8c32981330d48f68c089867332c619842708720bb40fc842f0b6e07ec286850f095600ac11a83171a0230744978c352406302261ac2c9059a32f260ecc1d05f20bd46704c1d8b7a16dc2e08c1d05ee30d2680c1fb03ee440a665cc33084e10e417681f9085e16dc0fd81f719fe2fdc6808ca9059e143428784ab005608d418b8ccb125e0bf460f91038a72041a619c42708720bb40fc85b703f630cc67f8bf723ea32a4167850d0a1e12ac01582351996440c1238cf3100a19c40348f8104c207dc48885170a72307c06e88c8a3eb07e42db81fb23e530ce0fc85b703f630cc8f9cfdb0a1d30ce217842708720bb48fa91fd062a30cc0fc85b703f6480c90091f2a40b333c17a8c24a4072fcc5f48bef05ea0b2c4975201885e109c21c82ed23ea47f418a8c33059a24bc8ff85390a6e2324196893ca3ff16dc28651fd8b6e47ee28b850ca3e311842444c33884e10e417681f903f647c40158c09046632f416485b70a1a14e428b88c9021a30ca881c5b7220547e62db84b10a1d47c62db91f0a3ef04ac08351f583f216dc0fd823523e700ac8f8c4ab0a1d47be7ea888b0d1524be0fc81fb125e24ac01551ed85962fba8f5c26507f20a8a8f4c4110d2e07a402882a4a3cf1aa43578632a3cb17bc3b181bb0b19478e2e49126a3c306d40dc802aa3bf17740f785c910c547761d191bca3b70aec18d51d98956141a8ebc4790bde06ec11151d58b9247228e9c4790352087a8e8c5ef035608828e7c5ef0356088a20bc4170a0d21a62e491c910d217da20bc6570aca420c16cc0cb04210b5616c841705a9471e1a391c6a39b3da47b7846f234a086c35c80d30a51472e29b8526a39311340538202a38f099418c51c581e2130c29251c38142034c09b519d88de46728c2c09106ba46128e0c171075546de2228323236d46fe048835d027518a632886b70c521d328dec65904b546ee34b8780863b17b4261852886330c742168318a37317b40d2858ca02705cc80951a188ae) (ReplayFast.packedGroup 6 0x300e22e83230552121420f83b305fd2fce02682e504b52f4e2e184f30a4d13fe27f85c2977319445e04ba984e6088a507c559071a05824f9d0950bda19342c889f18ba63f623e2c64d00fa420c7f086ff8ba6437a2dec1f903f630a2202c38d04910f2e37f83cb176904a60358128879732441e58089000e13f42818c8909ba32021e5cc91087210bc1e58007007601c4037806b062a10142de89f10f8a33ea4f8c3cb000e00ec217806f087201ac18a85bd080a01c46488bd30f8b2f0c27a84e9175116f603885bd0b8201b42c589f1011616744d844058796001c0388c91183201c44f943cb982a324428183cb080a01c40358bc30ce6283a1e5cc91182a140c60183cb0f8a024c5e184ad17ba104414e47c5992213f45f943cb9922305427e87c503f607d406886ad07962ee464243cb850a10e42de842f00e20f2c18a86d30a4d30560078043000d300e0fa81fb05ca03425d4cc0319ed2c860208647200527ce2de806b0a511f160fa81fb0d66034237fcc910dfe308427a8c3e8dff1f1460a8c91087216f421784ad17ba2ea40038077062a30ac29384ad0f8a2f7464884f50dfe139466746ff982a31e425687c517ba2ea401d800700ee32442178439062a30ac27a86ff0e1227cc147840d203214e445649f389ca34ac59089f2975332442818c1f0a2a2ea260fcc910a06307c2898ba8983f16f460f8526985719dc34e8c258dee1b4a37fc4f509fa1bfa60ec01f203d306621c842f0d3a1bdc33986d3183a145c60c4c1d8b7a1b4c08185228f8b31e400780070f8a30746488c15001e30ac00347c5982a01fc3e2825d184930ae324869d0dee033435b49b38c8e43aa4d5c9ab136605544e149ab82b6055c4d54c25801e001c02681f90b7a17040fb8fe1053610443b783fb037a16323e2c4e5001e001c025804f1892333c0ec800f000e01340278cb10096312460a802d087210bc5d482830a2a3f0c6838c251f760e1c88483b10f8930a6119804d0055307e27e8c90983b32442de84fd0a4130661338314982b305464884f509de13946924c1589de13ac6a44c0399ae0bd46154bff8ab20e2c5224bfba11a067a5fbc1b103cd04a60938129000d2fce2de900097df188435b4be985ea07441da91090f82097a5eec1f903f608d403e802a97b307d42db81fb01a2013c2834bcf8d9a0c6a5e5c5e504352f1e7b88488901f2144242455b9042214a178c2f7101e403a0a6c3c1165900ee0038c7917d6043408b8c1500d62ed2003c00705e2156c0fc81fb007608cc0238291005612b427a8bc28077001c2ad84f5190231e4178855b17d610e4217803b18de0b2488688090f96075c60a8ccb0a2e145418b828502992f0e0a68c80975f12b4291455b85e2156c11a8bce975b12b4290492f87fa1f560d886fa8ab70bc463c8439084e10bc0fd81f7175a0b9c3ea8bc3175e0c5c0838109125e156c5f5492f979624ba5d7c7d517722eba5e1c7d5177231e45d78c7305ee324a5d7c51d19091f562138439175a0b9c64482f118f2001c5e187d5183a2ef45d782c917a62f1c26f9204978f24fc5e34bd3985e0bd466d4baf994a0bd460c47d5991231e45e1811b085e10e418a8427175a0b9c00381f50b7a2f4c30f862d1256240c16480a3194a3064031852701ca1f5440b8baf194a3e3465c4bd385e22f3e2db8bc70a112f2e04689dc978f07e40fd84ab009200aa5e1cbb905e207e42db81fb17fe12b45e1802b009214225e1cc89085e10e418a8c7917e62fa408a82f5026e232a5dcc4d11911156e1648c6e879710e421781fb03ee041c28e831686730f2c12142f18ab60bc42de85210ab60bc45dc8d33179e2fbc19c8007087207e421381fb099e2ef46908fdb05cd2ee62ad81f90b6e07ec5e18bc717962ee25e3c2f10ab616f42908427087208ec173800717de156c1788339177b19245de4bc3800e2fbc2ad82f10672192421c81f9084e07ec26a84e11a3a3f6c1738bc3177a34f25e1c5bd20852ef634e8baf8dee1ada5d6c1f90b6e07ec5e5433997a6352426a8d3685e32fbc64682f1000e10e4213864906721a7437b827905ce1ada5d4c4e509d6348219cc55b0b6e0ce42844b2183ba341a37dc76307a50ce663c855b000e0bc4213843903f607e47ed82e70672307c5d685bd0a4e221c0fd81f9095a08d401580531fb600b4213843509d6397c62782c903b21bec14183a51a1e0e1c4ef8a2d01ee06c47dd46fb83b216f42e08c650b1a016c87f87691aa50ce60fd81f9095a08d401580531fb612c40168ba9179e2f64802811b0dc60b245d78427086a0a0c5e183a504860e1c4048afb10621c1c19c848317c90bc62ad8c7903f207ec5908ba9179e2ef408d86fb17b20bdc33586e3178e3f6c5dc803905920cdc417882d1faa224c1789002978f2f3c26e8bc68df72c845d48c790ab62f3c08d86fb200d2f2e7ed8508975b13ac6014b2198f2156c60f8bad0df62c842758d4e8df7109c21c81fb03f23f6c17386fb0ab631e4003842f0dee147409a8315053610344564b21887207ec2ad85bd085e07dc35c8b20975b156c8034b21862e30a429349f380ba424480746fb8ab62fbc0fc81fb17a6352427086fa8ab72fbc2ad8c8c8df734947ed829e8ab727cc21c86fb084e156c1738a0f046607e40fd84ad1f9d27ce21384390ab60b9c37d842f04f2))) (q (q (ReplayFast.packedGroup 6 0x41f635891810e8641f288bc45508122aa422389a3133e118c5a6911706de48c491a8ae523e61fec3ef926122dd44f63a786b90f25445e5a683291552111c2318b8323ee44f488b8ae523e63dbc427848b031a1acc9369264a27b102422392610fbe214489e5117970647dc5a6832908122aa42238463222e44f6245818d227a46ea88bcb83169a102455484471346267c231884f10a23da43ef9117174e063466786bd19fe16a43c68ba304061d3c0d580a11f0607a4047808b208a00ac812809ea22f111c42887df0d6649b410185cb173e1d2488b526d814249b2848c45521220e92937c10b1b5d49b6126835305d547de5a6832908122aa422384630f2a1e9c245884f10a23dbc7b487df23e633fc9308ae5174648b40d586b303d2445c3a48767173e416c2c785cb0b6616448fb850ea4d70684822521f8d46487a90dd21b0ffd49a63a3825507553d6658e82a9014e0ca4223840909163d6442885cb0fbe207c5cf8b1105a2499e3a49246a4cb111c3fd87df0406172c3598b9f0e9243fa931c6b305d549860a581790402172c5cf525f814e3742588c14b02f208040ff85cb014e2c428fbc0a104050eee8fb8b8315522d3458e8ae5088e0aa41dd525d88aa1acc62743bb81ba0eea53ec48519e6111c53e525b81a6472a92cc06b00e6079292bc26507a144a689488c4a4ab023c0f652538d9a14dc39152519a0e493e7b682189c87341c7218218a48717c43669242a49b16cc287524b811e03e2924c7df065e4912914c17906e248a2923c23b07554916428848aa48704148e55241847248127e6d1a51f9a2f2a91fc1ab19b548f66508ca31f2548ee2d8850ca47311e462981a904ba0bfc91bc0d3043d48d60fb847903520f4c84692338f0e0ae421f523188aa09643a383a6877707c47b788250776210a917c5ed239547ce2f291f28b5b16b418050a9834e42a2916c2590e8e0eaa915c6970e3548a60d09152a08b040482252279ee2086289ec69706a60934912913d2071489634b8353049a0a72911c41d05f60f1284bc46b04353e46081909681ff07e41b88f9081f303fc07c42d982f60b62910c23b0749449e06e846b224d487e8db921d90421fca90dc8011052213c601521985de1c3c173521788aa1ac412c82eea42b05a40bd802aa4271fbc24552118352336a907cf71091540f622b903ca41b3dc410d4abf88be118455f520b85420f340f54b4b86520cd45a542bd8866109421c82bc944f29840ce8a26a41310cc21283a681f303e40154b7b84463e6c0e14a4f949e2dec0ca8aca93370dcc39849999332266c3195207866a2a9a902c37100550eee17f83bb0429480e069811ea40305a40154bd98b6e2f6428642bd9f420af421f51ff86520cbc57751fd809a411a8fbc45f23ed47e63f784129fef3fdc6e88e81021e37f28fbc45d165d47d608c8dd0a3e7037410d51ed887e3e8415c8632a3bb096417551b9978e3fc28c3cf7109091cb63968632a2db04646cf515986c23a328a6c25705d545060bf8210872b0e541774d0b8baa342a89ac2b90d4144a642b8488a24f178c10d512588b2033c1765123831e079a69bc4571a6d447e0ce85e30431445e22a824d06a64492886c45502fe033c108510784aa0a92881c0d1208e0aec63950ff86a63122875cfd9062d43161a38fd90e3942be319908d04e20f42848c43305dd42363ae87610c6541f61a08d490856334a835c52b20a301fc092504d82960d8c1d450438d8a1b24319501f86de431280cc4570919401612682a49fff11541a08259056a0ba27ecc6c70d9618ca7e7c03d21fd206e239881a98df1e646374a0f807a283a5f4c05d17d13f0622491869f5f00448284ccf88da45b25eec341199d1f165ee87c4880b191420249ed865227b27c1c54f2371368e2f291289aa7112c8934d4f86ae44d26a4c4552299090e01e82429a83018c83542b3845e0aca424c4a7109113c625384f0908f129c4234d078bca341a67fc46919fd33de2f48cf6996b17a465a4c358b9e30d269ec069220d34de2ea911e90b307d442c4d3388a6083266dc5f119b52fce32a8bf297bb12b45ee488780fa221a695c055209934962378f6f1ed23472690c475239d34762f28d0704321d3c0c7858c9a1f08442b2850e9a17123410780991f81341e237878e9a0309948204cff8bc2445a67dc75d0ec2479a67bc5350a4d33ce222832f090933be2e591c899c317947b78f6904320ee43c74cdb88f604141134cd7856a116417382e9019202dc0158267053a0a6c37b806b0631334e66786330f0a0dcc7c84ccf84d21b2c7d64ccb818a404a60ac3570d2e305265ec1931ea132e60dd90ae996b173c29a85fc8b5b3da43c8878d0b5a0ef44214cb1843636040914cad88ae0832654c5e3032a0862652c33310f9206e1a5881b093112862ef87970bee22bc43c86b91ede1284069821a992317c4646c0f51ef132267f5878e98e711dc6d14c6f88c61af41958fae98cb16c42dc8c618e924562629c1a908f20f3a627c24d05d1312e18b831b01324502622c4551889312622a8407049a3116891914c987f10b421083530d660bb261ac5350a1930be03a9038983f307c2934c2b80a641248b14c298bae083a610c5370a19307e81d80770a41306634b871c982b030c22c824d080e3e741528433011202341d281692049) (ReplayFast.packedGroup 6 0x47de22a825723ed49e623a849a8cff19fc36952518e9e063c9285277816e027a93ac68d0f0149ce3598c18a4e315343ad926f8e86266a936d1810d4218ca935c795093d493e23785e5249e4692771c46f1dc5499e1b783cea4cb17c4930c22300e63de292ec45502f60324104525b9cd637f417e8e86a47b411410f409d813a40ec176523988660b9a835d06b037948d60218092a44b17b4290510d8baa44326f6d26f1bd948860088106a43f178c2378cff033a493a77fc46b1dfd0e5e1cb843e9dbb17c4111926b1ef1048e0918b9308063b728fbc04305cd3b8e15a83151f5a034c35c8ee317952f3e0698bcea19309646224fff9dfe2e9a797c475092d3b7676e87951e5d3b760918b93069e3d8c76e8ae502462e4c5c184671e5e1e845d38eff169a3db6239834f1ec93cbe0918b931e030d3c24f4edd82462e4c1a784751ec9335e152829d00de40e2411c06f2191048e20381228d4b1a2437a412388fe1a940c6847f19ae2d3422f86a5174e268c4cf80d714d2208c0fa845502460f845c1836f1a9248c43a18edd08f22b9477fc6bd23e63b8e7b691a49dbb48cc319908d04da0f42091c47f01ae29a4041847f0d4a2e9c19a841310a61f74126882303fa0b041be8edd1e0a36bc77182971e5e18f412288090f9614c40928123012e00e40574edd88fe1a943d34cd788fe1a945d3833501ae29a441181f5067639ec4d1899f07c208545c142b18562220a669c5e1199d1a9641181f508aa1a9415a8341133e268c5dc824d05d21aac669842b080e335c0b483a49a3b0d0415a873697731ac47ff473788f63472352c6d51046115416080d706fa29a44cf89a3169a0ca41268353080e1a5c91282a500de1a941f091f717051a9676e8efb0c7a0914404880b1faa2244453888b0d161844309865f0cc6198435287371f963c0c77f8efd1e021d745dc521b8ec606ec1e9520383260f1a8fbc36f04da35241d2874302f605a48c0902505d145062ea9140a37717947f8519b819e445e2eb850c9047208c19a9117174d08561b792311f261e1410a511790460c8488b82b524b9445e41183291699208e22a8463222e06348cd836f049a0fb41d383a502962aa4223848b0e9221445cf87df1045466e06b9117031a1e9c5348b8307c2101c74f516fa3e62b9288bc40708aa445c1b7899f134648c412683531a9248941368743230218cc15c82e8a22f035c5348b8307c20d4c73d506b86e205041d24fc78826122c2238a2107c22a5213ac31f04ea0c6a7acc6bd233534763668fc6989f10ac1b890451ef12c4635c925a94fb42640ff48238b9608021d9d2230f19035e86880d6842b0dbc7c984770f0e42ba06bc4631552111c2048c4f163a0cbc06b83b3042a0634245884f24223dbc7b48ae50bca341c10c874f031e46ca10ac3b306de035c204821504ca34041a3869703c20a8a1ddc5ed110d085606b83b308ee0dbc6278b1d065e1024554844708c60eec3f687f31ede2084411842504ca34041a38c53062a063c57280d30429208e23b836f014e268c4cf882307520e9415387470e8608ec7ec90af05aa1a8c35043bb88ee0dbc58e84091346267c8e48cef0b8a2e7c3a4856d075215ac25a84250a9209941a390ea8767035c6278b1d065e2aa4223846317060ecc0c6848b109e21447b78f690fbe33fc6778ba3173e48fc2f685471a3a2b921d9caa9163a029c1978409088e268c4cf846314fa0eec1a3869724d2108421283b30fe61f7c3ee885109161e545888743073e3f64152831b00fe480a588c4090f050ece20492690d2e0d1c4d1899f239233bc2e28b9f0e9215ac7f185470a920eca53ecaa9163a029c1978409088e268c4cf92610fe61f7c3ee885109161e541a386970f061d1c3a183a31fb20a94835872287772c74053832f0812111c4d1899f10460a9c1a3869724d20eec3f987df0fba2084428848b0f2a29f43a18fd9218a1c8c351852b05aa049411d807f054929f61d583a904760dcc16a86a321890eee20492690d2e0d1c4d1899f239233bc2e28b9f0e920ea42b5877f08560dcc2a383b38eca3f64134831681af2aa46278b1d014e0cbc204844708c62d3415480d706de0ecc3f6881d162233bc1689267173d0ece7b7882523e648e457240d788c62aa46278b4d1eb2063458e832f088e07bc5c1869701ae0ecc57283bb23e6037490d40d7963a0aa455480a7065e102422384631046035c90f92608767118c5548f590f2a102421083b314fa2e7c83ec74902f20eaa53ecb1d1552111c0f78cef0fda1f7c7ab882510a2300c0698ff30b2a2e8a1d9c409073e1e0a06dccef173d035e2318aa91eb21e5458e82a9014e0cbc204844703de26844ce907d14fa208c93087ed0fe63d5c41288430fba2084601836b06da0ecc8db82d101ae036c18086410d721b0435f86170e361ed429580330249208e05381ef10460b4411d83a507560d8c3a48843173e1fb4677482383de207441188431eae0d8c67783a90e922e7a83ec0a703de213c42888430fbe207c1b18b1124420b42627c409222e313c83e87a7031a48f283ec2652449313e88b84091552111c2318b8322de313c5d3818d066a122c4278f6919fe2e8c91f8ae519c23a7a627d117068210244d1899f189e1a8c35583cb244a09a483e4c4f856a1154627516fa22e0ad43d3834124b9)) (q (ReplayFast.packedGroup 6 0xd0c13292ff25ee1d3c3b5876314d20a741518ba302a608ec03f85e103fe1fb43f98f690fba20843c581250db20b52982c40d163a4bd45a687eb060e4c0e8c88ba6a6031fb43f9884310424be2183c2a901ae2dbc22581ef08ea1af418387ed252607fc069815323a629a2183c46d1ed22094421830106c609748ff830707a14bfe132834308ea3d9a97ec04723794bee1e8825d06014be620e837f05a14bde0d487e4a06311a43ab903119fd4bd61a1849e8f6f053c0ac87b6a5e709bc18a52f186ee40a63a09028a5df3dbc09152ed9ede3da472184331f99106e1ea8571060f1d3c5d185e10f250c0e183841b0605427e0d8909ea5d71acc95652e9831a33fc91f8ba2a5cf192c3a64c198d9a3062972c7450f054b8e22585cb02b60802970c45d09113f362378fcca23f119c88f52df83420dea96ec6750ec9455e3f88835071d0f1e0ce85e3078e455c10c52db869611cc24c4f99890a3e641c852d9906a1ff296bc473067a12627dacfb507254b563a28632a5a3013402583a4a1d7044c6c5473fa376299a39cc73f0c1a1ce25e5c44505a51d861d48051074d1bee2f2846f04310db62378ce0824711bc5e540d786da089406b83f125a1035e1b692d108ee0dbc96a8b9301ae29a4572846102462c7419789a3133e1bec427916f04ca0f443b0875d031a0d1c34b8c7b053a095415e90ea8df717945c984611ede32a410c86fb17454b4696a8b9301ae29a4572846102462c74197844517060f849688484a5ab100c1b68473089e0d0c24b46fb831e1bea969c48925a33dc48dd52cf8bda3e5a966c6cd23954b2e15d80b9013d4b2622e848495bb065c0c98adca58f1ae40698318a58b06343d38f04a58744a43c852c18576027a95fc237046a0c5a946cf9125190f0e8ab83c2a57b195435b52bb84d20c6295cc7570f254ade94a8790a56b1b3c3688632a4c3498482352af9ed24abc959c6b923494abe23381f11ede3da45e583bf01a64abc42152b19ed24692957c2a706354aa60db81b300554a3618c91db04de00aa945c5d31eed0efe23485e51a0e0efc10c5261809601341d5436d880e0db2882c36322090b662eb845705b148762a785c2a4033d748b7c4450915300e12e83ce910734dc22b81f50bae434442c8faf24010db65a6836d18061e54441916f0f4e11d422b849706424a2c15485f104463de406980fb133e268c5d3846d0d7a0c1441488c119a62e8c42c91e0a403480480c521b846608e41d3516f9106300c1b6845703ea267c4d185f10f422e4c06b8d370bae14dc42c8faf203245bc0b49045005601ec29151ff88f2486a81ec749207905fe3a485d502fd45be0b490450441220e60187951106431e5a68fff88da3ffc57243bd877a0bfa441cc030f2a048c863888323fe2afc58e84450916213c7b7916f169947fe8638b929c8717942378e428fd71fac58e4e439ede3da472150c78f42300a60fc703183d3d6623c83d098073d6486381090246220c8db8c02989f17c462751b78d2e1e0a863c1231eb2220c0848c0306da431c22b899f1346175c42c848d02d24aa2863c1231eb2220c0848ae51806048c7ac8b4d08da0db458e80dd08ae47cc86380a11851431e15488830ff61ffc40f87dd10520484182852b0d72431c9154883a3fe220c59b50c78d4646dc5c94f59a3220db422b92790246360658e8b4d15ca2e9c19282a908da03746c0417f82fe3dda6c0cf5923e51fae1928b4c83bf1ff43f581de96f70a74152806f1f9522866c0811e91070ca41928b0a85af487416b436d86da2aa240ec6551f6516b623688250b590db60918109114211fc8ff8c031106048c94488a123fe2d3423f80d708be111c0918b1d055220747b789a3133e07bc1be810923e6210c572836303ee17c4946842108523de4930822301a603ec1b691c901b607fc2e286ff029614dc5bd83ab1f36431c7ed804d0a114ab629b8fe4914322845c9524780e606f240ec44d0fda20740ff924705a14a3622683a7075208ec0a5928c876711947b488370766210a955c16d07514a3694681fea48f052c92352a3809e411a942c2a9089a07bc3d987fb22dd220e4418aa8975f40ec0079046910704249428123163a2d341928883175e300e1b089718f4e06347464883814e11340f7837d06da1d2406d436d88da0aa419287ed0fe61f7c7ab882510861f744108851060a0bfc118811f05ae0b4436086bf00ba19040198249100a3e04131836d180625c44414baf81a64a149558b4d01ba2b942f88f79084210ac8118749175e08cc00a8ff507492ebe0698b4d01ba2b942f88537175e4a8a955c0d717254aa682292a2a54f11b435e8304a54b11d47bc52998ba6141a948c53102494a1655488a182462d34942929125160aa40538ba708da1af44508305104a4a4a450c8a125314a8e2f892a12395228623a88a0a5431d1c3a19042a53f17c48e55285a50a4a6294dd29b17454a762f781bb044d4a6e65c8b82a50b11d49425299969a048c236928b064a46ac9448ae5174e03745e58f6f25254a5e2f88f869143034c45052959eae230a949c7d90a620482948c32d064a2c6a947c6970e494a3690e82d0a517048c58e5289963a029c55452878b7e16d42b45285889e1e8424d5283880e3522940c7ef091149ee2e5927aa4ff069c811527d8b96111c93dc1550401) (ReplayFast.packedGroup 6 0x214439a841116de0ca404087df0d664b8c0e48f69088e07bc36a8b8319fe0d941ee83b31df63bf433186370b4e21ac34547358daa3a0c5b78795088e122c42887df253a4b8c73d87730eda3a2474586390e4e198c3458735111523de1b283dd1f310ac63ef92e2855f4bd42ec80db0836020415882af06a61a5c880486d87ba2e0a157c32901b6035c5548b6f031a111c245885110661f7c427841103924b8c5c182af07ba4b12157cf69088e07bc5c1836507ba33fc1d988430e9e08bc15785a70f021df4436829704fe1ccc6d78eef072601744d087b685630ca404080d705620d4c5b7844315522e0c534929d06ca054c24288510fbe20cc92542b1865206344b883291f8e213c04082c11552035c2238b6f193e035c94e8e9f052609ec14382951b3e39e47348ecb045a017433380330c7a400c4028f8104c60d941d9808310861d4c47b82b0a5eb106c5c951018d6614dc392499d8fde4b8a2ecd101083626742ec8b4c9e4f0f8c9408d528bb31e9c2368f270bb14a4e127808f054917663ca83fb01ae4a4c0d492f515522dbc5c9844b0916213c4288f690fbe1e443c692e30bb217843a78b9f20ce2e8a97ac69701021ae4977c53721994a4e06b929d1cf5267688083fb083602044ce8b4d07f61a5c94981a908f2268c4cf92f50e4a4bbc38e52f58d561ac48468780a5df145c10f52e98ec61e02949d29301ae4a765b78a6907c62e4a949ce7b1e4f0ca45c9499d88f2106c4ce81a9169a106c0c69293174e1af4793821f0a2e14c478f529396960cb45c8499d831a035c4b88e9f169626741968b36a2032d3406b8b6f083611b40408353031a0fec554832108f2112c5c98303220126764ce8b6c9f7311d47dc5289883a0d8c97d4fb582b63ed2942c24f019a0baa818c6190da5106e20d80809f4f11d47d3441b869e11d4228902c832f065c818430388da20947b48ba7250a0cb435e929d0376034c20d825d06054a165d38cd31745492e0ff838f014208ec9314fa3a2460862252c4a51f45440e7b78f69024646940699102a31b0e2472f513d808607a2882c3dd17013dce14e92fd05450f6623185e50f323dcc24580d3109e3dbc7b482191a0e46940c7874f0d720f62881c6b9063d2f3e14b81ec933b2e441f18a66908b11cc8c6481b8a6e1c6a3f5c47107e612623dcc6770c651b4629586a3245516ae7b48cce8afb0e1c1c0884505a10c1e224930081b711b42348b2e81030c1c9448aa9163a2b9404080db172615f45a69289163a2e4c19783471ba2118406b8b6f02121a5c2d58b8307ba33cc73d884f08223dbc8dd8a688b5709941fd82a30086440a2becae5065e035c2be8b6e81b72c7455492890b5611cc1ad8ae50e6e2e0c3d080db024646ec5e78a69084a102c96d40db81ae2dbc22689a3133e1fec3ef80db03fe054c534840b0d2e206a2d5cb1d01ae2dbc5728b4d0fd615f623582a9089a47cc94287fb0fbe207c0ff812187060b42040c30715ca02040908b9308c22c745d38333155211340c687a70bca122c6508ca31ee6213c42880d31ede3da43ef82191a0e469406d818f0e9e1ae437f8ba3033a2e0c13283d88243042458e8ba706662b949448b4d06c203746e88baf1bf902061838ae515524a2458e8ba724962d341a18473066611344d0899d01ae2dbc39b8b830afa487c95787d90fda33bc0ff81530a620494090808101aa1edc43685a68afb2c749258b4d0e6e2e0c06b8b6f06ca11bc2f2834308e611340f789a1133a1e542068499084a109c21486d10ff61ff43ef87b310761ee406d91c903fe0aac2d5814f02b21bfc5d1819d0eae15f41e48fa380d23e8c69e46d188de17944d1899f0246447c10c80d31746063c18d86b90da21b3c882874f0eb61e4c31988bd0d2a1f7c3c1874501b544162f687810b1a1a542a692b48e6f11bc2f2834308e609941f98737220a20043ca88c30932108c21283d1227a0c5a925c33301ba4bbc949523786b645ea40dc7830e821d147ec90c5103609a48f3517b8f2a181a882c47704ca0d0c1f987371002230c68391a50e9e1ae48bd473787e60d0c23785e502460864069818f0e6e31ca413c5d30e663dda3f8cac707ba2b2a3edc35b0f42181a39bc4331a010c1e183928915522c749748b93089a07bc06b8b6f08c61f6c5c1836507ba1fc44278843054e0aa45a683470e6d1f6e5c9847908c60cbc22681ef1346267c06b8b6f0d2e0fec91b848b19e61e541f18a6903521f6c5a683471a0209948f5843306ea492c18a47db81ae2dbc15487db103e4be43d947db855206a423c87db104e087c069830502420bfc35c852b04ba1c6c62986a3220948de1fd8479089a035c5b7885110a61f7c3ee81ff0296054c53481a903d201fc91b811ea5d32c741838aa925122e9c5c9832f089a035c5b7818d08c645bc42788511ed21f7c8e481ff0b52054c6678a69169a48449748b82a147012c851483586ea34023f8c45d19e50b0e3f687f1108620d4161478b87e6127a183caa92512035c1838b8325ea1e845d3878b044a2d323c5cb6f089607bc3c58b1ca5eb103498192f725ea2d3297bcb1d01ae2dbc22581ef0f170aa43c58d211746446e23286bd0bc2446a3c5c465163a0aa45b78365089607bc53481530fea07fa183c40d01ae2dbc554844b163a4a2498287950f422e9c1998307169a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea628d84ad00ea04148228ba903663eea8fad2f723e94c3e3b983aca61b115c92083a9074e08cc90a530b8bae141a984c35d0271426e119909aa60f1a0c1e68ba8a5fb08cc97e5305a60a232c19188c8a60b0cbc194892aa607030401550b586e242d283dc5d30dfe142445284c7096e152c83d50e186e24382980ce81022204546c940118022003c08351ed88aa47b297fc5c90b8e2a8a97ec235053543ae088810d1ae93766223844514fd044e87581131bb2042c6c94113821e044c6ba50eb9c02370c08c8d789d0337f48758e80a5f7118490652f982ea059482249d5939a275297bd2f71bb2045c6c952f7823604746ba51f59d0247d46c552f582ca05d47c852ed80e601d49335205888a24fa8cdc45703ea39ce7d09205087d2aee17c82f51ce527565588abb064a2752614c6b30a6e466a4e7c0c5185127364e78aad065227324e7c323065e273a96ac5df08c21fe62fb87f904354b4e5e3821aa58b11144f452c381ea474210ec5e3033a087295cc74125a93f9606385391fc94a7623c8c90858707bc0ad82c325c549fe2358ca8a4d7061c70f52519f7e07b28abc15b22ae4b8a923c46f0326491a527c40d149d32362f884751919293e527849ea48f0f0c8dd4a4f86b2020450d4a2786ca3ed24d9ca27149d1ff623387fc90bb21744d9511b90d6446c319522180d6488404950ab87f609948558c72a40f01e47e552039a56096c32a850695bb44949234a2795ba289a709c0c902de08226f6cded1c2547ce6e88d8b021637f28b9c1e304454496010801b020d1cb67cb872d0b85446e60e8025020d444e12d805103d944161b283c788ce0f1a828c4110f0533862258ce09e0310440f54ce18b96444a5b6c40b1e0125c62eb816f16d920d60d188348afb1d248a143078552446a102c1ef060e15f4102441b88d2106a491c0dd19611fc623691f28de717bc833449b88ee4bb20efc1df04310f661b289228727110c1c9429581424142040c3d90102126c23f80d7052a1bcc19a87f1067625c23f8c47f031a118c82b848b109e08943f88ce117050a5624d847f052a2e9c19a8970a18f17b46924295893611fc0c68e9f05260a546cf84ef1d952db6065820a8d4b110c2228af887b3035c5b7849b01022e9c19a826508860f64181c22515c90206181849b010210445b686a49a1f2c8c1ee8b2e96db035c436c86d16dd1bce8828b6c8d4b11fc0c68e9e8103126c23f8b4b12e2126c23f80d7253a2e9c5a680d716de126c23f818d1696104c35e88530f760204143c6a30a621bca067d1150e99020624d844308fe06342318b4b0826213c7b486bd0f1a214c3dd808102120d8418186a5050e213c22c80cf05de0a9c2d68b828d4b1164067919b0a561a9468743038936035c5b7847f031a0fec5a584630886122c42790c708f20c0c5a64d0f8bae1d3c687877aa05b1d6c81651158eb615342c451018e661de2818c75b0ebe4602816c75f23cd4036822927f00553bee2a78149086e170a41dc6812019126e24d8f9917251ff63fe883b1df53ed615484490f653e8e35991249f330d6c3034efb86ca0f7c9014d8187f63402601c0110042062224dc0810936300c5c94c9f88ee099423785e51a0249441e84c3f9f661a748184c03881a3c040408453108a360224dcb9308a611d4206849a8723093c1c84ad387ba461a537c3fb07a12986128829c9443104434b82a29247112c7da92e290d7008c00e81068e7f10741b18c0305fd1cd603f81e4878b119488a4391819a0b9a06dc7952231020604080db193e3bec816833b01ae0e441ed83fb08220f1439a886b151d1cd606b8b6f06760ad42258b8308d22e4c244884f10a21f7c39a8ae5014230fc77743c592e20f149038a9a878b2b4c23780d72202112c5c98b83066a12247b8873e8723020406d8c9f1df640b406b917316de2aa40408923078a08ec1c88b9310da118c2258489109e21447b7883317060d941c7814b15ca17947d1439181ae2dbc06b929d072221ae5378a9b152a2884413c46f08864b4a1c8c0d7253a112c5c1846906ca2e4c244884f10a23da43ef88331f3233fc43583910296054c4138a60878b0204491833b0d2e035c14e825d16de2aa436a8b9310da118c2258081058239ec74a8e5b091218f44278851106e1f7c5c18365078a1d54345888b1faa1584876815903fd492e23792d292470cec34b87a904ca11dc7e68ae3053a2f74363892304a218cc846919f86ee0f428b9d02d0676035c3d389711d3e44045698ae317060f745c94ae38676099423b8ee295a72b4c19a8ae2a2032d6419a8b6ca05b063434b86cd0f2a0cec359871c9fff16c42934fcd8676099423b8fac9f8f118c96145518aa21cc245fc469117e0f227ccc83306ca4a741c74df19be2046c08e8d769dfb024c14d4df19be2045c6dd4efb844a036a777cf6f1ed23f3264fc0db0bb20202435d2e3173d1cd622581ff02a629a22ecc47308a20cec81645a788e245ca20dc5e12571036e5a680d716de106c06d8081157e110c19485a706a61a5c57280dd23e61acc6fe8f6f055e213c3ca848a8b4f11fc0c68ffe8837036c0408b4d1726106c206834f11563ffa20dc40d069e49aa1d9c3fb08a20d3c8cf42af8e4a145c38e40db969a176406d841b25ea0abc3d38aa90d2e02041a987950652035c223848b109e) (ReplayFast.packedGroup 6 0x7740ed8d7e9dcf368426c8ee6897b12f479d84dd1e6138d61c383891c69422e17c866b04c2422c15f52c1a58236d426e8dbaa58313ac2728f34a54300cc88551f3899613646da44bd897a13448f952698d663f92396c5d3211e3ddc2dc85bf0a921cb43508433085a0f3c3b252678ec606f2909c76b0ede3a7a8f9cf3509963cea796cf2d1e723b947278ef103aa0ed41c483e4a3d31cec30990e8a0370e2439c90f28493406c124424b8082092a8f1d2131ea5473621084230b0e221c1e74feb8bee3fac68351a994ba167c533502d8bba40b28a1c5d30acd441e097849e9b5f36bc0ee84e51e5936be6da8daf099607546db85871b0d1ce680d8738a1933b9c2658ee48b9b17347bb439588aa10cc1ca419786ca065a852c33122dd425e1b783ef2285121e198848690970aa44258ccea06b112c1004e819d02149280cc44723e50876233821c906b0fe441a500988a649e2202c03d08093dd622591e28aa303f4960437986f2154221cc43907961a8c21382ec989700cc72f44a188de12825d4d2bf18952ca62f291cc94ab198485249ad811e47a2325c07b2351147e2d2859f14a90e7e2348b288207111c804409b880e040c04d835717510e6632590c88137026c38186fd21360a8c88382a504a60e64189851f0a3a040c07580f10df214fc1cf84af09564a644c087630b110e7e1b786c525424234821855100550e6684b809b82060d7404d426d9fbe161c933409b820614fc04d8f750e0e1aa435790190545026e081853f0276149407880f701ea26b481a87a126161a8c383809b0a060f2c29085b90bda42ec15282a3046a09b43bf868324d240e2136c23507320e7c21f847d04da49a64c09268a617040c29f8f74a60f12b411a9316a603113410152ab8fbe1c5294ad2951ea549be95b8202a4db10841e950978e06425a8f9c44d161d46262cc859f1735425e8c48102a0fb102483e49818b32167c4c05009a502080a540c165150132a62308ca89337118480448d7910e1492089c0dd212d040e0898353080e044c08186fd2009040e20381130206401422a87130e0e235c85f8417095a19dc348876b0ee2266a7f6c5bb0a4d235e38986fd0a490e8e2f6858a822714dc1d187030df247cc089840703da05d40f58f890206380446b926d1fda141c8839082a4db12b42c392a10efd0e8e081852523e6044c20381ed03d6161c3bf83a3245e221c1505269a3ce33ec93751f382061bf429286770226101c0f5807b1d0147662dc8528a1d701ec26349d98032003c06849b78d0a18ca0c0c5df0fda1f7c7b7887b043604542fb4113880e040c08986f90dfa1c0436287031c0206043a48d371fc626dc2f685d323b221c428384b517b2148c61089d91075060670089b4822714dc20390eb0d2e3f8c69b8749020614947ff90bf0d0215ac0c090d9098e26dc00c80d1022543ae29b92689af347cc8758d79022e370a934c407020614947ff8697136a380438790d90a0e221c87a82a09d0343642634e019d024c046bc811d1c0149863a392609337266c8fe526184b219728fec633057249b28e0c4471fdd450630c84c6a0f71134100502d991217da810c5dd1fdd3ebe2158421074d276601180d08207040c38189d90dfa4c4a20bc233082d276608187010df23ebc69b89d89f5f101c08187030e021bf437c8faf05492eb618982a293b3174c94c84b7208e47ea187c463115d040e0818407061e1c1c3879004861f0c3c3a490ff020526de2d289b6935b16ec29041038a6e27641a38407061e1d245d689d9020634dc93080d323ea001c2e985090a1a12ac38387951f123f8c3a789ad205a1bfc21892bea03308d498c49d9861e1d242038d3724c2276438792ac93b3101c1878749175a34dc930879523ea174c284850d09561c1c43580d31f123f8c3a7902d135b368c4d6859b13b1313e2279020989317244e54bad880e0c3c2f887492032313c5d687190e1a3122627c45520f60e9c1d582390302313a83dc455020203ec1198257208a49049555019861e040408285f1080e406438c871305464c1c7f15019861e1d242038d3724c2040407d81050be207dc5d685d318421484383870f20f610c480c85f1044604041b791d723521482865c457228142d62a590b4861f0c3c1a9830f080e2ea634b90048e2b111c1014417846e0ba2187cba908120c3c38787150e323ebc20b840903da07ac0ba90470a1630842b290350b0e1dfa20bc4570bae105c8e050199f760a8a7bac6970e3d235e2cf88d6975314dc187870f0e2a101c7ba834717513ebe87a930b23fa142a5d4cbd9224a00445d480752076041c2858faf210606149344ba985424c545d44f758be204140808bad0a42426c4418ba91f76475c4434ba99eea0a848238311a1ea142a187c5371752101c34b871f0d461abc35483cb25fa0a8c1528075061e094c87a9319206a148486585bb2076411c1888457072e406298cc4ad0d0a221c9388632936b16942cf89b4975314dc2f88521080e1a5c97e82a3054a1a141298ba8936f16644db50e18d460f2a540c54f21c129e65408a79065229ca540c32f064a2a0298bc68523cd4c5687a930aa627093420382a4a623171c5c6515d84a6014c1d54b8788d245741e44a5794ae29542cd8b8694af16842c98a56a5ef4bdc52f859b17354bde2d0859314c9)) (q (ReplayFast.packedGroup 6 0xf3c63d8c7f193a316463a8c95076e15e417b8b2c8b8313a464545b78b6e12ec2718c828b6f10ec14482770b6e120433e80470cb61644146858709760a4421484e90b9a13d427b82ed0b81173621d8431062e10dc1e88d5719f233646888d51076e1b7c17b8b31219a17067f1825a8b6f146425d45838ebe162228cc4d7190d144626b84e31a3d12f627a8d6689770a4464744818f0e1e1411984ab0cb618ca213c6650cce33521e6cd3b09ea34d21b5cd1509ea3442189cd391a4e133c5ea42f18596400a159c79b22fd09b63d0840325b5097e2aa86430e7504462ba866d0eb1016e228835509390156048930880131af4457400588c2177c7f740038ed6001400182851cf1000e001876f0ed636bc3b587692426000c00291f3258200242728d9e80133ce47788db51e6209e413f85151dca3c3470a80332212201c87940058ed6000c755876b099600142c38eb6800b1dac272800500120a446cf40058ed61da4909869700061dbc00284cb09ca097479e8f491caa370428a83b500ca075414b90951c323ca4289876305ea0c6412f8b31146e2054048884113d60cd41f340098ed6484c00184cb0aaa00248648e5107120152004c76b0ed2484c001876f000a155432184e5001201041c490f300aa20144058e531b0e3e044538515052e1cec6fb8e4b0c263502004c76b0ed2484c001876f000a09746648e3f198e397c6d083b50a2a0a5c84a8e0d1dc2144c3b182f506321bfc59540058a564b0425e8291050a42542c385730012137479c8ee51e5a393c41e83b500ca075430780052215002626e8ef080071a5c909876f0ed21dac00482b30006016c26884eb04da0dac17885870626075408842f1852209e46d2426d9b6e0a14779411182220a1467489f2822313ac6d28da1110e1f141c4915d00a614446bf81e90b9a40ba02dcf491dea0a1413c827f1b6e36ec6258e5f1e3e161c3e281dd21e60c4c027880d00b637c487c400380121dac0018ec280ab07541e440038ed6000c2688eb680070acc00487690ed60dac13680031ab2331c275829117c9000e3b5876900120acc1b5826d0b0e0c4c909867503aa01542758e5f21ea0a2c2a98f1f07920e2c719855f079a131c03b84bb0a32385c7a3811117d219ac00186e080ab0acc4f9876b0ed200241b5826d0b0e0c4c03292130d2a19d46dd8da100aa43d414585531b560f241be838b04b635fc160855f05e20f362c1904885e327cc2638077097614646bd8dbf022a1b8c17843c9876a0f9441e83c91f0218221b5cf491ae213ac4f98dc084db484c3b580090566161c18983b50d2a0e24322826d084e27cc1b590830aa60f240ea83e4879320fc41e90271f0247a2189ce5318d613ac4f98d8684db19d43b4876f0d2a0acc12e823b242609b41da831284db45741d58faf074e09b4841855f086a1cbc2e985c30b061d92189d2130712161c15980090d2e1a543b7876b062642541b59083196a0f241e684810a22412421a842f079d144698581e9149614b45244481890214b45b844818be22b1c5b3819503d629221e6cdbb03aa4a821e4cb510b322d4a189d21307120acc00486970d2a1da43b587630afe160c5aa831313e60dac8419049211d0dae01680532616442a189c5b71ab217f42968b528567002425592130d2a1dbc3b486750ed610a43c287871ae6356c31984eb09a208cc11a921b17ce351c6648ceb212a161c1c4876318da0ed44aa400989561a5433a876b09ee002428a8313056610c4214878508761e1c61d85130c6635bc119823509ea0bbc6648ceb063e35a416782fd12550ace18980090a2a161c27b92130ede1da43b582b31ae231ac61c81d506d61f1467483c917ca0a5c038800687930ed40178be9221634141458cc686d731ac0ea8d710b6e17048ae8053009207a462b856b17fd0ace004836b0f8a0aca1b5c0090a22145433a800f0a26131c2bf8bd28627002428a858709ee484c3b4876b182637d46088dcb1b8a27cc0ea80611aee0c4c6f3827904fe1f146f28deb00a604447e78dc8862713dc3b592130012161c6e581d518221da46fa8c1304ba0ed4159802d00aa442c6f242b38a22161c34a876f0ed219d484184f509e641247bb8fe1003a144c396400989ee1a5c90986950ede1da43b5800905660124148829709ea420c1758553062637d46f78de51bd637cc6f383890c8a19c41658245100a20244058f811122229c69e8d410e76371430a812b0d4e127c4f6832d13c50c4e15982910ed60c4c01c8e6886271a54159804921061dac3b4921306263b642a9901a86270a443b58e6885670acc3b584d91d6d0ace3b58d9e83af35040eb87cb1025002e7fc906c801313dc142827904fe3b9c79d800900a6420c27a8553001607746cf400b801600cc8798809101a1f2c3e384d900663c546f7811705923022005c3890c8a36ac6bb8dbd048e0b2401c88091016442c44887cb114e0ec40eb873b1af6185418986a70db636fa004d30b1c6a00246bf8d77006e1014885880b00164372004c033001243ca005c45d1016229c3f188050c8a09743a7800917c636ac6bf8d770902156450782c90e76002c09e836b0c2a361c1e483cd10720bcc15987b28013202c3f184d91e2a38c46f78a0f022e00247e74f3b9b82136479e4db79b6e13642758f3a9b6f36ec2688db6a617) (ReplayFast.packedGroup 6 0xa5c27e87b88493187433f867b02221c2431586b6822309243e5873b0cfe179c33d872d04c61b542fd8111220d17ee2f38297003e005c255809322ee143c2e986430cda18da131c297003e005c13180930d2e007c003862b0c4a187431784ab22ee266428785990b3e16d42fd42638a7a441c38980910cdd092600f85e70cfe0a5c3e5873b000e0a4424184ad126e1f5c35384830cf6179c256833311aa0244478859d0b4a168c4b9896d190e092413147d79e223b7c1678de88e7719ec33f872d0bce0a5c00f8017004a04b4068809309f61f1c0fa84531a66127c24b843104921cea3e5c67f0e5a179c14b87cb0f8e114489047cb8cfe0a442f347c7890625fa3dcc497085a0b9a33dc4ad0cf6132c26e8eac8ea30d7c8a3467b895a19ec25584d11d451cbe44e87d701c904463ca811089071d4426b872f09061e5425581111d491d46255872f095a3a8239dd2cf0c851cbe24187950996138c25681111d5d1cb614c85e68907179c256848305321cbc265872c8e5f12b42558ea509ae3a82241c4830dc312b475b84ab09963aaa241c5e7095a120c74884ab09963a3a241c4830dc21ba6374867f895a19fc396c4e31d5d1ba625584cb09ae3a92370c4ab052e1b842658e7c8dc312b473f46a78d2e25da343c5b109191a0633086748c6b1e6c31a467f895a19ee2558ea08cdf18ac312861d0c5e26642d288fa8cdb000c4d487971345197e4c1898511b217b4199832d1f2e24e44a485c50941190e4c0898d0b2a260a31bc4ad095e435a31ac79712ed17ee4c786ff1309179e25585e709b217e62658d8e8bcf12b46c884ab095a139475042638bce265a124c4af0bf217ec2e14111895a04441318eb70ee2000c3bb8eb31d6a3a4439384e51b220a4472e83890491098e2658111895a12ac7558ea10ee2000c3bb8ea71d523a3c393866d09b2363c1428e6f00d20edc08882628993132475084d31d49132626484df1d5d044640a886f0221185611782310f6509b6227826c893b113c24e461188c6122201fc03f0c8e2174259425f8dd6350430886a684931914020824904bd021608580848c27114c8c542f18c820bc2306c60b1d72135c756460b89d2134475746098bfe1e9a251c7050f0e0c2433f4481a0222f4426d8d34839b223c7c6402f839a00bc13c84a30d0a120430484e309ca2f52304cbc909de349a2dbc5131ad5128e2518c8689771e1c3c284ad136d128e0e68bb709b600bc13c8c8e805f00bc0e68bb6862713a45e8402f89de00ba170c5131a59019e27a8ece805f00bc1478c8e805f019c0178c8e80cf1a3c119864f006a073425d405d9a0e17948ce40358f0e1e1425687b8805f073401a861309b600d40e68689054631fc01784e719a2347c333805d20e23e0444484ed1a46144c69686751a521c44170405d9a3e161c698403589ae120432f865b0956073434482a318fe1e1c21e85bb086216d421b823309de2efc5e6822d107619f41e88be117b60edc30a80350c160174170896717ae18dc34c8675111622143a884c116f90176240865f039a0d4c3878d2b18662f5c1be8bb10cea076c87d888c806b16ec32d8233095616d43c3843d10761e02017c1cd005e2f142db828b09de344a017c5b7051607343c387850466019c3a786090c1a3374633805d20e2074440888170f8e190c69384a3006a021418984e1095a352c43b837d0cf618d4128802f0c6518d6337822d237a096c6b086350caa1c9c6ae88850d32144c6af467b809a301c08585151861190e1458cdd20e2205c3e381d10e9e12040178d2b06fa21da017c28b19ba017416f8c07005e021408581191862352c28a85170d0d183603385b709de1822170c78705c1182614581cd17aa2efc5d986090c1a18545ed867d0c77135c5e6460da0ca3e04444881510de0edc333868b0c1a15e43ac46158f0e1b5436b8bd705c30b8495e4609a0ca3e044448667039a1e1c3c2823309022f2431d84cd0d16137c5e68bd1095a18cc32a8bd70dae144c5ed40678b6e0a2c0e680670c122f545f086810902184e2718bc88c13182434084ef1ac5182624084ef09ca349a033c1cd00ce12ee24084ba80cf07342db828b00ce33745df84db19a9019e0e685b70516019c33d8d6317c2136c6a24067839a019c2db828b086e10c41e78609076a2ecc63384db18c5182632f82631f02222440a88410c320a2c0e687870c86184c304833b068e1adc30a8bd517b62f5c33ac6370dd1190e0e68d3909de2f32304c65f04c62054420828b039a184c30483530c2a135c5ea4615839a074426d83e506260df469546139766136c6334609966618245ed84db1abd182635e8b848b6f0734151868f04660734151864f0f0e1e142408633095a12ee25d8bc909b2347a25dc4cb09ca2f320e6c787087a16ec2da823304ee0a2414684bb0b6e073430484ad0d0220ec24086550bfa144c27184e918be33446788d291a5a348c03286e70d3214548458c268c1310dc21883cf08761e142dd85bf0b161d9433d83170b9a135c67a8cd518c634fc1da86df05ee13a45988b2d1a6a15042cc8b2e8b9b135c68641cd8b6e12ec146827705221734213851109ae43d46868cd518c635142bc81cd20c631322e6c277051a16dc14485bb0b7e01c42c68f550b9917f627184e91a45173621d8431062e16ec2df858d086e))) (q (q (ReplayFast.packedGroup 6 0x114214876b025601b40a6c1e120a6273c049412b8ee210c421484970b7616d432087a70bfe0a1421886630852125c017812b0df231c2095c5bf0b76163421b843107a631746668d1b029a0f042bc812b16fa2dcc19a8a028df30e2464c4663805e33b465583891a0519062df85bb0b1a425437e87130a410e2e0178641195e330c1c58c408c8331541c4838d188d18ee32486098e0e1ada213c68f210d053621d8431062a346c6118ced199a15e417a814c823b01b4049812f06ba0d6430440018c8218ec37c811d12da328c2138513005e1dcc3b6848112ee24dc17b8001181e339c3968cc48003144c17b8481064210ec2188317005e198c345888b00023f544178ca685ef1b7c3738d6509c613d469640018cc610ec1908429005e0b9c03884810a26222c4448fd51f023e34832894912ce224417b90f720063034000900e85ef08b40178cc119860bdc34c8727125a22124a4c02f09ea25248768515183524de0388411126d25262718bfc912300bc6348cbf03c643dc49b8c0a884f1be431d811d19461dcc2408511084e00bc27a84d7196e34ec373868b11163f5487b84f7180120be87b8bf48c771be4190811d050220bc277863a905f10ec2188fc3131d1be663d8ca3023a260437c87730eda20bc277829319461c645ef8be10e4e135c2718bcd1792144c5ed8667045613d45eb86d70d3219d444589a7110920be13d8c748df31dcc240464192da323a08ec96d023a190467e8d4b09d60a4c5ea4641823a19041498312870b0e147da88508c8313a467c4481805e18f431c8cc2862713bc189411d92da328c3c38321130a19b408e86410ca6140c35b86d50df20a042408c0709d23012240c321087610c418b802f105e120463a82c905ee2bca417c02f1abe3304671863d0e5b43dc33391ee8c8304742dd900112da261408e860d0e5a0c84336843b08620a044488d4b1aba337416586eb0c82147438f8d5f062e2522320cd4b1aba1bac32082cb19ba30c417a8063022a0cdc417882d1faa1f3c839900291230a04448897389d23362448c72d0c7a0a0402483210f0e10ec2188891062a3fb433e86d30daa25cc2748c2c92e7199c0e64891864210ec218851d062e265c2dd8431024e25ca396c02f0903397c2748cba823b25b408e84811a962f5426a8d38823b26144b68ca3005e263408e88910e5a32ec1658d5c912300bc5dd82cb17ad1cb6651896d130a263408e832109da097e3968d4c823b2634017811d04be397c6a68bd10c7a00cc37385611faa222c34586631305097e08e84ed176d04764c6802f1976352c6ae8bd50dd6190408e8033200620144048f81112220c419b82f320fe357c28e867d1862097c66e807d12fd265e2da850c92cf00bc4cb8967197d265e16582c91815263e03e868512fd2636190866d005e1e1c3c286530d6e4c1c14f466d805e10ec21482e70a0619b24c2c96d0bfa323a4c1c76d1aad26060178c7092ff0fec7e54977864200bc14f4973812645cc81d496d8eee328a4b3c2cd17e1252617b8af09273195c25d4937825a48d2491c02f053905160a28f9b084212320c0c461088e172410187df0302491248ec50d1856142221cc3350a663fba07fc01708ee0ad41b78f9301fe07ec21c92d100564bb497948fb886610941d248f1802e02d498148b5802e02f445a41cb9b1a072c71045bd802e19545e04007802e16f400348d98026417a1f7c3ef21c92356197916e91671acc87f431b856a0cfc18d42b3888622ca124cf6f1ed23d4412482b291670f8c24448a787e2390a308c4470c2122763ca91449097034c42540098f2e0022447c32d08da44fa446c5c910df1e5c437487d88a20d3c7d343eb88e20faa43bc5dd199d21be236800890bb11447d8484b9576496a02dc47500b520fe06182e6907b17742fb483b889a49ea1f5c3eb21e120e61a18642902f375c72e82cf1d611fbe236884a8faf0d0c8a247cb81ee0c623e3c6970e451cee239834b092d1cb60178e5f059633e2336c43b0cd9184e3d08612861f1e6c18747098f42016a374c795221d1b868c38ca8895f113c257446988d222ba353c25b054919fe1aa84511f4d19ee23090a48cdf117c245466d805e0ba232fc4531f61190e22984968c6f32a47b891f08c6b0fec8d9462f8b92111c002462b8b9221f2312c46b1245187623c81a921e117ee1af91748bcf031486545578a7204ea267c5d7018a0842257c3eb218112b62678d9489571fbc100448388ea465a124c18f0e9e163a088ceab0aae38b2012c5dd0565007e2e785351ff9005e25581110996135c752867b004a005c00f85e70492024c09787c70e5a22ca124c0250f8e179c374829722ed00964d18599132e1f1c2f380250f420924131c40f2321092600f8017221e024a012c4ad095e00941d1402988ea43f2012c0170bce1f1c3158625095a007c01286370bda1d8c01480931a42078412483430da6041c29442498f8e005c00f85e70126348420882490222135c265867b0a5612b4255849f0ece1dac79b8bc31a4e3c2c71785590cbe2472014c029003e323404881bc84931f1c2f38029003e005c124809304c63234933863684c712b425783a28493179c25684ab095e3ef40f083a2822319ec241867f02221c24124853512e618d43d386e084930924228867f0cf604442f382910e5a) (ReplayFast.packedGroup 6 0x143249cc6b9115d24de07a9022925b1ae429249238f4e3a3241cc40d107122a62a781b50b19224e2ef811285af029c16b91d49123111c0539249260116f615a83151f3e16f41734883856a02dc07e809e90e710240f3472f8e5e1b0a308c447095618423accf6f1ea10b8e04881ec85bb0b74171843e877343cc393880511521d621dac3b9076a3baa420ce49076e3902417c0990096005a40acf790c47108410746218c420fc41b786230c320f92405c32f23f247223e0c2b51f5a1084174472b9f1a1f04884455d8d3a19f412f448f8e5615743a6411f823e123c101472d8f3e1f1a2f5c5e50e2514d629a85ea8e2711bc7b78f6902461e4406986b919ed005e00b8f7a8e03005c98646fd802e47b237cc01723f91b5e00b92408ceb005c97c466d802e4bd2330c01724a1197600b8e728c83005c8cd4639802e4852319c017257117f600b92a88bf3005c80645cd802e42a22e0c017206116ee00b928c8b6f005c95a4555802e220a28cc0172085144600b923c897b005c76e44bb802e3e42251c017208903e600b80f8857b005c15e4215802e0852240c0171a1510de00b8ba8884f005c67d43e9802e30521f3c01723010f9600b90ae879b005c7ec438b802e43121b5c01721190c4e00b91e085ef005c7df42e1802e479a15fc01722d5098600b902484bf005c319402b802e00aa122c071098e1bfc2c8411d80ca17e46c8406589ca13647504035822a0392000c065046a00d43448001194600bc21d8429086210dc1b58733074e098408e85fd0a22144c25d85150cba1c3427784e3179232cc1708c2704fa0e246788fc305ee0be4592411d9946000401a811d00c904ae3308fd70ce904761b58733005e10dc21483a70c7213bc26b84e9023a32dc0958bcd1a6a13d469d825f1a7e198433a888b1faa0914165827d19e9097e0178cb709461c0467a866d05961b9c57d411d89d213bc1b58733005e10dc21483a7046a1a2425d88870ca60afc1c5811d062609f412f8e5f19f235442aa866d0dce1dfc57d87630d9a3eea08ec07d110e1a140178437085210ec2188513023a2f6a1c5cd650a26146215fc2350976194c03e88870d0a13bc017843708521a2421d8431057e2f5c28c811d809209f47e1811d07150afe33084e909de00bc15f8313177619d44458fd5048e13dc5d542bf8dae1ae411a84bb0ca60dac399802f086e10a41d3868904fa0afc336825f1cbe1c7c2aa8afa84c31a24017843b085210c421b85cd04c213a427180710d0a221c13e8d111a123f0c08e804907170e2c5bd436b846a0dac2e68d1909c612ec32b8d0886d708d426b84e909c60f941b583e707d212ec1e6851087d3195c3288d2887cf355425e8d2e87cb138c27484d7046a0f9425d82e10cae16dc6aa42e185c217f21f2c0170f0e1e142888d431a7e195c80b436b89ae00bc330836b0a22350c65b8565189a19d47eb8ffa86d713a4277836b046a12ec15f8d550cae17f215fc27d0d321b5c33085150cea22244498c7b057e305a1c5c7d50125047629f811c86d708d45ef84d709c62f3449c8bc880cb00d43448001005e0194150426189de2f12032cca3006a019413087190b81098601a86890002248a0a6c3dd25c1019601a8689000200bc032829c823b125c29e87a680cb00d40008ca30b7616d40328981029a04741308ccd1886076c1f4847f0f4e14d44b9426198fe16d42dd814d023a260461e86671ff6076c1c384e310163f54420888b07ca0edc27484d70ece35146ab8d3109ea144c76786751ad9053663a898118fe31640ea83b5206e138c408881509d23f544208ffb07ce11fc3d38c830aca14d46284065806a0004651802f0b7616d42df848100ca32bc6538667029a0e2c08e8c5b206e138c7c08cb309d2135c4448e5f210a1a2c28984f519821b5c65f414d805e32bc653814d18b607541da905c829b00bc34485bb0b6a16fc26b877f0b0e4212032c001006a1a2465185bb0b6a019408e838b0efe161c0a6411d808a078408e414d806a00046518065005e10dc21483a7087616ec2da85bf0a2213a426b80491a6a350c08e84f503c234ec2b58c4d09ee156460082ef209504be00f87a680cb000401a842700e216ec21885c10a5604bc289822309c605346668d171a1231741b5866700ca19d444588891faa3e04123826117f20bcc17e903b1845053621b802f08520e9c0a68ce519c633441c484f519be1b5c5b8414d98b2199c0ea83b521d220547c0884111120f940a6838909ea35ac33a8d668aab13a42aa451989d23532213c519006904ae26b8426806b323c01a82970255109e6a183891a1904ae6478ca3006a0004095827f084e1dc45ef4427977e00bc5dd8bc50f0e1e142148431086e1ccc1c483a7084e1dac5f04427802e1d3c1db83d112aa109a095c12b09b2321a095cc8f006a328c000827f0ed61a543c286770f0e30747f085730ee231fc63a8c9910e6327201acc8f006a04aa2aacd11071235520a6cd09071234ba095c78500021e1c00b92fd084d00d66478001194600bc2148437006a1dc41d3403599460004647864100da1dc421485b50b7e00d43268049210605342b540358ee204ac2df85b50ace320c64c855512b2132c6438695006919066518001086210a424b85bb0b6a1dac32087a70a6a17fa331c3e1249504ae1be87710716)) (q (ReplayFast.packedGroup 6 0x8d411c8e608c03104417145b9882216d604892fc8ae3448c37d44a591ba03744a743c78eae0f1a1ebc235002a00741198efc853f024c14f43a582aa055c48243a18d2e1ea21c3c1b10ae10e161648608863f1ecc407419b88963c9a0c2c18507be0f74476418591d20f844ab4065802a009c11c8233074e0e943a481848017042411a8015003a08e411983fb070e1ccc0058065079e066c40b83aa8337066c4af40658336002c03f83870e660fec032823308e211e423b8faf12ae2454385894312620cbc45087f08337002c1fd8109046a005400e82390126314c0cd81b107ae042400e83fb046a08e400580150126314c18f80d3070e066c0f081b1070a11dc1e8874f04661ccc11b83a1052e1a5c3b5831720aa145c30280810bea463474943a18f061e546d1431f87f608e411a83870016042400a801d0126314c0cd81b1070a08dc11a8477063e1ae418a834300160a5c19083fb04720f443a7801d0c4e131c08480150126314c03f83870e6601943c18795193e246430584630f1a3dac09243858466042443583a1070a03741ebc91f0b32007c49043859296166400f894c83370fec11a82390016042400a801d0126314c1c38627045208cc1e7904108e221ac1d0838501ba035449589470ae20cbc263894b07ae0e2411e8e6d1c723a440cd84a487af08cc1eb438584660fec1c38109046a08e482083cf08e2116c00589111232244c4ea8571070a0e241ebce59116e14dc1b043859cb631f41c28cf2874337fc1c48df880170e1c1fd8065021208cc11a829b054208e41d8869700160d8423b8d0107a2161c1d083d71d2213646c643d784660f5c6c88e5d03ba4a821ebc11d09b2134427b8d92874335d426c8dd6801708d400a82390466008c1d8847107a20f3c3b585872256114c0688dcd1b9e374c6ba8dd707120774005438787f6042411a8233074211c423b838705360a8434b8360870f01941fd87d5074211c423c8477021221ac210861f046a005400e86310046024c1c383d503ce1da42b285b507ae03440b8874c87af376c2718dd4870f042400a801d012607241d8806507f60e8423c84770842189c11c823303c206c41d284c707ae16e46e98dc71bae37341c3800a8b73005401190cf01a10f5e084886b046a08cc7368e571bf60f5c70e45b5846a005400e8023012608340688dcf1b86375437b84e31ba20a5c6ed43d7870e1c2a1d0c7d507f601940848235002a08dc11c802307620f441e783d701a22fb45f5843f1ba608cc6e680150ed2426c6ed85611b8e0e840f090528ac30e1c7fd81db1fb90f5e11a83fb04720f3c1e880650212187c00a8237003a18c401187630ed21d9c3d4909b064216d4320874d0baa21fc105856100fe08d411c83cf031e0f443a78109002a007404983d718a6183429584f7024a15a43ec85b91ede3da430089010df62462480c025133d21fe00a801d102d16d600a801d0b6a10a4246881783c2024a3eac3fb00ca042400a8237003a08e411980231bbe325c74d8c991cca03442b087010faa3a2440b843f040e38a41c38931065e255a40bc2351cea11e423b886b0dee381a3eac023002a0fec00e810900ca377c06887011932158411a8e9b04720ec440b83610faa1a5c629898c902f08cc7328c99192e08dc11c8477087e081c714838712bd1f5611a8e750466399443583611c0e1b5434b80631d8e18f433390b30d151c2e48a80dd12851bde98282f5128d182649888e702a624022b0c1f51301019630481090dee084c4358561014e01940508015003a0fec6ff810b01ba3634481898501251bde49381f70be23e1c2b080a701422434316861f0bae42b443f820f08524124284850f0a6e1ada304c56100ca089430486f7124d1826119834307e618244cb46f792f611141978461090a213c7b784610472179410c818f1b0115861fd806502121bdc495856108f2244443580dd1bfd158611a80651cda08cc72d823907620f441e78561100a3e0438545618072400c2b086451d2a1da474d46f78466019472d82351cda18b430f8239076211dc68083d10e1620447ea82470dee3a5a385d06d0b0e3a4237bc6b7046a08dc1a387a90dee0c5a304c62d0c3e0d0c3d48609093d019649f83db046a08e403287d507a20f3c38582330142042400a801d0126161c40b8999059e362404188fc933313646cb4997931e398c1648e84931f0b3c1668e58930723f44af83e312f521fe00a80270bae21fa385c06507b602844c1898f132e47d4385909a932f0f6c11a82330e220a6a4c7c62d0c3e1ada4c1c109002a007404947d5821210844c1810b002a007411987d5012636223eac2cf046a005400e823301264bf43ea82a0930711e423b886b002a00741198df9059e0b246fe8983131b024c84d4065814e0194486498388e211dc43583610e16380a3eacbb7176a365c7d0870b08e211dc1b0406587b6028430f8235002a08e411991a12026260c4af85d7130a0e241078d8908421f541e790830c9601924c2c2350472175c856820f03c210841e749838142468430f863120261d343168235047208cc73282cf05923b3474486b70bae42b4388820f1d7e108408c83cf03c2366a4c0c47108a63e824bfc3dd22090f661ee83d892ef023c127829a92e71d8c855496d978e08624b3c4610652483c08949498a72) (ReplayFast.packedGroup 6 0x4afc2dd46418a321be210ac3f1042911962329222873319241cc457d881215f2305c35b226d16161fe92e8857b10ec15e456d8a721bfc85e81fb03f2130c478802b096e401a27fc53921b10f3e06981e18bda4b320dfc46111a9061615a8fa28253031c93140658c8201940c2895102521e34470832d134904a61908128830b0194320823306420614175897b12a20ca406388e0830b0194320897b0d66254419589a480cb01944bd864100020cf2094c4510d6d019632081e100ca0c840948421082e1acc385412980ca08d411b8321062e1b343854065846e08cc1908701121a0c842238065025247c442788511ede1f7c47e83b91ea2073c7a94129904e249a032c32107b608cc11b8701104e11fc11a8015003a009c11c87a925fa00040328185030631cc3059041079e049c0948769037e15b42a382eb0b0a13fa032c3db08aa01920f0c641064216e419081e10e17238419a89a483c308d411986b303c11c0622c883e870b0e148f8464186420ffc320464582460be48d244a58c8a129438086f71da91c0632284a508ea11cc4a88927221e21ac47080dd1c0912961198645046a108411b812f08ea11cc24983ff05ce1adc20b886b09fa381475e84a5109614c446546458e0204bc32247018c5a189c81546458c8a1bde385897a8d6f08dc11980c705cd19163168627203a08cc21082370c8a0b9c20b850309fa3aac26e8ec28c8b08cc7348e8d0c5a187c35b83ff1da20b2c320c03f126902b601c80ad200518ee3ec83fe8c1b1184569911e8c130cac7bf91a687270f741b283928b6b111c23085df0c5e122c087920c867b11cc19e87d88ab3177444744e1888e478a259c09b01ad1296252892488d3118c3cd9020801314cc00443d78d7a493a1e7c3cf121a111c11a83b90b9226244af92e30fbe21442c9899308c63c9c24488fd07b60f741c38968879f1e6c1dcc01f133d0ede11b82391926325421f43a5a106141a1c6c463007e1e3c1909200858f07bc427885110861f7c1639300870b213c7b78f6910fd078636687c0838710441d0403f87fe187c11a8015003a08e41198023007e072420885b50f524bf434b864103860df483e9083070a1c047d783ab03c20f3c1c6800307690e3600a802301a2241c466925f12650e1611a82330ee21da47768ee11e0a3cac78683b70c8e010487741c387fe00fc20885b50f521a5c3208385037a070a1c2c76b1d19070e1ff803f082216d43d486970c824bf411a81c303c20f541da86f71199070e1ff803f082216d43d486970c8208cc23441bd8ee23a3201fc235002a007411980230c7600fc1eb80d1080e23940138015030608cc7348e8d1c5a0e146f1403f8c7608d400a8027046623b40c181bd1cd239e47468e2d0c120e9401e82c90596154c6f18ed109fa140c7618eab0c8e138401f84b31b3e3a7c42d8299024e3e047658f8d1c1506f631d88ed004e00540c1861f080a0e340de87a907f60ee40e183a52106389c2718e228387189c00e85430ba63ddc263860c837b1a5c0e181bc871b0e3474444058ee21dcc3d4438d8c76009c00a81831c3e0e942a982331cb20e3439c840488d339647448e8b1c3e19143938559071a1cf420243b990820ffc0c2801f102e11a4413880f11ce12241988851121623e44ae87df1ee906f61ff8185004e00540c1801d04661ddc3b88e7b08d2209c0de8e211c36396c74d838d11d1070e1ff8027002a060c3168627046a08cc1d883fb0f521dc43b5860b07aa11a436981c31c3e3a1c2b98e7b1cb23a24745803d0cd20ee2476c63b046a101c03287a908421a5c4768e7b1d1a1dac7ef896907c223f2476c06508420ffc11a823722f211a2475c99711ba3772473c8e70b4a24ea31dc63b080e115c4e783d68c7718ec47588e1065e24fa475c3d7046a005400e82331d1a23963bb829e8c770ffc00f8817130624fc47e895f133e18ec1fd896910820d94970884f1ede32f4493882712a20c8c1548c77108518ee1198e7b1cb60b2c31687a91d3e18ec74b48dd931e2372420c45d08be2104413894491bb37341658dd091a33b2c464c4e31d5522862ef8ff09133111c940927c90ff048c96391a49083118422e8916904f08d411b847b01e5205e22184451261203e4ad896511ea209c49047d58bba1e422d6c2a90d7a16b23bac0a703fd0e961d287d511e50e961d2877512b11906407864111920cc446e480f91a225d41998934830b06144aa896307c623aa234c4691256251c198894e88d311a449a832b127911a6191832712e90ffe11c823308d210844078403074e22641ff43b5902e0ed44208e44876b0f041da8ee8902f3c0c1da8e48901f11a423a892708d211cc4a8880f08d211c44b4823508d2179445e845b0ff6086c40b8795228a46ec47e481788b61e4435c884a901f07c4234847108b6257c49f8a2712d10ffe1ff87a888d3103449f84970882113c229849f12be1ea434b890d134a07bc3ca8235046e08e43d1876b133e29bc2e485dd0a5a25a41b287ef12a20c5c35c8468862b054c47e40f381e60c523ecc2370472114420b90e1087d1f56474815b11c91e3622883550d66105a3bac1531211070e11a801d004e08e40df8f5903851d363ca91388e171e644d246f7846a08cc0058e8d1cf639ac72c87710ed63a243ba8e8a8c830cbc19a893c8c17))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179402c82188017002c1ad8022801701ec01188e112f6267c00587950109002e470897b00f6267c46380230daa08d41148233015a011c73c8e691d86177438b87110e0a3b2c7688ed50cce18f4345869906a6222c442893f00160e343a98968815b14bc47040858e321c3c3818321046a08cc231852f1ce23aec72f8ebd068e0d4c4a8893f05fa0b3c3de916e80f745f4011c9a5004618b431386f700f6249c11289510da61af40978ed480f701ec01186f711c23bfc19d895080f7008c37b897b11c208d41b0893f240a0894493867b0bca002c42789691ede3da41b686630df645fc47e83c1082239b2011c8e100f6267c1a78343010a1e5c24a8453004501ee03d845306860216316862712a21b4c35e84a5076d01ee03d807d8f2a32d203dc8e10f460d3c011c90d002a008c49f80d1014e378a02cd15f1a0d011e3cd897a8083151c2f684c10b0500f6391869d0e4900e634b83470546011c14e403380c2025c3e9403180663b2401884e31d5100d63438222806700e46ce8035006639da01cc0310cd500d60188ea9050a13946ce40318062367401c8ec9006a0a1473b403580723b240188d9d00670a5c1488e8b006a399a018cc9b193a00e476480331cce00c471e84d91d6a01ec02f4031808200c401c8ec90066399c147807f031e07ac74e81dd0c9a014c64d8c9d00be1f142b29083003639dc76b855307920df46958f5b030500ce01880391d9219340298c9b193a136475a90830ac6157c01e8e3d03a62294019403d8cee1bfc87540338066016201cc03907b61a2401885650efd00e674e80391cce0a3403e40399d3a00e473b80351d160a4c03e4039850201f2018c085007a399c0188e8b00723b2471584d709d23ad476084f50a263b3c76982931d3a04ac7fd403d80620a24745403180623ad401c84d71d9100c6042803d1cce00c470480391936327428d90a7051a1dfa03ec4ef1b3900f60188e09007238ac01e807d1b3a3b2426d8eb509da1454760407d9d92145c7ea888b00fa3b3c37380ad022e3ad2056cecf1d921474056407d806a39dc64d8c9d0ca613d476084d31d6a1a1412240318062399c01a8e7700723b24715803d00fa0bcc17c8ed3022a02160428d9c822b0a0441183b10229045e31e86650d15045674e80391d9215847154085807213bc764407d810a3784281807d1d9e3ad437382f1059620247ea883111160cdc08a8ec10a2602b63408ed2810b18f4056407d8cca18f42818ecf0dce47bc178403180723b24715807d006e00c46f08d9d04ee39dc17a8f8d10263e0444b8889010a3ad426984f71d8101f603e8d9d04ee01f46ce80391d9239dc17a8f8d1022204c7c087c9112e22240428eb509a63b0427a84f71d9e378408680972111021601c8ec90cb6326c64e82450cfa3b4c36f8a5480fb00e47648e2b03b21cac73b8c9b193a43d403384db1d69019e37f8886807338ac64d8c9d007238240338e8b010a3ad44f98d9d006201f473b80351cce017c03d8e3d17d20a3c74e407d993a326c4f98d9d006201f43e2805f009e399c6f082c905063a740ee8243100e4422042c0671d1600e47048e2b010a3b0427b8de1006e045c73b84f71bc2025c08684f51d9e42243e6880d04f2091c733411789ee378433884f51d9e0b340eb408580ce3a2c04282851cee00d41488e66810b13546ce406780ce0a5c6ce4067807238ac01881d90516399c02cc1cd1c12016427b8de1010a1f0c7ea824700cd00e601c806b00ee3674020c4d91d6900e664e8c9b0082399c02f80391d69017e7f086ff21e900e60208e67052200e2020ce2b008239dc13f8e8b06f23b0427b85151bc23ad4164803d050a367408b805f05063a740ee833886f3010473b84eb050a3672020c0351d160a5c6ce80411d6a14540e6c4eb1d81010601a8e8b052e00e626c8d9c806b00d475484d11b3a00e475a80411d82327464d89f309d23b22020c4d11b3a327401c8eb5193600d475489f31d92199c31e85131da61b7c02081cd1c1100d626e8ec1006a3824020c0390a2a3ad201ac04100723ad403186471bc200d408a88411d8100d62688d9d0c8e3784021806305ea010401c8eb500e2212c76084df1d92216c4358b21100a20243e78831006a0cdc04a86eb0dde3b3c76d80650c921dc42ae8379005521ae16082cb177a3b3a42dc0391d6a13446ce80710cee034c740484b8c8e378403180391d6a21062898ed3201e20447ea82f109fa3b3a323c647015b0b24086809701591346268866b89ca3aa228bd0f705e237842818ece89a313ac76080391d6a145470484f71bc213442898ed289a319ac87340398072132c75440398072134476040398ce201a4190823b09ea13dc7678de111ba091c01c81d7100a38247c0900f0a2e3b4a41fc75d06ee0f4a41cc549186d209e34a92e4902f1df40018782901f0d047cf46238442087c2d886228fb30d448ad47c18f36296a3d4c763213d073e223884f10a23dbc3ef8f51039e08023c6c6b909fd1be622186f88b7711dc2dd42dd805e0b723bbc4731071120e2278482832f0f7c0cb412986ae04a23b4c79710ed0e1e1fe83868e7f17bc454473d88a24b5a125c64704950af621682bc8e731ab489a42c3889a0b0a102c44d0409106620c873e8e4f106494443e588ee0f92183c449060d1be622e88f68b77) (ReplayFast.packedGroup 6 0x7bc69081e7132a06a4202896a894f16bc3fb820d09761724100814b091212a425391df0ff615c22b6c489041a112c22689611282093483e448991fe169425d40998976026424485a511dd122625d84d3041a12a425391df0b5e1fdc428844708c612247a981db11fd02662b685f909761774269820d0b9212a425391df10f617dc29587fb117a246c8d2809902461ae44b785fd81a643622fcc4bb041a12a425391df0ff617e40c78f51125117e625484a7097608348ef84d308c616bc3fb8f530296214422390d3091115b62b6929d09761774269820d0b9212a425391df10f617dc2fe84bb0bba134c10685c90952129c8ef887b0bee16bc3fb8851088e118c38a848b0236238a2b6c5f909761774269820d0b9212a425391df10f617dc29581ef0b5e1fdc42888bd0c0a111c23180250e2a122c3c8874f0642046c37186b9119e237c20288db0356416c39f89ad0ad9181625d85dd09a608342e484a9094e477c43d85f70bfb14bc46945f989761774269820d0b9212a425391df10f617dc29588bd0be203d4648845b0f221ae429344d3897617e44c584d30f2a083425484a723be1e5c2d789a70ff61fdc2fe840f0ea2238c8ea894100b61cf4494889312a517f62d787f7041a07bc25384a9097617242ee886511fe3dd44b0844f08061d24136895308da45c44a0844d05520804826841e8bf312ec2fc85a111fd17e625d8797134e134c10685af0fee4b8c4b0826d12a6100c22784a9094e477c3fd87950ea249e447187f1125116be10684bb0b9207bc25484a70bba16ba2f5c2930ef61a44978803e8b9b1d243c145c18ebe1d6c01f45b981421a8c4a445b78be203d429c85268b23151c86343eb8ec60faa2afc3f71155121e2e984868aab11d42f785550051083600f820d13410f0622c80c3042108de0478835011600aa103c2070abe0be411b80770781089e2f781cd044d15b611c90be841b243c10685608ac7130c1f245618b3e262a1f2c0b9019600aa106c20d0b4a23fa106c1f5041a10a42cc86ff1329026625484a703e2447423783e4808702640f29259008600aa043c1711502468417881af010e07922afc5ef0a8e17540fa8f790862170a00bc0fb002d157600086fe8aab0be4111451b835605c443941698a9e06d40b488ba89031bfc00581fb03f2320407884808a3303dc00540ed8c46039e07680e70055145e4b8851188ea091a276c47b01f2087a26fc3fd09ab099401144d189a230da269c4bb0f3625f2268c54b047112f63d380808977007c4d044a580e245042c844a38f42120a248c79b0911121e86f854703f607e424381af0986452a243c1c3005612dc2b44481896e00aa1f2c3e5084f15e4683441782c60a32202c4a9094e178488e8cfe87ff1a8c38d43e786de47fa1f2c1f10952129c2d7880304310f36038802a879317ac42743c18bde452a1dcc0d714350c7e23182a9088a0c7a1dbc2b508460dd4174880f009a00aa18bc47704ca0c5c1c2843307b6327a1d0cf6f1ed219121ccc32b0f3a18ba1c6d2710e9208cc87f438b8886054c94081fe86f31bd445c91a486d70cec639433d8d1e09347b08399188a0ae43a1803e828b111424340178be2175c11c8145086210a41118017091905160fa81450b850ce62318438862b111423443138f2e0bf629988688017002c2b642f9801620ba17bc00b0ab90bd6005862081ff002c07f42f1801622d2170c00b11e1005e0058016859f002c32042cd801619d2165c00b0cd90afe0058660853f002c31c4293801618ca147c00b0bf90a3600585f88517002c2e6428980161702140c00b0b6d09fe005855484ef002c28c425f80161442123c00b0979090e00584ba8473002c25140f9801603e210ac00b042908de0058480846b002c213423380160f9a114c00b07c9082e00583cc83b3002c1c541d780160daa0e6c00b0625070e00582f680cb002c170404780160afa01fc00b04bd00ae005802a804f08241058421003b16c41114015888611a2005c00b046e009c11980150e020ee403285f30016011c0e6401583ae009c1dc85f3001608d400a801d046600fc0e18697053d075e013806512f501ee2368f7c807f01940058f5b00f600fa0e6c03f12f506f6221866280cb002c7ad83fe804f002c31686270c3e08d43188233004e0ffc22882c1082e06f40328c7b1d1a18ec19e847509220a7438386b72056446c92d8950837b002c8bd4027921a075c4bd81bd0016005401381cd0452060c4af81d900160c5470f4229801608dc11982290d663d82114c00b007d076603282c1007d07360eb897b001607641148e8d039a2692114c00b04721014941803e83b3075c4bd81bd003e0054013818312be1e9c0058e8d1c5a07340a988f883af007c02341bd803e002c20883a100f625ec00582350466104414e85b9047200fc3858e591cf606f47448d490712257a0e1c00b038507361988064825f115c4e741159fe23dc47a740d185524a9a056c4430c19002e005835d015a002c06883590f2a181403d40d1815a002c29e80d100f701ec4cf40ad822a32d40058539015a3b0c4cf852d134904ae06285d70be203d440a41178a72031488b411580160d64056812e81a30d6400540ad86ba002a042c5f10a4d0026236800880f725ec3ce89a4808f011c4cf40598d46206a011cf691ede)) (q (ReplayFast.packedGroup 6 0x3a8c2718eb88923118c43c888106da215c24843e787e20f9a33ac5b321c519b612c9209242d19ae35a86ad007d18fe31f802a8ccf171c50a4397805e0e5a332c463073f11b41cf46618f4e4864219930f11f5196e3d387828ca708e42a788a507451936260875f0b1d19262a382930b82191e25a91428c7f098404f46358a9a1cc21f7c1b107dd14ee3b181b10c690536221814c819306bc29d40b7816e032231ec233059e1a4493046218bee164443c46058b3e2d922fcc1af22a116f62a385d318c115c6261858e8a8301c42c7453b834a00aa259c79715cd11a60d2816303cd0d2e3cb8a1c86271e5c53542d58f362842153d1cf085647440d580fb051a105c8d6427b835610440f5808f0d2e0d4c8e881ab0bde03ec146854f1f061ebc2c582890a3a1c7a133c5df0f7e224a11fc34f2265062600d800f031108f61f1815314f907ce0f98367063d048640f844308be0aa40908fb48193032401540f9847a08fc2a040a58fce003203eca1700fa029407c826716320c945a4833306962e92133c07d01f2285c052885d06422d241968ba50816191c4588ba281f302941908a17171e0cd41948ba5169214ec5d18b8f0f36029450b832916920cbc58c822515c23d6c55285c901f1090623b9194835b1a0c3b2418184ce022c51041738d2e1044949411b8642451a07cc11b030100d623d82b508b20fd401a84ed01f249dc14540358342058c01a40a5803e11a403e8a17174602940b981ad06962c6455291d50fda3dbc7ab844d03de2d24154846d1126107c570929716fe0d942518b6a835b029403e845302e615c4052807d02e62e8c2348b19142e2d24236824115c207c406e88930ff61ffc86885d71f6e20a45b590b11f6a058c1b283e5035a2dfa120c4750f42464a0b9cba308d2285c2ee8313014a285c03e846916322e8c5d2856d02e6197c5a441738bba1af4154876900f622f406e87df15c247542538aa4814b2e8c2348b1900fa285c5c781730f36118c8b788510fbe4754552827b17461e6c231916f109e3dbc9218ae10246034c2ee8f690f221ae429b8525259a03547a88061031e0bcc42887df23aa2a948bf8669103e1b542228991094a2dfc0cc8753077e0a9c15686c3112a18f431c80a504820b5435183471831129623b83fd004620fc2de930724750a9e5d1879b08c645bc4278f6f0246034c2ee8f690f221ae429b852501aa3d4403088510fbe475455285d722fe19a440f86d5088a26440cc8753077e0ab436188950c7a18e4052824105aa1a8c31f85070df22dac2598c65094909ee25385f882e711a458c8b8f088a2e8c50b807d174a14cc3ce87a70bba118c18a84a9062642942e285c71692213c5cd82251ede05cc5708f51031e2e945c784691632118c85288530fba01f450b827b01421cd4092427b88d22c645c78445174a08945708463214a213c50b8211084209ec3028b7e84f73dbc09180d306da0efc15392af220609f413d8dec88d3007c03e84690c4211442b884690c420d545d1807d142e191e5a4867f15c2177c449846b1002230c44e83550f221ae43d092728c432e3c5d18a171eb62a94250c5c9088e1882234cba3142e11a47ad86470c9212845704649844a191a234cba3142e2e942998b8f1eb62a942e4844708d1191e5d18ba5142e14cc5a48f5b111a2a921bcc6bd06f118ee0bb81e687eb116470941ad88e20fd40d684188c2f102c80445a987ca3eda0a4c0b70b660a34145814886970d2c8a34571881e1cea2a0c63b0c2d14d61a98a60894f17c44b885d7002e408c25388148793044c143d06f23a901f650b85af00fa0c841438ba50a820f245c7832f16321acc3cf928e87930a1c3d28ba4850f0cd4199832d171e2c643238b4880fb16bc1438649171e15c45d2853515c201f423183c9091645bc2238b19030a2a922b8c649171e16bc53282870a6a2b8423087990bca04545bf8713109e45bc5718b188a6b0894143c5350b5e1e7c3ca8a170ae20a1c29accb50b5d0a1e3268b490b5e285c3cf879508be2e9429a8aa5088e122c42888530fbe1eec35e84a90b521c540508287186919365c78649897616ba29dc6cd0a761cb2323c7a322311916366831681331e147f34033813200ca321c0990f6d190604c87b0801b026400646178132185a31ec099110918ee04c87b48c7302643d6428f856e0a3a319c08319610836228820c8c631d0c3a382768c5b020c948418586820612313c32f0629188e19a84688c4314bc234427fa4ca09fa24ec7a106aa127230fc5c9154918361f091b88c0b2e945c784611632429413283fb0046213a2dac1810b6a046e086811b25a917e62ee8ae1171e2d243cd89670ae2111c2228aa518522c622d7c5af174516f67b48d070e9e3dbc37d818f07aa09bc721837507c912865528ba50b9214cc2504313954a2e941898b1885bb3e7c17385bd06ee0b722d7c5a514c915c65708b491dfe2e922b6c79717490ede11983b6803b49747c791a102e216cc05b828b003a10ac0a4828c8ac311c41f9864289a71ff47f844bb8f4632d2254c46306563d7c66744a781720a2a244c32b08be3fba1dfc46f03e23dbc7b483bf108510161b783ed193d08361aa87a10fd5026625d856101321224207856d0b5e1fdc10684bb0b9208040a58405094e24a2202c4890132083425d85c909a6) (ReplayFast.packedGroup 6 0x14cc5ca409580ae147c7ad92ff002a49c42f98a8103560e9404a864d075a0e8c085873904be1ae422d88ae85bf167c5c642cba16e096600a86b324e2160c3a390fe8497015c50841118e461c84346823280af1adc23e866d002a49c46518ca11eb60ce462485ed0dfe04443368ca319421bfc02b847d002a49c415a833908aa0ba4176825901760a0412540578d6e11f4336801524e2328c6508f5b067231242f686ff00ae044635a866b050213042948521136a034c165852b09ea4b5408889d680af19b46518ca10dfe11f400a92710672015c12c82df050215441254057802a11f415a86ef0cda328c65086ff067211541608e6905de02ec02b824b936a0ad43778a810056090c18e40578bda328c650837d0ae60c3418583090cba39e402b84c31d6e148c33884bf09ee217c1258eaa8ddf11547ca46b7844a11f2336c47d216e00545dc92710b05191e2d985068c7b1acc2c2424b9faa092a2c1c5ed059e156613b84c100d111f600a85f30ab2102423e85830b6a49c4323863c8b6b1d1c34887828b0b0d4c94745838be600542ac847d04f616d435985bd081217b429b858321ea420c7c2866d183e311223ec7a71942328c35b839b8f4e10241cd847d0b0a0e1c0d8828503d50e6e126840924e211541cd875f075a19ac15c923305de02ec06680c9229e1b5a1cdc4090efa1e043a3868f0cd61bf419e839b179d1ade0d591d1059a21ca2acc01506721bbc00085590de6026c65086b68de71acc91090ff0c6248ba2acc55913691bbe19c85f30f4e328465186b78dfe26d233bc17524a919868308ff48c8f1d7c167463d8efa1e043a3868d059d160e93884550bda18f432686c90982160c0d581af0a4247643868719013916d622a8257019a05d433043ad88121e9c2e087470d2a1e0a04ac4c3012a078a1d2d05b0a9a06ac2c7867508121e9c3be87810e8e19dc335803f0e72144c08583a4871b1d2c3234339867200541c683ac8ab317bc0fb850d8e92151c8479143000241221c6c04107190eb608c8338872b1e9c0874339872a0054938833917720d041058739007e1a349774339875a1bbc2e485b5088e177419c8ae6872b0e541d686ef0b9216d4223850d0cde2b0a286c6ef0b9216d41d6884f1ed22b0c3b48ae6875b15641cac0150dde17243598537072a1f7c43d852f10790e562e484550be61c547a980a10296143428590f50cc242441ca83ad0d6e3e122acc2250dde111c23185591102215c379455988c61bbc22385590de7122c19a8329169d156642887df0dde3d4c0a585c90e2a028400a92710ab210240d5864d0cd6093484845599ea6052c2e4871501421154379927d080e093447d82ef0d4629ac52185330ab11bce2e4883d0a662e82377cf5b0da7167c551466f865219ba324c6b9256d14062a391e489e717242da44e78b92171c54c44ad8de61d7c324439f896e0334285437b82b61842187c6970b0901a629b8520802b01a42f68015061e151c2e986b30a6e30842838001194241e2187c10d00d2005429b86d2802b01a42f68f5b002a151c02085d30d6614dc94c8001096e12d4243869903060b3c3a0908e802b01a47ad830f021a4bfc2f680150bba14bc2fb859f10f20cec56840158a5e14dc97f869700290c3e08680690d0a06ac25684c306f61d8c3a78d1d1eb64bfc2ee830f0a5e17dc1cf8c8886f71acc0d58f830cea078c0668c20861f3d6c03486850a6e0dec97f852f002b0c3c35c8605219a0c8400a44ad8a6e1acc2f68523213a0e8c08080fb0e06153c942802a86f706ac326876b0d22416c2a682ce86773dbc7b4829782462c448d241e58372078a034c069023342dc087c00119421bfa034c069021b167c50a40af815e043426684ac821b3abc2738d90815f3a8475284db1b1d025606684c10cd60544057406980d242dc34285ed1eb6193404a91150b1e162c335854f1d6e04340c581e70ede135c765410d819a0794926410b8b6619ac06680af249a47ec08c409580d2193485b86850bda3d6c000809506f614047c186990eb619ac08584fb0da5042e6f1810b1c161454892850b21ea0cec175410b821e04340858ec31d1a367c279829711a114060c5841103cd0dee34290b700d2025400084c30c9a17b40f1873f0d321d6c1bd84fb0a02474428e8739007e1a542978f3509c63d0a1bdc64d0986078c39f875b0cd60dec285851523a10dee7c290830d2a41420f1c2390c7d025632680cd012a1d6c0a881e51bc6382c755810d02163a346cf829709c63b2a057c0af1fe5054633580cd0a2a147428581198e7212e401f40af884210b412782ee812b03342f686750b1a1a2c2a684b90cd600fc28685130e7101a67ad8685035642dc0d286ef031638b406480bb1bc600dc0d7863f01fa025413081b10bda046488a837b1d6e328c65082c10ae6078c617847d1cf210fc11680690ce2110425f885f10c21f2431c8819015e34f40a7815116ae17742548b6283c73adc2f6911509b2367c0f1877d25ce1e02377c685216e046475b84d9011e367a08cc1af034a046431f85150da714bc7614119819a378c0478d9f0216046470585151d851ade279804922da3b0a34cc1f924391a2e33a858d0a1e153433541e58092014c0f2467f8a5e19fa31fc63f017600aa343c9ab14291a162cf85a514bd1a062ef87f88cff))) (q (q (ReplayFast.packedGroup 6 0x1bde15b9168846308bc11888428deb178c913848a8de70cb403d46ef81ee4362076c6ef01da2962377c32b064e28ba05ec5ef017911f6078847c83af11dc13283fb03ae467a2a2c5e503e2151469246eb8d221ac4392411184ee0442373c1d70f011b7e23187ed0fbe0e8492246db86ca0f1a365c75712fd1ade069892c8d6b0e8442746ad86460f741b2831e8d3b44a48bf469386620cd44d7468b9d06138c73e46879e6613946dc467f87b61df2339c5e1075919c65148a650cdb487c52945bb87c6110c24243978d9a16ea147c45503ee11e41f8836f22ca1d841d3923324620e5c0eb828e8cbb039c56146599632039c5a4429d853a22b2209cac106622ab21f6d11f15fd0a7e1f1832f082509ae23182b28187030c1a883ed049a3e7447d82b7053e022413591668caf10cc21283a8851f0a3c80f449d88ea127231cc6390fa119561ac85608c7f1ae47ff46098d921c8a07fc215087a03fa303c463112117f605480328bb31f7c17845458a8a219a129c25305490c6e1a6831a8b831e6c587458f868e1b2c95d458d8f2e2e122c4c3430f15160e56b846311a90c6e36687c685bb11dc0fa8459056a030c19f82dd0635008601780208a831e6c56b40ff87e203fa0e7c4470a82073c8f887ed03aa1d622b4c44714e115067a98447039e076c8f845358f2e2aaa294c42324ad148635c87ca89f71a6401544f98f2e2d3a277c1ef0fea472225fc46d144d12a62da8276891f0d642d344878d62477223ec089027110fe1ac8f64873716941cd442f8be616948d444178bda2ca21dbc1f91df50eb63cc84a8873b1e64304438b87c60e2a19ec16f082d0bb6203833c839f17240e7429d85da042414e41c5a0d2071208ec6eb02390e5e1ce839683030d1c0c0417386a605ca068c32701a10e963c2883880bf00bc02f418d8216063202bc44300ad0dde00a807c86d70ad41b542f588ee0bd2163c44d058d0c2e32b848e861311844b642498bba092216bc44d05ad03fe22a80fe85e322f43fd82efa34a048c35c85fc801b1f8c0064221836a06e4178417b82aa1382076c3231465039e22f832322dd02f60e68222816317bc0b480ed017a02c407381cd044103b62f7816902f603b40e680e705d505ee22b817b04110bb61768b3906662ba2176c32d064a2c32175cf79085a027a165c7731ee50a7619a89ed065e2bc20e2c61b05ed008615a81c4802b00542ec8309002a1e8401040298a5a21ba010c30900423d6c62480290f2a034c00a834f08a2103424b845b08ea28744ed852d0d0100a600a834f08a2169c17780291f7600541a78451092e3d6c22d8795004231242f684bf0a45069650e91a713b5024e149877e80530bbc3ca8001002a0d3c01084510bda125c7ad8029085a10bc1c886ff05d60a74126829121ea024c045863f0a9e06942c6874f0595024e04981870d0e130c7128e23099a389a14ec29d05ce0ba427e82510a4d0bae3ca8001002a0d3c22882ef092e10bc37f842d07223d6c14d82a3049a1dac01089b51f064582165cc4913b611bc816859f0a5a284a15cc9d125c626f2137c26105cd094634e86731849093e20582a2838b09bc0e28007087d07161bb8271076d033e2d88506813b172454440498a8e0124038809280930124022856880e301b4038914a80eb17b4243402180420c22039c797174101be0e28d7d03b63632035c24f1e31008600a840d1fd200541a7840d0f2a00042288073004201ac0378d21011e405404e903b0bda121c1858f9d05ce1ab48b182910b82033c28a867e80df0d3c20684511e5e4882010c07300de023c045863f00421dac7c1402180de01cc047808b0c7e06940108015069e10343ca845100ea169c0f383a503860a7487a80010bda1a6427d867e849f047479f86df1e89047636d86e71e8101d6039806f011e022c31f854f03f200541a7840d0f2a00047fb90db09f23c6a037c073002a0d3c228806f0ee21dac347829100ea0334165407585d60b9c33584330c6901be0398015069e10343ca80011eb6114403a80cd012601c4037806d092e163c14e842f08b61d7c3ad8251007e1ce435c85ed0a461bfc29592ff115d01d61a7840d00ea3fdc86d86ad0d6a13d42f6864d0b821a2a03ac34f081a11440368093049e1ee2039c015069e10343ca80011eb6047403a8d21224a00442f6848705721dc43b58073075a458215ccd21002244941a7840d200a458203ac34f081a114403a87710ed61a54347847d007e19ac15c8739250a0bb428e80bb00e607342c7447d8a9a1cc4215849680eb0d3c2068451054601d424b85a708ea2b741d2414383f2050a08ec015069e1e540008e010bda11f406684fb09ee1a6431f84c3023912fe29585ed127214a223ec34f1af10eb612692091f390e967dd90390b1d0e6e2cf8a3a8673458c2844073a07601cc2b8430d8b6619d4897858886170bb432a82e686130c24303801486130d3c00a42ef881a0052067c77f0cb2033a165c09300da1502067c0cf0efd09667dd876b0cf2481c2c7424b8d2614d202bc44b1539005600a8056823313bc2718db0802b1acc00a80958f2a0252085c79b0215015e02b801502171e5c5ca40578f36005612c81190496005402b82cb0a5e1eac76140958a6e161202bc25900ae28442f9801500ae0b2c08580951942328c1cd851e8217) (ReplayFast.packedGroup 6 0x437f84a30a3d02162978868803b02ac00e8b2680c703d4042401d803a04fc03180ab003a04ac54840638f3602ac00e806308be03d42f885390a4e1ae404b844703b629142c98a46812f17c407a85390a46149c33e844703ee0c041ce809680c717bc22380ab003a042410981f701ea14e429185270982000435c86ff00c62bf40638129036e186c285824506a204d2094c0c70d660c4409440ab803a04fc055416d88aa0ef2055c01d015605b40978a8882db02ac00e8257098a05b43a485d30b9211fc0fb85f301ea17c429c8523074a07140d985270cfa1d9405084630f4e042c33f810282db121c2cd85a11679051e85a816d028e423a262c54303ee03d42f8929f06024bda25ac0f50be2150c291847906de0fc4325871e890f28ec2c98a3c86031b241d2827700ca12d494c425781561e6c0fb81a180021bfc1cd40ed86460cac58f40ab8f3602aa05fc357018e1acc2a18487017e1c9491d850b0d1a0e7484140ab81da0074180845519220684215817504ae02aa15bc2b7013d0c06076801d060204bc51181f701ea17c429c85270a4619f41ce83058b422a8a180c0ed003a177422383ad08be031c22380f50be214e429381370d720d5c0ed8a6a81db1e6c07641a7a4e2019439640ed803a03b409fc0f50be24b0c49b81a70a72148c7aa852681db0074097801d01da03d42f885390a4e29fc35c845f060a039a076cdd90602025e2f880f508be11fc29c85270d7213140ed80ec80c7172422f83230552039c270884f10a2209409f87df209e1c5404b803700c50c060848dd901ea0c0422f8a3501ea4a7c35c8dd903b515ae000800a83b717747e387d503b64a52262c48b060b213c7b487d48603172422f821306460aa407384e1109e214441287df0e2a00dc051813f00c608b635c929e80c70c04182822d00c504fe0f7813f10850b3e2e4879b0c0d0a3e15482d6803b0a3c167801d098a0ddc4ff8b270bb6117c3a18f5b1521131614782cf003a27fc167828f003a2c9c23f90590f3a19bc42887df15fa4754262401d8ad60ddc00a8455003a16aa3a1c79d0b92111c21c45ab8bb61b5423f85f30f4e118c1de92ff0b5627d407189ca8b571e7429984390bee111c43c85ab151115ae36a847f053a0d843ce85f312450b3e14782cf164e15ac00a824d20fa46222b5c79b13ea2bcc197846322de21443ef91d521a22a2228dc75d25e113162538a90877b10243a4857d212e1e0c3be837325b902563598094859f0ef40f1c59906ed00be29b85f1081207dc0bc907d24521d242e988710ad60e94916802f03c613447a684c5059d0ef628d89ff0a36287423f82d5051e43441de461d99fe28021dec3bd064627a21dec9e9051e1024154845f258a122c428884f104a3da44e581ef0bba1e4401287b30d721d3c94f861d01a60ef4504451b8a361e6c3a184a7051d1d0e23f90590cde21443ef8a9123aa2bf228dc28f065211fc2f9851b02160d84491451b8a3601f43cd840921a23764337884f1ed233fc012874f0c3a2c14204861d0cde21443ef90d123aa2a5a28dc79b0bba117c0d5851b1bb219bc4278f690f22009435c874f20b619d42df9271035610240fb864d253e01941668653227a3082244c44507590a3e2d289bb051e16945218a4d0e860ddc29985db0f3a1d2c2448447144644343acc59314bd1d2e2e485c71446443452f47438bba0eb42228a348e831d24945473f8b360dda147c5a514d61e6c0fb89bb149a290c22f873f07ce4bdc69b874914460a3c2e4889114691cfe529873f19fe231442b859301ce297c51a874911651cfe4dd807d06ee28d400086ff0a5e297c2b1c5c70c4d0bfe17f80d3253d0bde29b82390ac6472c29186af05ed158e2eb85ef047230842b185228e7b150c359872c8dc31184370473b8bca06743ab8b868e6b102c127829b0d2a444a18dc53f06351c3e2a183fb0d2e1cb411a877a8d6b30cc3bf40d186b203445c9439d9fca0e9433540d196de0d7406883dd17064a741a28b4d174e110c57285e5075903461a8839d044a0e7409584430d6a0c845a6900b109e20947b48851163a0e741ae8ba7155207bc06884bf19a6034c94d439d95ca0d741ce834516990e761ce8ba68d6b0d740c646878bae1c3a20cc0d30831046635a81190d0d1ad626e84e909d636ca31cc5a30b3a2e5a05fc0bf2299038e22383ac801f003c0c1406380c618e407142b388c21ad4159464190921902398c53f00a90d361a686cd0f951cb61ae928e8e5703a48ed437586ea059c8a94393a3764b641c946098a7e182238fc0f5043d1c5e25f88bc8e2702447c5471187fa41d223ec539027611f417041d783ae00fa387c701099d1c3689688c0836f03d42f88539036d071607a85390be225240dbc527038a148a0d9c47901ea17c410f85390a4e06dc0d9852305c207144a44509896e14222dccbcb0b720b42385c84f01cd1c1e069878c8e0b02448da41218fbe04840ff47039056413a380c5ed018a07d429c891c8ab70aa4073855b17951bf61a680910d2e47aa20ec23b23090a2e2f2846d033a1d5c20d88bf1182107489641a1992224dc21681a1034e0a2c023916886d7011c09842ed88120d4404882ec81df0cfc132883506d60fe407742ed85da401237cc76b241503be07780e912ee00aa10ec7fb043905960b281750055)) (q (ReplayFast.packedGroup 6 0xe34032803f04ee21d219ccbad0e450b06032871a822f175c08b80c5067109860a8810300e20d5c29b8261058217b419d884f01ce0ffe2cf8b1486af054416f82618a6e49c417b855d008200541304071803a150400e8ae102a249c41ff874910e2051c03885370aba0bdc020826180ca2f62038c45506ee1acc6a780c706ae09842a1923b00e204ea1ffc01d06c3167c56d42ed8b3e2aca160c12906ed0a3e048847c847f172453841698b92171c5364151821605445d2815100fa040c00e8ae108d62e3c1958169047e1024552844709c2122c0a5884f1ede448c7a8423f954a073c53241698bce434497b4151803a040c1478b9524e22b9c11f82ed06ee0d8454081510d720ffc160832102d10ffe958884e86c30bdc21742ed85da16f41b083230b3e2c4a1b0d2ff1bb2177c22f82c1000a213c2958f6f1ed2086c06992b321b10bb62f98395085d05a6204809105da05a480286790cd50b0622f848b088e2aaa11fc103051e2e5411f801513da0b02188c5c717410b0600a836118f60b02147c103003a0c4414743bd893a122a0f4c08b03d10c462f9839506220ddc29c85f30f4e14b4761431186560c4400082c125fe37642968004858317cc16087a707790c46195845f07fe0c44043849d0ad2122a24ec84f090f3da43b443118b7a005424e8311090e213c3a78f69004912761ce8015062221443ef8dd914e2080c24ccab9014e276a243ca8108ae175c16c8171042202e41f280c90ae10ffe195845f0be61e9c1de823f05ee05ec07143bd802a45620bdca2902f629c21cec5c715b50c460738ab8851f040c14782f70a3e021c273802885ef1d242a385d30ace00042588480847f115c11f84ce82a3031c37b853909fe4714912802b0982054216bc5a117190b0622b8686851f00740818ad7002a0d8414e8c790aba4c44508827f8a66099a122c00100e9038e53685dd01c508fe2eb80010e0108b6116832b06462ada116cad5064e2ac2081c103164d069e29b840924e212a486c41698122459a081c169020616f42cc8b488207167c5a140378bbe3dbc1b68f510436040c3088199006d05fe2e485c7150505a62d28a42817f166c5a440958f362cea01bc0370065018e2d08b4280b707d42ae402f8b8e2d0a00ec01d005e016c59381691675016e0178b2700b600bc52184f903ee17cc2cd85a10b5e17bc2868b4280b700bc02d84a3164d016e017801d167500be0178c8d017d00be017805b012a018c00e887d13f1016e0318095005e00740bf879500b608fc2078fb880b71e5402d8b5c82ff018c04a801d005e05fc43e8b5b0bba14cc3b48f5b11862a2c42685c90bed018e01789ff012a00bc00e81a702fe08b42f8823f08ea3de457e8a9116e2034c2e48062847f1e5c5ad422d8f2a007430b8b5c834f025405f8d21005e01f42ed817f0a2e2a4429785c910d221bc57d417f812a46bc05fc02f003a2d7204ac095005e02fc0bac79716e102fe017801d16ba025400b81f70be629345b885a10b3616bc2ae92ff001227ea00bc5f108a6216400b92a4812b00740178b5d081a007401791ab16b9018e2998ca4805f018c09f806302d2018c00e802f03c6025204dc59900f9025608580bf142217742e48009010a2c32017c063003a02fc017809505aa026c03e90190b820aa48ea80a7064a1fcc41082d1047641f40bf409b8f2a102454081ab24e2193480c85c10b6a00fc15491d5014e0c9413b87f3051e208435182d10d4208ec21688fb02ea097a017c01d00c602fc04d801500fa00bc0bfc5931719026e00e8a1102fe026c80c8b0f00fe069a0bfcb0f08da17748ea864902fd069e23685c923aa029c19287ed023e3da4069822d0fa905fe1548869064a1b4416b40bf817e05a620086770a2102fe8688a9c80c7007403180bf191a04bc54e40bf80c6007405f87950906007403180bf0f82007403180bf153a069c16c8169021502fe05f8a5b017e2a7416c817f02d2069a0bfc0bf153a17cc2cd85af02fe4c4450880090b422e2a0e2c239253d05a69388169036f17bc17b40bf836e02fc51141b788ea09fc0d389cb089e11d40fb860b0b42157497f80091541069e2cd807c817f11d413f40978bae42c42aa820e80c7007404b80630f2a120c3e087950906042c29f85f101ea07dc05f80ab239640645c686c924f61fb47b481a701ea17c48e586b9096a2e3c20d8b7680c7025c00e8063094602ac28f4063991a147c23685dd0b92174c29c81b700c607147f286b90142406493740ab8a8607dc2f8830100c5025e00e80ab012d076e192828e815702ac1888a108157076c05582c1064a0a3c35184a314b617c40fe81f70be6166c2d782450a3d02ae29b87950c7a02aa0edc7950626042c2018475089e1264190823f06ee3f4429781da847f042c227879508ea100c24c832106261e5c23685c9047e113415491d5014e13bc3f9836310420b4411d83a70e92165c5d0423f82161e5411f8fd08623128c1a54257810614bc09242458a6e1bfc18092ad25324a8c7f641dba3aa1fcc3ee80a701060492055c4a30b81025e04b80ab00fa166c4dd85c90367002453540ab83ee15744da85c9001216945354097803a025c055807d0b36296c24e8a3481574bdc0fb85f10a6e0c048e58069020201f47f0859b14b626ec3d0832507fe0a3a04bc01d03ee) (ReplayFast.packedGroup 6 0x4d217fc18b03f2420216cc1a925bd01ee03d8599027e01f4153c5d303ee17bc0d585470b16419c256878720ed0a1e5088255141109d629985c9088e188a114c4ed02ce079a021c52b0271009e8e881ab054e004c0b78043004d01ee253859f00f608a46908225050e177413a8085160d09d62ee85c904e90a1e03d8225003a112c1148d2103de167c09f89ef13ca282c23680e705521ab442887b314020d8c23c892e845301ec2cf8229162a17740424229844a007403d81ef0b3e04fc4f78a170452279213ac463059e2bac194826d8a5e470203dc59f027e29ec4e3807b1a422a6429792ff0c4d01ee2cf85dd027e271c53d8151151a2a7c1368a9908ea089454182a9064a17c494b8f791526034c67f807b117a1af425f8aa106b631da136c59f153e177409f89c714f605445468463065e095446a8a93109e06a41fe8f69104a00943ea874f0d720f5412e92111506333c15482ff1541095667f8f5d029908a694b8a010e2e1872098c1a90e25033e07b8130809f088c02780ce842315e4012415186fa054403841e9850e449a0c0cb8f033a2dda0bcc46104210546074815120fa09543a4840902f208942de81e90302079c0a3908f038e152411441e98be603a40a8907d0e9210240f48f890522196a0f4c0e920fa095420481790e92195c1d7844f08e615f41b9837103d1084685281bf143907a6140824304e905c65c7921f16ed0546136817102a203a20b8c0e904da1024540817108ae0b642eb821101720f9406481e882c3171c58a40378b9213cc2308037045e0efa072c4f30b9211842ef8331214a138442788511ede1f7c7a8821b2602018409e80a90146058407287cf0fc10b861f68b0884db09b41ff42bd89362c12136c26d044a0d82136c6d30bbe0af497f80e9089a0dbc136859f171a28548c482e116f212442fb852b0d9a1bba1b7c5df057a4bfc179836f0b3e2e344c38ba108c219ec198884f10a213847b787df1ea2086c980813d0bf90dbe15e80e91f4a043215ec3ff0da60af42ef8084857b0af41128a7106de09b41128ae70a661774434436fa5fe089453891c90fbe21442c1435788c645ba170c76307dd0af61128ab881ff1bec019812281d303a41be807105c2036e07f835701d20df403880db0f8103fe074837d00e217cc7b682bd042a03fc65083410f4d0af61ab80e9002a0af21abc59b01d20ddc1be807101d20b8615a833f018e3e7215ec2e10ce103a62d280e905790bd62cc8a24857b166453240e986ae03a2114c20b06de0fc417a822900ca0af435043eb86da213a1cac5c714bd05a63cd8b8c81d305a4085816901d21e5422b837d233201c20b4c0e91a6e4bdc1be8071072a03a469b85a505b204bc2eb816914be171c23788af0d021ae406985ed063a4b2c00084fa872b0b8451480e905c234dc15d40e986fa01c40748795071a042a074c0e914d603a41f583951556073c5ca439585c22b9a074c0e907d60b845148a5b144628d40bdc3310a5a18ba074c39502f60fac21a8481153a03a45524481839e166c5c7439582f60b84217417b82f6177c1f5837d00e211bc1ca8a9d14fe3764306867b152e213c23b836f114d0e560bd83eb0be6073c1ca851e82f70fac1708ad715720cc42f984630f4e05ec0878ada87d71204535848107d6166c5d243eb85c21204573846f0bbe2aac58f83eb0ff61f7c41d840109462e82240c2e10b4a1204514837d00e2299439b866c890316941708a2904fe177c2cf852d0c42297a21ac59b163110be2cd8ae08577168456d40e999523dc433d409f857603a405a809e8807157403e421f8f362a72067c21f0446411c91d404fa476013c0674253811a094a0d6c1ad0f01100622685c904010f2609c84fd02610e36227919885c30df4112807084ff1724511416994d614cc4dd40878ba603c407582e10a1200aa038c599008301c404380410bf601f2043c10300e201045d280870c3e00a2043d18f00f901268688534808301040438071020601248d781690f2a44420b4c0150bbe43441a581131fa21fec3ef91d50a6901260248041235e01c2024c0710082012454081688093040c043804121a2091400a85df0b3e012497f827f1429099e29782668093284c55083c916250106043804900e201042a1835f080649c43d085b505ef09dc25a404185ee10042a385d324e242ec020838d096200fc3c3848087d708647f8818f07d62e12200c797085d0bde17b8684874f167c52f404980e2040c024835786ae1a12147c0651841069e192904e8093005423585df00920c4c1a580dd1fa20c941474049889e17b40d385470ba615740fd843503f2100c3a490bb074e01247ed8bb50986136464241a7834e0c4477f8666834f069c4da428f8a5e18ca0d3c27f085d021e0388103003a021c262416986b20a3a043c1a7010e1d442de816904c300a457341a7802a100486882610f4216d42de92710bda14dc0d3827700222ebc0349083098201942854261a1a216f40b48260899f0be40f544c5803a127225ac7210e461a3403244a98a861a5c396860900c9128e0a58740893b1694514426195ce00244ed4151995a4622038c151020601c41308b8f0f362e3c03e91890bce187c55281cf088e299463286df0676080c42780a125d61962130c15104c21e6c16f83578bda49c42a385d30082)))) (q (q (q (ReplayFast.packedGroup 6 0x38605180370066177c00280d308c2086c7b7884f13360f6c3fd87df1ea6052c0f684f302a2039c4ff80e3029a023c50489f501ca090a051c07b157200dc03d80a313aa00cc2e4835710a21f7c24c8714814701ec55c80370066172403d8151014621443ef91c90572275c00080750135028e051807b006e00cc00280d302a2038407e8463029a111c2e488910916274c1908265046e2882070c9d1065e14bc31540a380f600dc01980a313b500de0198005006e177c069846104361fec2e48f6f109e200496a852b01ee0384076815101221a5c8c28d2b023103b607b8461088e177c069821b1ede213c24580ed15e503862e487df0e2a1184223848b13363d4c0f780e7058a040c1c0841e806f01ec55c800500f600cc0708037075e150c0a880ff0ba6021c0099203230903fe1b7819e81cb068c1ba40e18066111c002807b01ee08b40708ab7155a117c1de40e181ee172403d826102b62d3a01bc0f7000900ce00280d302a200dc1ea85df08c2086c7b78801109e230c07089bf14ea110c0a6848b14ee0c840198a7881c3118422281bf01ce45bc8f889c313820c841ee8033138900de00283d50bbe034c230821b1ede213c07b8a7f01ce2a22019d1a50d720c5a002c005161e01ec00280e10a6e00cc2e4803715ae03948e487ed0fbe3dbc7b482f100c201f2072c037000a2842070c0330b92001403d803702a2038455889e315ea2c342ef844b0a6617dc43c887b1ede1f7c10092e302962c1c000807500f62ac417086fb07fa448a070c033000a00dc07085df14220bf45ca40e1800a0382019ca9d000b001401984f300f600dc072853709420c844e68ff70d9a163c4ec8e8081cb13cc03d80a304ea2ada051c4f30b92029c8e4832f1122202c3f9845d07b61f7457382fd0a66176c092807d00fe07ac0d88ace806704f40028037014627a429b84470b92054407f8033064610d40a789eb07f203947a9871525c6052c16489ef03da2fdc2e9808f240622da072c7ed0fbe3dbc7b482f11ea20394012414f82a2111c07f803306424b3429b86cd0a4a0eec18c40ff81fe0c8c08186cd03c2471c50b921f13ed03fe230848b109e3dbc7b4833b1ea200942f680e58af2285a051c037000a04f42ef844702a203944ef89e7075a0ab44ee89e101fe0c8405140ff8bbe111c1d684610b9213842458159029e213c42880ff255503960e4815101ca10d40198321053a0cc450380a387f20fc2019c4610bbe111c2e481ef09c2122c051803281cb177c22389fd075a167c072413d80f600dc4ed400594fe00dc09e83d5000a171c0df884f1ede3d447b48aa302f60092002c32f088a14bc002417b8af2164403e413d806e272a087c07b13b5038e3f692e3142900de398803681bf037c36086bf06d203e201bc0e3006e17cc3d3810f0b322e3a054c8791ede1bec43d87df0b9211342009301015204f407fcf6f03e211bc11880fe81c705ec58f803701c6080c0bd8aab02a216642b58b4701462da20bdc20301c600dc108817b0b320004296839900162bb20bdc03701c6080c0bd82118bbe05441088a7514e608ae22183ac842319ec42784450bbe08441d685911509084633d884f1ede3d447b482108407080c01b80010b3214645d24033909e21440ac814f1ede1f7c7a8821b0e2a1854019420385e6038c01b81c90be6080c11587a7021e08be2cc8b188457111c2e485d308c2177c2a9810901ca0cc433d84e1109e21440ac814f1ede1f7c40f8f5104361c54019822f045616e2101c0e3006e29fc33d884f1ede3da47a88591004a15e4552419f90a219720adc463214a213c2438ac281c701ec57383d501c604d603d8ab881c71724198852d0629038603d8ad6806f00dc16f40a59ede3da4030c4270df500de08481c901c6104c36a83670b92111c05283ed006e018457586df040614fc09a40618392042436a803705e60ab437e8b00806f111c23085df25c6056c3f686df09c23dbc01b8f510436164c19b806107de20b2052c3670556067c051c435088e172423085df03e2039c19186df109e13841018f6f1ed208c40ac814f01463d4410d878f0af203840529092833f067c1df8b42886b07c435682ac877f0bcc15686fd16f10ab6223814d006e213a0cfc4470daa11842ef810903924b8c0ad87ed09c23dbc1918f51033e086a155c1510c09067e2c98f6900c207c43c8878f0cd20aac421819f077e0da43f442ab85560ab4397436794fe10d42cf8367109e039c0a68a830dfa2a4a1b3c4610bbe3dbc7b48f510f1e0a5c2bc85ed153d067e0f883bf10860d9c0cf443582a2167c546441387fe038c369859f1742111c2e4867b0662214431787df0a561c1410143f1993e10cc63943ef8f9e183c5fd40e380f605440718543082607bc22383ef0bba118c1f88ab3086a2af407383230552213c42884e110863da440f83830f2218fc2dc44358a864b341a686cd0bda235a1f8c4630bba4b8c2c987ed1ed21e4435c84ff15c1038e03d83f1086a08b4209846309c2056c56c80e3157910d603d83f108262b6c03d92e30b261f7c428814d08c610d4566853b15bd10d6221848b064205348528ab512e62aba209c59f14d90fc60a883ef8b3e2b12116c22d08250fb60a88afc87ab01ec53843af82a22b221b9d2e317190dbe3ef92e315b504d6050809106ba) (ReplayFast.packedGroup 6 0x17248e480a703b613bc3f687f3040a1a8c7b7882111260b441c180550a82015c29b85f108f20fec0278f791ba60be4710422da46e170491b821f0552080c192844908da1e6c91b85c9239213bc3f683651ede2094449854116ee104423c81a90832474a108c3fd0dcd080e10885a50405085e354823524ea17aa108c05505aa1e54131420380aa26ea100c89301ba11ac38141f3881a38e20f0c3411f5906fe29b82c0834b110c96440558dd2042c02a87950635068e07b81e080ab1e6c0d1805502f71d8c3ca869707f61e0202acb3b02f601040cc8055034a19943ca873d00af1f045bb85c1043e015c1b282a903de1fd47ba41a58f2a05ec02080550e7a1f040cc8b770b8204ac2a081f1114205e43fd40558f2a068c187853f0f2a0d742088697012201520d1c17b0f362e3a0bdc795221e05ec085419f884649b20bdc6e902f5015619c805483331e6c5ae417b82f6166c3e041818d9a0d3407b88d682f71e541ae84110d2e1ca42544179967612fc5bb417187ee3c120b3c13d144505860748a4c82bf04f452d415d8d221c920adc13d145105661128a28829f1bb476540f98d663f9407c413d800604d604885390fb104a619f90a0824b0c8c2ad41178a6e0c02087c44b22ad03f62308484805b17c401640f98a8604a205dc5a50c71025e22980968167040c591407186fa01c2020c37d008102a605d82b6814b02cc37b407583ee194a021c5b1061900f619181f2805b07dc268402386460c7a002c79d0871000e0168003000201d41174003800602942ef80230b9200b40028151081e1e8440b835b0d2e1e047b9874f0d060a4c01e852b1fd5000e05285df0046021405280230b92177c0018a1d0a5a17dc43c8f6900f60694054402382a200140168023081e1e8440b835b0d2e1e047b98683052614dc01e4023800a00b405280031a66272c55580011dfe2a2439b8a97243e01d403e4003800a1d4400280a50bbe00b403d815106b202440118441001a18040c7814b0006172410087ed0fbe3dbc43d82170bee034c0214003805a0014048840b02a20d6439a800d00f20afc300807b0046108421180a51a6603e415286890d2a1a3c0019029007e043c5558d330a5a2a241938378814b00148d780a481c746fc17c8054814b01ec573807b014a03f42ee80e281fb00140168d3307a9038e17e89da814b0244002840b06b244440168d3300f60544052800d0c0208fc0118079084610840e180fd054a1dac34a868f205200fc071810f8d9e1caa07ec601001a0244052840b01f334ac13c80370b0e02ba071c261158500de13c86b48047008c8888359081602442478735001a180403c817702ce071c7e582590c321a9a016c3ff000a46bc01b802d0b3e00140718ba11dfe1ddc5a140378b3e00dc50a40e38b3e00dc03d8a1515b6177c0428aa2806f00143a8803681c3133c0f640a586b21cd201bc037231e001201bc59f005a042497f8aa31742177c29685f710de02a2016c07b06c1009620781ea8047103c8d1400d81223c02002c005001a2c3a002c00503ea038c2ae807b000a00dc00685dd0046284401293110059009650886d50bba21e443d8f6f1ed22b5c0f8811302461bec68391a501a6035435c8669014a009402d8f69234a1ae47b786fb031e048c069846f1676060429b833b094a1492012d31110c615ec01240a58d361b0c423889a804b48bc03e4023801a2e540118025001a177401b800503ea14cc2fb93110137157404d4023814a009400685dd10f221ec4198b951ed246946838669001a3dbc09180d901aa1bec089800503ea05445ae86bb089225e459d802316ee06041b2819906da1d4c2ae85ed01f20e3c9888b8d0a8a057432040a580f6003456b4025801a00dc508402388de137a006c023001a054482b81350bbe259c012884f001a00dc0a88afd15e6053458282650b320e1c03e4025800a00340128135006e07d40528402804b01ec0068023004a0bb42ef8161005b14bc2fb40258046003403d88791ede2ae444984611102215c43c815120ae2bcc8f8848b09220f6c19082bc8047003401b89e8801b00dc087807d000a07d42ae8037021e01f40708023037e213c7b78f69001a17b414b400d801a167c5d0400d806e043c03e80050bae03842ef8461004606fc4278f6f0436034c00085ed0d32036406a8f5110a220cc7b4844512ce07c40fe81c902a210e42e3802f004a1f54124823101fa2d9496587550ea61aec261836507ba066407c802b071e00b4006815e821f038401181bf01ff029442740fd9686137c5bc4023806e00140fa80fd0aba01f407084610bbe11140a889ff050e0ff407f85370046213c073848b13ea0c8432240238002177c7b78f690046086c3ea80670d6d03fe230844502f2287442783ad09aa27d207ec037021903b62c98a1481c3038400281f500f6038c2ae8ada81c700dc04d40e181c214bc2b140e1806e043a051c69907c900de002803392e2332c29c8116800b01ec0028033006e028c56b85c901a62c3c07087fb024503863ef91c91421028e01b8033000a028c0708245010e03940b840e181a6054409187fb0fbe0dcc5ae40a380f600cc56b40878a72021a01bca9d0067038401980a30bbe0014069846104363dbc427899b07b61fec3ef8f53029613cc01b815113be05344f08bf70135)) (q (ReplayFast.packedGroup 6 0x1de00a813d00060ddc00485f10bba00740fb808708860eb450e853700ee1acc1cf8287022e03940e24087802a04f45084077802a04f4039c00301da0dda038c009003201c408481f7002a166403e855d074d01c6004812b002a16641bb807b1375018e2e4819a80b7174c228847503ee17c428883a5044605dc06684b705b2143c94382da805f0054011c87d0005002602d802f00460054004800b085d016e0178023057500be0118009002a056a011c023005e018c00a8009001600bc01180be805f008c00a8009005304f45214023801201c40118029005e005402d859900e6002c5b54073802a073c2cc85431eea1fb43ef8f6f07420bc437d88a1171e07545bf835f0f4205c202dc0150b32012609e803d80162992017c009004600a4038802f002a04f42a180b7002a3dd43ef82f125ed00be00a85990a8604f40174029807a01242e480710a72016c6a9802916e1016e00a87ed0fbe3da417891a7174900f62e48015027a00f2024c5c9002a04f42cd803d805229aa017c01514ca297c52682b105e1008e0118015001216640178aa5001715740fc843d010e002a017c305002a059a011c00900e200bc02481f5002a0314039918f0b32016c2eb846b0bbe07c461489490aba2c6482b86a313222dac09283e306123f1c969803d0046064406f4073802a166409e855d14c9016e2ae8b8e809300240178049002a01c4039859b0bae03140fa85df12921574351805b08860eb45d2405b96d214b46374049802a07d4024855d231e2e3a024c59b009100be00a8009005e01c402d8077013a30a42f6833b109e039c1358afc813b16642d08b9a80ef005409e802f00b616645328c290bda28d419d870a805f463c038802f00b601cc03b809d00e202de2d08b64813b005423585df08860f8c7e3870725a501de03b85a116bd01de2ef8443075a16845cc4073802a177c09e8a6b045601ca02dd18f05ae012600a918f02bd00be00a813d005e166c00a813d0092110c52640498bbe0eb42c98a5c805f15cc52b4009812a1274004805b012a00bc08180151512290c7ba859b0fbe2d2429b82f0805f027401785df0012005423588931002230c3c886b9009201f42ae8537245e48940fd8077020d012600a800900b6025404e921f016e166c0f4804914a6083451a40b7812a016c2cd8a22813b016c04a8071001200544dd89cb13fe166c7ba85370bb201f204ac01503c6000a02dc1f5005e005404d402f805e2d0c00a859306ee000c02d402f821a00bc97f811280b71684521402f80ae1a12004c009005e2b9a004c095005e005405b809d00fa2b0c004805b047d0276017809d0ae6166c17a409d816e025401780db047e027205bc095005e0e7404ec009158502564ed802f82162d3c08580b7002a02741bb807d005e03542e4809481ab14cc2ef80150bee21ec3ef80d5012b016c544402f802a14cc2ef802f0bee21ec3ef80d51512177c081846f005e001459d84530bae14cc00a88af0d721a0406985ed063a000434c809481ab005400181031eea0bf4515409d816e042c2cd81511486036c04e80150a6611bc08185df03e217dc8168681115e21e443d80d901aa1aec7b786fb0af6219c27881491511054605b85330b360054237810b0206177c0f8802f0bee40b434088af10f221ec06c80d50d763dbc37d857b10ce13c40a48a8900ae290a0a4c7df089640d430a8642821702dc00a8eff02921724188810b00fa016c555410b816e005477f81490b920c4408580db1555052605b8113802a099a085c59b14d502de05b89f481b700547e28002816f02dc50b810b01b62872085c0151892016c33340db8bbe11ac00a8ccf1186200410d80d306ee285c437852b01b643642ae8c3f17b1036e00a8377000626d205bc015143a1af492781950b2626ec50a80031f8a3124014400588860012039c015027a2932024c0491445006600a80190005015e00a8f5b0005015634989b9065e28ca024c01514b626ec2798a28808300540018151149900c61bb8002802b0054018819900aa036c2cc807d0b7a015a00ac0b7246e1e5400a84830965005605b923700aa1e5406d8041002a0ddc0b6859300e5010605b92370f2a3f441c68055016e48dc1a580db0062010408181e9009102de91b8175006300c408580b70062015418981130e7e3f42089c5f50062044c3ca840d201212cc229884509f201541a583250bbe02dc18980830c49044e0188055016e0c4c3ca8113096607dc0b184f9108a10a42cd807d0bde27c40a44163806201541a585350f2a02dc18990331fa2029c7ba87f30fba0c9412b41498b4201ca089c0b700620c4c29a8f750fda3dbc02a834b0f2a224c45084f90b12163205bc031016e34cc2cf8072816f1e543eb80310a6a02dc69085990ad902de01884b30bbe01541a584f902261fec3ef91d503c63f4200cc14902c60cf40b78019016d05261fa8247085611641048149091905be2f8816f02c60cf411c82ea812b0f94107403180621e541a3869724a500c6018805503c500c691b8031012905a61ee81a4806348dc2e08031246e16943e040578b3e05a2027c59700f900c63cd804f246e00c425385408063080c19292370f2a07c444982010ff61ae43c481790a6e48ac11a8030809f48dc2e09237043e0aa41018325089248dc116846d0f36) (ReplayFast.packedGroup 6 0x2a3a074c0031391038e0018a8681bf000c5a240db80062cda06cc003154d035e0018b9c81ab000c5c040cd889a1dd205fc5e508c20f840c986631fe210541e140b780062e4c29e8003172617a42ff80030b9e2e4a056c7850f0e00fa04ec447213249f204dc79504a9025e8a48b6d10ba21f404b80868133000c5a6409780061e545a6809580063bfc572408780062e9a042c0c70aad01c600180710daa007c068818d16de2e8c22184630bc204fc57283ad00ee2d341fe849b109e42940778b1c80f71ccc01a407780062dbc01c86db170501c600f806180062e9c29f860101c6003202dc5cb06f5016600f801900ab007c00e807d004e000c25e8f5b00aa007403e846300b21e5402b832f061e00e4031918700e101667ad801d00fa07d40018463097a17b4031805b00b21a5c42788530a563dbc3ee800100ae105c0918d25065e15fc01e85b300c21c64765877906162322038c0030fe2048c1e78b4c80c7000c5724061882e17b4692857f0a9e16042618411135a1dfc8de802b054a0a542a8405b8006235458e4059909e3dbc7b482ee80af000c58e405580061a92024c003097a0082020c003169500f600180dd169900e6001886c803b00742e8802e80630d1c2088697006a3dcc39481ac803b007c0018b6f0062197c00e4035882246da018c003003a006450d84bd00462e0c365830280470ff41a3883504ca00e41cb401d8062174400e8b27006244ec2538f5b006a00c42e8801d15922d7482c8022806b00c42e8801d13fd00c600e802d005f000c1dc402d80062dba014c00301ad0076253801c8043000c50d401d804245540018b4d003a4554010401d8006007422f80210886286c572832903e2178c06e8967224e02b43ca87fb0ffe3dbc5c1881f1052213c242869700522c741548fb5034e0dfc35c805905a500a634b80290d561ac4108402986a61a5c06e85850e3a0abc29585131c22189426d8e0e804300742218463004227d45a78ac3066a1e6407f848a8047178c3a6896680430074221801f0006286c57285e3000602043ca8966803b000c00e80210046180c5a64023803a0084301800308a6286c57280dd03e2452458e87a11b062e0c25f821c8043008465a801d0f4600860018f5b0bc2286c5d38ae5169a2c7404080dd0d7a0aa43ca86f2803b007c00cc0031725005652780038006169400a813d0046166401e40038032000c2ee801d0b320ddc2d28084803b16944dd40038032000c2d28a228033166400c400987fa06a431d8228800b1b1c0eb40038b4a015c0748a4d000614bc00a80050bba007402b8a53029a000c084825510aa213403e81f50bee15741ca400580ae296c00286130011007600e802908c6015c0018015146a235442a884d0a5e015c00180150bba04240fa85f701360e5200ec0090042001602b80030212005400e802d02c2294c12a8377000900b67ad804100ae29ac02b801d000614cc00485dd1eb6296c239810903ea005451a8a530892166403e8097145215741ca85f710f20d0c957401d80ae000c084802902c23d6c002c05514d6005402b80e908c600744278f691ede1774001810903ea002400283950aba01f403081588053015c52d800902b21cdc004401da2de0074245402188b207d444186cd06820ad423b809903c209c4010823305d1000e01485990006005402440298006008e00a813d074d00762218a2c800726ec0048015000600d44ed8019002a487c00481f50006217400e89ff042a282200ec0150012000c01a89db00320054001800915c60a1a00cc015000604f41bb4009805e00240fb8015005207240168019191a068403e4019805a008c00481f7002a00640558402803300b40148019005e002400e801502fe016c8eb8665167616840cd8a82805b166c014c02f001207dc00a802d0b3200a46468377012a01ec51e402d805e002400a802d005232341bb807b148500a600c802f001200a40848377013900a60178029006100b601785931685006601180090be207dc00a85370bae006408b802c8033002400c802f0735016e00a8b35150a118c03140238b4a00bc521800900ee323401785dd00e2008c05b8377010e114400e837d00b502de00a807b1456290417e8a1e810f01c4017817f00ee008c2ee8009002a021c29985f710f23da467f80b7252e2cca05bc02f0b2628ea011c009191a00bc00a8023136101de0388077005e02dc5448275169d02de0178b3a813b005403d8a2b143e0b3c51c4087805e164c5a04077805e27d4014c015005100c60178015006226c2017c5a5005d01a629b85f103ee42742618068805b472c000802d01961422039c507096e021a034c0690bae000434c84c10b860f942a6828e805f00bc039800900ee17740fb85f1013a1e8405f80b7074a14dc08b84b506aa021205fc02f00e604242ee80b70eb20ddc042c015010a28d205bc02f00e2288a04ec02f00e601c413f81b2812b00542ae402f801200bc03b407380ee002464689bb00ee0024646801d06fa0054001845100e6016e02d8fa680e70054039407780ee025404e801506521774038846d14461724136409d94b6025603b8109012901de038807708da1774004801d002a296c22183ad137616642db86b90faa3f1c45e83dd0fbe027451180ab25c6297a04eca6323ae2942043c0010059))) (q (q (ReplayFast.packedGroup 6 0x1a5c2039005011241ac71c409d888a02740bb4077810601fc04380b7005a110c0b1836507c211740f891bb00ee1fec7b7815110661ecc42780fd014e1a5c05140a78296054c0ab817702b617547bb83c10e663f0402b4083810e058c23381930032008401783e1005a110c8dd8f6f109e33cc07e80570652020c04c40a38bca134c3a791010725020e2f2818502ee054c04181de80ff01fc05181630f2a006401781bd0059028e03f8795010e02dc0b18663088e110c2228177005a02761f4805680ff1e84043407b82a6029c70f90a31ba1019620582e280bb0d2402e87a30f1501761f9826500ca1d3c23983490b4e127c3f284250f2a063c63980f301a6017403140759d86053c74640699e421b64791406587ee11dc29491a2808b04fc03140058032069c011810b005200b41f1847704ca0fec1a38e7b065e015c7e68bdd04960012011c023034d00fe231846d01b5009e05e80750bde07dc2eb8537008a1e5401385c3007e1534054922a804f01d42eb80bd004e17bc2df87851fa602e406581cd076e06da01fc0bd0d921b1429b80750bae17bc0fb8699007e170a022c0bd0a6e01d42eb85ef03ee000403486990b861b14364803f8a9a019401f807b036d009e03a8017013a069c0228431004e01fc058818900ea17bc0fb85d70a6e028c48e4045808a02f604e8075002e069a022c0bd00a6011406a8697015d035605e804500a6035434b811881ab17bc28a8f78817b009c03f80b1180602f2058c0750bde05f40b582390baa081c40a40a98d5e1564032407582ee01d4058834f015102ce2ae926a815301fc0588075005a009c0858153015211442f781f701660e4421d89f124d502ce23a85ef044606d40f240a9816201d422883210166336c08282b5036a06e40548391005502ce03a84750162027404c832d0e12021a03ac22500ea0064052809c80eb009c03f8075014200b4085801908c607a203ac02723ae0274058807f00ea0204359810b00324ab401c846303e901d601391d7044a01fc0fb879500ea04ac059816d0226157422f83e11132049203ac44b0f2a0274112802703ee1574085815b003202640a980748163027405880a700ad02c602b809d01621b5404087950666009c0fb855d0216056c67787f30fba18b2058c0270216113404e807f016202045b8879502a607fc3ef8851053e066a058c09d00fe490c0168099064a490c22681ef02a607fc3f687df104a2144058847501320aa42368843078a058c65c81bb07e61062058d1d702c605a400c40a58652026204ec07f004204fc07a8c8d01a232e40ba808702c600b429f809d02ee07bc0d180f901321ab402b409d81ea24dc110813680ff00bc052802f027e009c03f809d02fe068c086409d80fe00bc07a8cb9191a04240ba813f013a0f6c1f0817101aa1a5c1ae847b0d9a476c1298226813b01fc0178c8d021205d423180b1027e02749218098813b07dc0c680d90aba226406b407f805e02c4646810902ea03d465c8463004e04fc043817702c6042c02b83e106460274055815a80f712e432340758b960802013c01f23a210440d581eb03ce011407d828d0a9e0e8c28e82cd0202009c961864d239e09cc8eb923f1a4201d407780e901c603b40b7832907ba110c0b48c7d1cda3a6442782fb078901d60d591cf0862474420881eb03ce011403a85c5029601fc06991d7258648fc690807b0332059c0b884470652080408f8179014e09ec083407ba3a210440d581e7059a03ec08081c3258607ac02291cf086201d42e2814b23ae48fc690810301b602cc0af81a10c220f643ca807b02f1040e961802123a210440d581eb03ce011407d828d0a9e0e8c28e92c31f061d6c8e7843100ea17140a5864d0206111c100879502f21a5c0df4103a3a203ec20881ab03ce0b3408081c3239e116c690811302c205141b28149040609ec0814203889607bc15480a710861fb46704201895619ba088c6eb022105d605b817483f733fc35e8faa828b04fc0ba86d5034d029605280f506a2324449b842d036a06e40e691f706d504fe1128c8d00321b5409f81e10f32248a09fcc8d0032118c3cc835100ae11141908345013207ec0b185ad109e05141f0813f021507ee1a2809901a2323400c835100ae11141f3867302a107e61a88fa883a739340e98dac83eb111c24288510fbe49f40ad41e9888e08f20edc4630d39043e1ee8365021e172c16182c702d1066e04387a3172905660ed81030656064209ec13d033605640cb810683c705fc193819a83c30064195809883b70c9c19880da83af049c07041cf8686007c04c41c58c322fba0bcc79501021e640bc40ff865a0c9407f41218652111c0f780a7024200b20d9c3b502c5047608e806b0dc61bb47a541ad884648e2001c003157d034600180d0834f000c25e41a5800626ca040c003010106860018d0e8337000c5184199800628120c8c00315dd05fe0018a3e82f3000c50c417780062aa20bac003141905c60018b2e82df000c54a416d80062d4a0b3c00316e9058e0018b8282c3000c5c4415f80062cfa0adc003173d05660018b1682a3000c5d1414d80062b2a0a4c003172104f60018af88257000c524412580062d82089c00316b104360018a668217000c534410780062c0a081c003161503fe0018b1a81df000c54d40ed8006) (ReplayFast.packedGroup 6 0x73a059caf7016503362388321092e108c22880ff07a100be190802e8173069c050c0ab0ac100ee0d3808701ae3bfc01481c9039e02e40bb81190126027422585910fda07fc050803b0ab902e604380d71dfe1ddc04c40ab89760d6c0e780f30153035c77f808680c301840e740959bfa02540e7402b9f6e42e442c80b9028240fc01581af003901ee00f807b015202aa03dc07b08e20fe424b8423125d01ee03d8710815700840d387a9006901ee13e838680b30c5c031404f809e13742718f16809f3c242748f0a801300246468009009e4a5c3ed801707ee03d40bb8479010e00be017802d0042125c2288057066601ea027c04f001200842808151002e05dc1ad81cf01ae021c94b80f519a6046445e87df019a0d3c02b404980ae0c8c04c40098012013c280804900fa16740854049809202ac02740098012013c0d480e5009211e40b9825e801300240278501026200740bb8021005e0ff402481f700ae006404c812110a2039c3ca85f10a6e045c10b922a801300240274049810e04fc024404f809e021c09f8049252e009c0278087027e03d403e859702b5013e0698109021e00d201fc3fb1c4100d601a810b02b60354013804e806b1b54018802f02b600b4092803f005e008402c8177006a008c97187df10a200642458795061e165403e4125a4220356017802101aa018c0ad802d02ee1b5497187ed1ede1fc401880050131035600c802100b2018c0108083021501ae06a876d00d5035677b85771c8901ae06a806a8247110c00c404584264a740224119823205da06ec021039e018c06e8ca500ad047e1a7912082273ebc21f410588861b82068c01f01a101be093806e81f3132407c40e3895e07847464073820a00f40bb844700ae018c2f280730bda101404c83ad01ce021c19d884e80e710142f2802f088e026419183ad01ce0aa4043884f10a23dbc40f833b022616c420e80e2807b00f40398105a53a00ba069d29d004101ce0bb8447005a4a7401088a3034e041429b86b3013201cc337899d02b500f60bb811f00c600f401080d1026a031c29c813701a60476016810b0bca0f8c08e403d80c6118c0bb84470246122c42780050079048e0d383210652026415a86cd0481047e0318177088e00bc09a80c70a7204a404c810b0bca1b7c1d6927b010e49a40ad4003800605dc223806302a2078437a411da5f6266a08dc0630c6e054208cc1530125044e04c810b24fe0542054c1b10e2501560548054821f0d6c2af410d827e041e031819302c503ee7f48170813b042c016815b02c605dc225859724f605443f68f6f2376027207ccead1d46133475c40f58976042a020c0fb09c603e2011c0410046021c199809a8083046c011c02300821b540188019065203d2011c02300320cd401840ff84ca03fa00ec01d00f9036e112809880830104043832d01b503fe04380ff06660642081c10309d613746d341039b52139478441018a72008207ece991b32074471d40eb8d7a0a2a022c045006103461ac80d1068a0262068c0b701fa0d4402b80d1020243440bb85390206172c07388510fbe1c5405080ea820303440858101025e02dc085835100ae040c07e817724fa1f7c428834501ce0262080c35100ae040c07e81cf06be463c0438177027e172c0aa806320f604043f640eb812204cc07880eb02ca460a081c15b06ba021c09f8359068a03f40688351064234dc04c80b700c6118c6ec848b109e04067b491a681fb0d7406b40fb9e16132c78740f989ae3c1a07ac0230131011e1a8804680e7174c03940f3802e018a054c5ed015101c623f807081df14fc0c040ed83aa072a02cc10900b103a605b8a1081c711142dc401b8eda1be2007c01b001d036646c9052816302c40e940d7802a021a06ac5770aea3922035ce470af23c4a034c11d00d601a403586dd0dca3c92037c2f900dd011e023826e8163077405840cb8a960f347a640bd9d0a3aec3768ec4816307546c240158daa06343ca86d50029029e8878020814b17940f886bd234e1fbc19388c110521c9a04dc07700ad025e36a80308107025c23f81090daa020a04bc0a5012611842dd884f007b3dbc01e8122812700a40164083800a020a03bc135012e0082030c0dd00c5016e236870d0f2501560ae853705ed00d601a8113088e03b201ac443089603ba018c08700ee042c03091af006a00a401681630212006402a8039088605dc0f7803101320ca40b4884f10a23da441b87df25c6056c1538151078a1d5c232841a806300a4084801900aa05dc0b1845d006a00b468e8057021e056c1538151013600c201ac029005a1a5c20881630212018c0f887db0032015401c844302ee029c04c83471cf61b2c2f2832f02a2015c01a879503b60e1402d86cd0e9e09a40ad8739012500d634b8411006a1e04394873305120f640ec874502b5029e19486ad1cf60d4c02b40a3833a0542030c02100ee0184085407780ee16740a8407780ee0276013806280ff419c0ad4077810e01fc7cc807f010e020c03b8163016e0f8422e91bb1ede213c0518485088e0272051c0b702c646ec3fd87df07c20c8405180570646026434b8407014e02c40a88597078e056c1b1903c8163101c34b92710f061a5c3a3820b0a861c8a053c17724fa17340ad40a3864202dc0b1819307c2084c0e48455049a)) (q (ReplayFast.packedGroup 6 0x4444004400780020084003808d05220224011829900560024228804701a2463c048849f1fd207e408f8771085a3ebc12882e7013a04b409385030a963ffc2b3402b87660022011c009004600a600080a6804700040108023231e0092011c76b000e0a64000802101a2008c01284711ecd009600887a68047001c00080210122042c00280630022021c0008021021a001c14c80910ed60a443b880250052008c00b40298002008406881b2804b001403681c11f920eac945809c8007000c00280630146058a001c01101ae021c00280010042000c05b40238022035c000802101a21484927401b8022035c04380050036018a00ec01101ae021c00280630216041c00dc3d70131005e008808700ae0c9c04c4007800e004e2068008800f0024000802101a20a6c00380110026207495e869f23620004010801101a20f2440e849f0d461a2404387710036005c295813b0a06038408181e300de03f200dc0010042034400883c9231e021c002853908fa04ec2818bf301c2040c2278f6306e2051c0f186e30752198405840178022035c04380050de2227c95880628027000401080d10536001c1728556800f000401080d10536000401080d1010a000401080130022021c00280d10a7204ec09c804d016a038407b80f108fa1b5c003849f089e3d8c3b587710752051c87a85070206010c05d81e2800f000401080d1000e00440438159002e017c08140178022021c000802101a2056473f84d91b15004e32780010042034412d801308f90056068813880231f6c004c0050002008406880b700c600440168123001200c40b180390daa005433187a7021604d402b833108223c12004c00100420024019810b00360004008802d004202dc1f1800500c6048c2f2846301a2007400b82b31f8e026435c8058802f005c0bd801a803b1d8c2f6800500c617942dd884f1ede08640c785a300fd006e0008011005a008405b83e3002e14fc091800500c603440a8811b020a165c3ca815b01de146c08880488013000401080170a7e004401680b7000a018c0bb801b02160f8c0048795003a054407781050e7a012200ec001005a05dc085815307c6008429f80d1007e061c28d805480370004010807b00e1005e0008021016e034404380d70f4e006c01e801680371e9c00880d7010e00040168123000a018c2f28021016e03441d6809901ee0b7400bc05706623a32008c001000a018c2f28021016e004400b808701ae01cc061840500ae122404c40178002008405b8011002e1e540978072802f004400080210a7e034434b87230c621c3a008c001004202dc231800500c6034401881630daa00543d380110216102409a8057066242941f58f04802300c400a800102c6001403185e5004202dc0688107022a02fc92781e104ba1482004c001021600b4002806308c60084068811d23860e2a002c001008a0082000c0010fb6006400080090f2a1b54049812300620ec401485e5000a259c04c400980020024008810b0002018c04180188023005c0008109006a00442088216802f025c000401180021a5c2088109006a1ca44138001103609dc00040098012025a000c0170216069c04080110002124c0e780a921aa018a000c1a701260204008840f00ee008c084800100f6169c03e819f0ece1dac00e91cd00d60e247444001804a069c2078af701260df4040801b03fa004403b802301ae07ac0f3808f000200ac14281b280571dfc2b282cb0082221c03383bb0cea0bfa012c1a70126020420780770046021c3b3876b0a62007411d8cd708e63ec42128025005613dc27a88eb013500ae77c83891e3900960208fc3009d0076049837d1cb234ac345401b8022069c207810902ee00740128469011616a2008c18f034e024c1be80d7010e042401581770022006c1eb810901ae091403e809303de069c03b802f010d006e08480d7048a01f400d80db00c5006e0d380d70132487c39b816280230424049837d034e00ac0bb818f0102035c0088421084a125400d80db0132018c77787ed25c6056a00dc177034e01dc084805300c6348401d807c8023069c0c7840f003600447d3849708e60264031805381ae0f5c043403b83de024c0438213005f00a418380568023069c049837d005e042401581770076073c207802301ae021c0f6814103160144029804b01421a2400882131a4201f40fd80288023069c0e782f30046035c043810900c2004404a40a1839e0bcc03b840f010e1dfc15086290a1e02bc2e28fbb0012037200dc09306fa069c03b80810ed6161c05081cf00760bcc00d8d2b015d0286040876b034e103c03b802301260df48618497008211cc6958cd68077069c06b8087039e3bfc047851100c500ae2298d33005500be2988086805300a40314017802e069a013c1430306014402581ac802f005c0498109004e01f406b8063032e00a60048162802f00a400b81190212009c03e81c9010e035c1098195005e034c050402f80760fdc08484710392005c0bb802f010d028671b80d91c3d00ee084802700fa035c90f8162802f00a4084802700fa072404380d7002e02ac05081a5038200ec71b8333065a04f40f983db243e03ea01dc027002e0284084807d01ae024c0cb814c804f009c03181a700761d8c0e480b9023200a404380d707ee033405980d39dfe) (ReplayFast.packedGroup 5 0x3e0014031800900020084005805d08e6003400380030022035c068802d02c63b8c1b283df04ba491a005c099000a00040318011010e035c8d388bd0fbe00340168009001e000c010918f02ee112c93d800b02b5003e004800f0002008402e802b0006006c0ca8150801f00ac2f280070006072400880d7010e001400080210012069423782191002230c0b191a7249e487c35c913101bd00360038001004203440638f9d085a3d940044007800e004404380010042034400786a30a7201a435c800d002a000c06b8005021a0072007c0130002008429c800d01ee034409b800100420344006800f189e002200ac0070022035c04380010042034402e802500e9003e0008021018a14e406883cb001a03dc00b800f06323fb40338524801f004406b80010042031400b800b0182008c2818505038a14e4006809f01ee000c0e480071f66005432880cb0ade003c26380f8802f003400b800303920004010801900ba0272011c001004214e401140158002008407b80148047001c00880870002008406880bc803b493c031400d802e000407480990022021c02b80030392035c0068177089a00ac00e801b08e20fdc0ca80a50ec6054200bc47f0011000e0048003001b00048c780208007000c08580090002008406890c3088201dc02e847107fa004406b8087000a018c02b80170132179415486bd014a1d3c02d825d0045000e006810b000e000401080d108220244151825d004e000c03b8011010e0014031816302a2005c07580988007000c013c00900020084068800708220244151825d1f4a004406b800500c6058c0a8802d06ca1cea006c10b0012103c000802101a201dc003809100ca17e4011800d054a027c81c8036801b0004010840f000e03440488065001a0a9402880c88047001c000802101a2024412740078046002407a8007005200b2003c02b004e001c12e816307be0d94923402b800a018a014c009000e09e414180010042034424f87710225009e000802101a2009c7b18027000e099400880d7010e000401080d1004a038a013c0090002008432a817708e2001c13286790d2a02b414282830046004406b8087000a0344014876b0056018c016801b0132112c052818f01da015c0cf83d30866009a015c10b0047008c1fe800700560a14000802101a2075c09d8001020100ae000802101a2024429c81388047001c33c800500020084068800900461dc43b58601001a1a540a08079038e3f2c2398fb10846109431a802b00960a0421b402b800e00040108679001a01e47e580d1050a033a011c0010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30532 : (runProg 6 (evenMask 217) (s30532,get4 s30532 0) p30532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h36 h44 h62 h63 h80 h84 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),Z4842,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1451,Z6068,Z1451,Z1451⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7074 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u36 Z148 36),Z3764,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u84 Z1023 84),Z5104,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1617,(R (R Z6310 u16 16) u80 80),Z1617,Z1617⟩,⟨(R u113 Z2615 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4130,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1170,Z5447,Z1170,Z1170⟩,⟨(R u102 Z1968 102),Z6478,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2874,Z7640,Z2874,Z2874⟩⟩,⟨⟨Z505,Z4652,Z505,Z505⟩,⟨Z1310,Z5698,Z1310,Z1310⟩,⟨Z2230,Z6766,Z2230,Z2230⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z772 u80 80),Z4916,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),Z6126,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u84 Z1039 84),Z5174,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1658 u80 80),(R (R Z6346 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2731 u101 101),(R (R Z7444 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z377 u16 16),Z4234,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,Z5514,Z1201,Z1201⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6538,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2890,Z7673,Z2890,Z2890⟩⟩,⟨⟨Z539,(R (R Z4703 u62 62) u126 126),Z539,Z539⟩,⟨Z1352,(R (R Z5848 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u44 Z2255 44),Z6805,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z902,Z4975,Z902,Z902⟩,⟨Z1500,Z6180,Z1500,Z1500⟩,⟨(R u49 Z2529 49),Z7320,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3884,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1095,Z5231,Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z6388,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u63 Z2805 63),(R (R Z7466 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4363 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1231,Z5568,Z1231,Z1231⟩,⟨(R u102 Z2070 102),Z6590,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u124 Z2975 124),Z7804,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z561,Z4754,Z561,Z561⟩,⟨Z1380,Z5982,Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6882,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),Z5042,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1556 29),Z6258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z317,(R (R Z4042 u62 62) u126 126),Z317,Z317⟩,⟨Z1134,(R (R Z5301 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u36 Z1831 36),Z6434,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2849,Z7511,Z2849,Z2849⟩⟩,⟨⟨Z483,(R (R Z4463 u62 62) u126 126),Z483,Z483⟩,⟨Z1251,Z5633,Z1251,Z1251⟩,⟨Z2179,Z6664,Z2179,Z2179⟩,(R u124 Z3034 124)⟩,⟨⟨Z593,Z4801,Z593,Z593⟩,⟨Z1419,Z6024,Z1419,Z1419⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6944 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z718 u80 80),(R (R Z4847 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1455 124),Z6082,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2490 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3793,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1027 84),(R (R Z5113 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1629 u16 16),(R (R Z6318 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2628,(R (R Z7431 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,⟨Z1181,Z5458,Z1181,Z1181⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6496,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2878,Z7644,Z2878,Z2878⟩⟩,⟨⟨Z509,(R (R Z4666 u62 62) u126 126),Z509,Z509⟩,⟨Z1322,Z5733,Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R (R Z6779 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3216 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z830,(R (R Z4935 u62 62) u126 126),Z830,Z830⟩,⟨(R u93 Z1488 93),Z6134,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3850,Z264,Z264⟩,⟨(R u29 Z1044 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6354,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2763 102),(R (R Z7451 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z385,(R (R Z4247 u62 62) u126 126),Z385,Z385⟩,⟨Z1209,Z5521,Z1209,Z1209⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6552,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2921 113),Z7686,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,(R (R Z4716 u62 62) u126 126),Z544,Z544⟩,⟨Z1356,Z5954,Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z6821,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),Z4986,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),Z6194,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),Z7341,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,⟨Z1107,(R (R Z5245 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u36 Z1819 36),Z6400,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u103 Z2819 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z455,Z4396,Z455,Z455⟩,⟨Z1235,(R (R Z5575 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z6606,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z7816,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨Z1386,Z5992,Z1386,Z1386⟩,⟨(R u45 Z2333 45),Z6916,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z969 84),(R (R Z5049 u62 62) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6276,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2586 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z329,Z4070,Z329,Z329⟩,⟨Z1143,Z5420,Z1143,Z1143⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6446,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2855,Z7567,Z2855,Z2855⟩⟩,⟨⟨Z491,(R (R Z4506 u62 62) u126 126),Z491,Z491⟩,⟨(R u29 Z1261 29),Z5639,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2184 u108 108),Z6688,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z615 u108 108),(R (R Z4811 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6030,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6973,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z722,(R (R Z4857 u62 62) u126 126),Z722,Z722⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6098,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u49 Z2495 49),Z7112,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3813,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1031 84),(R (R Z5125 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1639,(R (R Z6330 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u124 Z2665 124),(R (R Z7435 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z359,Z4194,Z359,Z359⟩,⟨Z1191,Z5489,Z1191,Z1191⟩,⟨(R u103 Z2008 103),Z6504,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2882,Z7655,Z2882,Z2882⟩⟩,⟨⟨Z517,(R (R Z4685 u62 62) u126 126),Z517,Z517⟩,⟨Z1329,Z5743,Z1329,Z1329⟩,⟨(R Z2240 u108 108),(R (R Z6784 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z6148,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),Z7264,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z275,Z3861,Z275,Z275⟩,⟨(R u29 Z1057 29),Z5211,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,Z6362,Z1712,Z1712⟩,⟨Z2773,(R (R Z7456 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z400 u80 80),Z4318,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1216,Z5528,Z1216,Z1216⟩,⟨(R u36 Z2049 36),Z6564,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2942,Z7740,Z2942,Z2942⟩⟩,⟨⟨Z548,Z4737,Z548,Z548⟩,⟨Z1360,Z5964,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z6840,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4998,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1528 93),Z6204,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z7369,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z294,Z4006,Z294,Z294⟩,⟨Z1116,Z5261,Z1116,Z1116⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6412,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u103 Z2832 103),(R (R Z7482 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z466,(R (R Z4414 u62 62) u126 126),Z466,Z466⟩,⟨(R u84 Z1239 84),Z5592,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2128 109),Z6616,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 Z3011 63)⟩,⟨⟨Z573,Z4771,Z573,Z573⟩,⟨Z1408,Z6000,Z1408,Z1408⟩,⟨(R u109 Z2359 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R (R Z5071 u62 62) u126 126),Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4080,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1147,Z5427,Z1147,Z1147⟩,⟨(R (R Z1894 u38 38) u39 39),Z6456,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2861,Z7596,Z2861,Z2861⟩⟩,⟨⟨Z497,Z4535,Z497,Z497⟩,⟨(R u93 Z1286 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),Z6706,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4820,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1443 124),Z6048,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7015,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z4894,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1473 29),Z6114,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z7171,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1035 84),Z5141,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1654,(R (R Z6340 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u49 Z2682 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z4210,Z366,Z366⟩,⟨Z1197,(R (R Z5497 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u103 Z2020 103),Z6524,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2886,Z7662,Z2886,Z2886⟩⟩,⟨⟨Z524,Z4694,Z524,Z524⟩,⟨Z1342,Z5839,Z1342,Z1342⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z6789 u16 16) u80 80),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4968,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z6166,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3880,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1077 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1757 102),Z6378,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2787,(R (R Z7462 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4344,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1227 u20 20),Z5538,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6580,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7767,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z556,Z4747,Z556,Z556⟩,⟨Z1370,Z5974,Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z6857,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,Z5008,Z927,Z927⟩,⟨(R u93 Z1534 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z4024,Z305,Z305⟩,⟨Z1121,Z5294,Z1121,Z1121⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6420,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2843,(R (R Z7487 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z476,Z4442,Z476,Z476⟩,⟨(R u84 Z1244 84),Z5603,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u44 Z2152 44),Z6626,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u44 Z580 44),Z4778,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1412,Z6014,Z1412,Z1412⟩,⟨Z2382,(R (R Z6938 u16 16) u80 80),Z2382,Z2382⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1019 84),Z5091,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1591 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z4106,Z340,Z340⟩,⟨Z1158,Z5438,Z1158,Z1158⟩,⟨(R u102 Z1964 102),Z6464,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2868,Z7635,Z2868,Z2868⟩⟩,⟨⟨Z501,(R (R Z4545 u62 62) u126 126),Z501,Z501⟩,⟨(R u93 Z1299 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2199 44),(R (R Z6733 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4827,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1447 84),Z6060,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2469,(R (R Z7068 u16 16) u80 80),Z2469,Z2469⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z695 u16 16),Z4843,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1452 124),Z6070,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2485 u80 80),(R (R Z7077 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u36 Z159 36),Z3765,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1024 84),Z5108,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1624,(R (R Z6312 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u113 Z2616 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4134,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1171,Z5449,Z1171,Z1171⟩,⟨(R u102 Z1969 102),Z6484,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,Z7641,Z2875,Z2875⟩⟩,⟨⟨Z506,Z4656,Z506,Z506⟩,⟨Z1315,(R (R Z5700 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2232,Z6770,Z2232,Z2232⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z773 u80 80),(R (R Z4919 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),Z6128,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3830,Z255,Z255⟩,⟨(R u84 Z1040 84),(R (R Z5176 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6348 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R (R Z7445 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1203,Z5516,Z1203,Z1203⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6540,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2891,Z7674,Z2891,Z2891⟩⟩,⟨⟨Z541,(R (R Z4704 u62 62) u126 126),Z541,Z541⟩,⟨Z1353,(R (R Z5855 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6809,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z904 u20 20),(R (R Z4977 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1501 29),Z6184,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z7323,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1096,(R (R Z5233 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u103 Z1809 103),Z6392,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2810 u39 39),(R (R Z7467 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4370,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1232 84),(R (R Z5570 u62 62) u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u102 Z2072 102),Z6592,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u124 Z2976 124),Z7807,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z562,Z4755,Z562,Z562⟩,⟨Z1381,Z5986,Z1381,Z1381⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z5043,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6260,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2577 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4043 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1139,Z5303,Z1139,Z1139⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6436,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2850,Z7521,Z2850,Z2850⟩⟩,⟨⟨Z486,Z4470,Z486,Z486⟩,⟨Z1254,Z5634,Z1254,Z1254⟩,⟨Z2180,Z6668,Z2180,Z2180⟩,(R u124 Z3035 124)⟩,⟨⟨Z599,Z4802,Z599,Z599⟩,⟨Z1425,Z6025,Z1425,Z1425⟩,⟨(R u45 Z2395 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z4852,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u84 Z1456 84),Z6084,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2491 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3794,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1028 84),Z5116,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1630 u16 16),(R (R Z6320 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7432 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z354,Z4174,Z354,Z354⟩,⟨Z1183,Z5459,Z1183,Z1183⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6498,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2879,Z7646,Z2879,Z2879⟩⟩,⟨⟨Z510,(R (R Z4667 u62 62) u126 126),Z510,Z510⟩,⟨Z1323,Z5734,Z1323,Z1323⟩,⟨(R Z2237 u108 108),(R (R Z6781 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4952,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z6138,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨(R u29 Z1050 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6356,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,(R (R Z7452 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z386,Z4314,Z386,Z386⟩,⟨Z1210,Z5525,Z1210,Z1210⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7687,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,Z4733,Z545,Z545⟩,⟨Z1357,Z5956,Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z6828,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z4987,Z908,Z908⟩,⟨(R u29 Z1506 29),Z6198,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),Z7342,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3994,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6402,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2820,(R (R Z7478 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨Z1236,Z5577,Z1236,Z1236⟩,⟨(R u109 Z2116 109),Z6608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,Z7833,Z2992,Z2992⟩⟩,⟨⟨Z567,(R (R Z4766 u62 62) u126 126),Z567,Z567⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨(R u45 Z2336 45),Z6931,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),(R (R Z5052 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1567 29),Z6290,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4074,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1144,Z5424,Z1144,Z1144⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6448,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2856,Z7576,Z2856,Z2856⟩⟩,⟨⟨Z492,(R (R Z4507 u62 62) u126 126),Z492,Z492⟩,⟨(R u29 Z1266 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2185 u108 108),Z6692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4814,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1440,(R (R Z6042 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u109 Z2412 109),Z6981,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,Z4885,Z724,Z724⟩,⟨(R u29 Z1468 29),Z6100,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2496 49),Z7127,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3818,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1032 84),Z5131,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1641,(R (R Z6334 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u84 Z2667 84),(R (R Z7436 u16 16) u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z360,Z4198,Z360,Z360⟩,⟨Z1193,Z5490,Z1193,Z1193⟩,⟨(R u103 Z2009 103),Z6512,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2883,Z7658,Z2883,Z2883⟩⟩,⟨⟨Z518,(R (R Z4686 u62 62) u126 126),Z518,Z518⟩,⟨Z1330,(R (R Z5745 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u44 Z2243 44),(R (R Z6785 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4962,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z6150,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),Z7271,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨Z1065,Z5215,Z1065,Z1065⟩,⟨(R Z1737 u38 38),Z6364,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2776 102),(R (R Z7458 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z401 u80 80),Z4322,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1217,(R (R Z5530 u62 62) u126 126),Z1217,Z1217⟩,⟨Z2050,Z6570,Z2050,Z2050⟩,⟨Z2946,Z7742,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4738,Z550,Z550⟩,⟨Z1362,Z5968,Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),(R (R Z5000 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1529 93),Z6210,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),Z7376,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z4007,Z300,Z300⟩,⟨Z1117,Z5263,Z1117,Z1117⟩,⟨(R u36 Z1824 36),Z6414,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2835 u127 127),(R (R Z7484 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z471,(R (R Z4415 u62 62) u126 126),Z471,Z471⟩,⟨(R u84 Z1240 84),Z5593,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,(R u63 Z3012 63)⟩,⟨⟨(R u44 Z574 44),Z4772,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1409,Z6006,Z1409,Z1409⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,Z5088,Z988,Z988⟩,⟨(R u93 Z1581 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,⟨Z1148,(R (R Z5429 u62 62) u126 126),Z1148,Z1148⟩,⟨(R u102 Z1961 102),Z6458,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2864,Z7604,Z2864,Z2864⟩⟩,⟨⟨Z498,Z4536,Z498,Z498⟩,⟨(R u93 Z1287 93),Z5657,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,(R u124 Z3091 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4822,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),Z6050,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2435,Z7030,Z2435,Z2435⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R (R Z4896 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1474 29),Z6116,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3824,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1036 84),Z5143,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1655 u80 80),(R (R Z6342 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2693 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z369,Z4211,Z369,Z369⟩,⟨Z1198,Z5499,Z1198,Z1198⟩,⟨(R u103 Z2021 103),Z6528,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2887,Z7663,Z2887,Z2887⟩⟩,⟨⟨Z525,Z4696,Z525,Z525⟩,⟨Z1343,(R (R Z5841 u62 62) u126 126),Z1343,Z1343⟩,⟨(R u44 Z2249 44),(R (R Z6790 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,Z4972,Z883,Z883⟩,⟨(R u93 Z1497 93),Z6168,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3881,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1762 u100 100),Z6380,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2789 63),(R (R Z7463 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z405 u80 80),Z4350,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1228 84),(R (R Z5540 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2064 103),Z6584,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2970 u60 60),Z7775,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4749 u62 62) u126 126),Z557,Z557⟩,⟨Z1374,Z5976,Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z6862,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R (R Z5010 u62 62) u126 126),Z934,Z934⟩,⟨Z1553,Z6240,Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z306,Z4027,Z306,Z306⟩,⟨Z1125,(R (R Z5296 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u36 Z1828 36),Z6426,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2844,(R (R Z7488 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨(R u84 Z1245 84),Z5604,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2156,Z6628,Z2156,Z2156⟩,(R u124 Z3028 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z4782 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1413,Z6016,Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),Z5095,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1593 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4108,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1161,Z5439,Z1161,Z1161⟩,⟨(R u102 Z1965 102),Z6470,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2869,Z7637,Z2869,Z2869⟩⟩,⟨⟨Z502,(R (R Z4546 u62 62) u126 126),Z502,Z502⟩,⟨Z1304,Z5693,Z1304,Z1304⟩,⟨Z2205,Z6747,Z2205,Z2205⟩,(R u124 Z3100 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4831,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6062,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2475,(R (R Z7069 u16 16) u80 80),Z2475,Z2475⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z696,Z4844,Z696,Z696⟩,⟨(R u84 Z1453 84),Z6072,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7078 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z162 u20 20),Z3767,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),Z5109,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1627 u16 16),(R (R Z6314 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2617 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4138,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1172,(R (R Z5452 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u102 Z1970 102),Z6490,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2876,Z7642,Z2876,Z2876⟩⟩,⟨⟨Z507,Z4660,Z507,Z507⟩,⟨Z1316,(R (R Z5703 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2234,Z6771,Z2234,Z2234⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z774 u80 80),Z4931,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),Z6130,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z259,Z3843,Z259,Z259⟩,⟨(R u84 Z1041 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6350,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2756 u62 62),(R (R Z7447 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4238,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1204,Z5517,Z1204,Z1204⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6546,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2892,Z7678,Z2892,Z2892⟩⟩,⟨⟨Z542,(R (R Z4714 u62 62) u126 126),Z542,Z542⟩,⟨Z1354,(R (R Z5858 u62 62) u126 126),Z1354,Z1354⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6817,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z4984,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1502 29),Z6186,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z7332,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3886,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1098,Z5240,Z1098,Z1098⟩,⟨(R u103 Z1810 103),Z6396,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u103 Z2816 103),(R (R Z7474 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1233 84),Z5572,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2083,Z6596,Z2083,Z2083⟩,⟨(R u124 Z2986 124),Z7808,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z563,Z4756,Z563,Z563⟩,⟨Z1382,Z5988,Z1382,Z1382⟩,⟨Z2329,Z6900,Z2329,Z2329⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z967 84),(R (R Z5045 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),Z6262,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4050,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1140,(R (R Z5305 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6440,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2852,Z7530,Z2852,Z2852⟩⟩,⟨⟨Z488,Z4494,Z488,Z488⟩,⟨(R u29 Z1255 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6676,Z2182,Z2182⟩,(R Z3051 u127 127)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4806,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6026,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6958,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4854,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6088,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u49 Z2492 49),Z7094,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3797,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1029 84),Z5120,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1631 u16 16),(R (R Z6326 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u124 Z2659 124),(R (R Z7433 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z356,(R (R Z4182 u62 62) u126 126),Z356,Z356⟩,⟨Z1184,Z5460,Z1184,Z1184⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6500,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2880,Z7651,Z2880,Z2880⟩⟩,⟨⟨Z511,Z4676,Z511,Z511⟩,⟨Z1327,(R (R Z5736 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R (R Z6782 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4953,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),Z6140,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3855,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1051 29),Z5208,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2770 102),(R (R Z7453 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z392,Z4315,Z392,Z392⟩,⟨Z1211,Z5526,Z1211,Z1211⟩,⟨(R u36 Z2047 36),Z6556,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2933 113),Z7696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,Z4734,Z546,Z546⟩,⟨Z1358,Z5958,Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z6831,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R (R Z4989 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1508 29),Z6200,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),Z7345,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4002,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1111,Z5254,Z1111,Z1111⟩,⟨(R u36 Z1821 36),Z6408,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u103 Z2823 103),(R (R Z7480 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨Z1237,(R (R Z5579 u62 62) u126 126),Z1237,Z1237⟩,⟨(R u109 Z2121 109),Z6612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z568,Z4769,Z568,Z568⟩,⟨Z1406,Z5996,Z1406,Z1406⟩,⟨(R u109 Z2356 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),Z5066,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6292,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2589 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z331,Z4078,Z331,Z331⟩,⟨Z1145,Z5425,Z1145,Z1145⟩,⟨(R u36 Z1837 36),Z6452,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2859,Z7577,Z2859,Z2859⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨(R u29 Z1267 29),Z5643,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2186 u108 108),Z6696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3085 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4815,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u84 Z1441 84),(R (R Z6044 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6991,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z745 u16 16),(R (R Z4887 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2499 49),Z7136,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z194,Z3820,Z194,Z194⟩,⟨(R u84 Z1033 84),Z5133,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1647,(R (R Z6336 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7438 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z363,Z4202,Z363,Z363⟩,⟨Z1195,(R (R Z5492 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 Z2010 103),Z6516,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2884,Z7659,Z2884,Z2884⟩⟩,⟨⟨Z519,(R (R Z4687 u62 62) u126 126),Z519,Z519⟩,⟨Z1335,(R (R Z5748 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6787 u16 16) u80 80),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4964 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z6154,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,Z7291,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z277 102),Z3868,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1070 93),Z5216,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1755 102),Z6366,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2779 102),(R (R Z7459 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z402,Z4326,Z402,Z402⟩,⟨Z1221,Z5536,Z1221,Z1221⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6572,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7747,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z551,Z4744,Z551,Z551⟩,⟨Z1368,(R (R Z5970 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z6847,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),Z5005,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1531 93),Z6224,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z7396,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z4008,Z302,Z302⟩,⟨Z1118,Z5264,Z1118,Z1118⟩,⟨(R u36 Z1825 36),Z6416,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2840,(R (R Z7485 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨Z1242,Z5594,Z1242,Z1242⟩,⟨(R u44 Z2150 44),Z6620,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3017 63)⟩,⟨⟨(R u44 Z575 44),Z4773,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1410,Z6008,Z1410,Z1410⟩,⟨(R u109 Z2362 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1016 84),Z5089,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1582 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4102,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1154,Z5432,Z1154,Z1154⟩,⟨(R u102 Z1962 102),Z6460,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2865,Z7611,Z2865,Z2865⟩⟩,⟨⟨Z499,Z4538,Z499,Z499⟩,⟨(R u93 Z1292 93),Z5658,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2197 44),(R (R Z6716 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4824 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z6052,Z1445,Z1445⟩,⟨(R u44 Z2452 44),Z7035,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z750,(R (R Z4899 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1477 29),Z6118,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1037 84),(R (R Z5146 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1656 u80 80),(R (R Z6344 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2708 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z372,Z4228,Z372,Z372⟩,⟨Z1199,(R (R Z5501 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u103 Z2022 103),Z6534,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2888,Z7664,Z2888,Z2888⟩⟩,⟨⟨Z531,(R (R Z4701 u62 62) u126 126),Z531,Z531⟩,⟨Z1350,Z5843,Z1350,Z1350⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z6791 u16 16) u80 80),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z900,Z4973,Z900,Z900⟩,⟨(R u93 Z1498 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,⟨(R u93 Z1083 93),Z5228,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R u63 Z2796 63),(R (R Z7464 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1229,Z5566,Z1229,Z1229⟩,⟨(R u103 Z2065 103),Z6586,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2971 u62 62),Z7795,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z559,Z4751,Z559,Z559⟩,⟨Z1375,Z5978,Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z6877,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5038,Z936,Z936⟩,⟨(R u29 Z1554 29),Z6252,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2574,(R (R Z7402 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z308,Z4034,Z308,Z308⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6428,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2846,Z7501,Z2846,Z2846⟩⟩,⟨⟨Z479,Z4454,Z479,Z479⟩,⟨(R u84 Z1246 84),(R (R Z5606 u62 62) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2170,Z6656,Z2170,Z2170⟩,(R u124 Z3029 124)⟩,⟨⟨(R u44 Z585 44),Z4799,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1414,Z6018,Z1414,Z1414⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z5097,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1604 u127 127),(R (R Z6305 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2613 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4114 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1167,(R (R Z5441 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u102 Z1966 102),Z6472,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2871,Z7638,Z2871,Z2871⟩⟩,⟨⟨Z503,(R (R Z4547 u62 62) u126 126),Z503,Z503⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨Z2215,(R (R Z6749 u16 16) u80 80),Z2215,Z2215⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z671,Z4834,Z671,Z671⟩,⟨(R u124 Z1449 124),Z6064,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2482 u108 108),(R (R Z7070 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z714,Z4845,Z714,Z714⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6080,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7079 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z172,Z3773,Z172,Z172⟩,⟨(R u84 Z1026 84),Z5110,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1628,(R (R Z6316 u16 16) u80 80),Z1628,Z1628⟩,⟨Z2626,(R (R Z7430 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z347,Z4142,Z347,Z347⟩,⟨Z1173,Z5457,Z1173,Z1173⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6494,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2877,Z7643,Z2877,Z2877⟩⟩,⟨⟨Z508,(R (R Z4665 u62 62) u126 126),Z508,Z508⟩,⟨Z1321,Z5732,Z1321,Z1321⟩,⟨Z2235,Z6778,Z2235,Z2235⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z776,Z4932,Z776,Z776⟩,⟨(R u93 Z1487 93),Z6132,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1042,Z5183,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6352,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2757 u38 38),(R (R Z7450 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z380,(R (R Z4246 u62 62) u126 126),Z380,Z380⟩,⟨Z1205,(R (R Z5519 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6548,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u49 Z2895 49),Z7684,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,(R (R Z4715 u62 62) u126 126),Z543,Z543⟩,⟨Z1355,(R (R Z5864 u62 62) u126 126),Z1355,Z1355⟩,⟨(R (R u44 Z2265 44) u60 60),Z6819,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z906 u20 20),Z4985,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1503 29),Z6192,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),Z7334,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z3967 u62 62) u126 126),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1101,Z5242,Z1101,Z1101⟩,⟨(R Z1815 u100 100),Z6398,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2817,(R (R Z7476 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1234 84),Z5573,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2110 109),Z6600,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z7814,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z564,Z4761,Z564,Z564⟩,⟨Z1383,Z5990,Z1383,Z1383⟩,⟨(R u45 Z2330 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),Z5047,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1565 29),Z6272,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z4062,Z328,Z328⟩,⟨Z1142,(R (R Z5308 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u36 Z1834 36),Z6444,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2853,Z7538,Z2853,Z2853⟩⟩,⟨⟨Z489,Z4499,Z489,Z489⟩,⟨(R u29 Z1260 29),Z5638,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2183 u108 108),Z6680,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4809,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6028,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2409 109),Z6970,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4855,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1458 124),Z6096,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2494 49),Z7109,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3800,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1030 84),Z5122,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1632 u16 16),(R (R Z6328 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z357,(R (R Z4183 u62 62) u126 126),Z357,Z357⟩,⟨Z1186,(R (R Z5462 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6502,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2881,Z7654,Z2881,Z2881⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨Z1328,(R (R Z5741 u62 62) u126 126),Z1328,Z1328⟩,⟨(R Z2239 u108 108),(R (R Z6783 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4955,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z6146,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),Z7251,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3857,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u29 Z1056 29),Z5210,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6360,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2772 102),(R (R Z7455 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z398,Z4316,Z398,Z398⟩,⟨Z1215,Z5527,Z1215,Z1215⟩,⟨(R u36 Z2048 36),Z6560,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2934 113),Z7722,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z547,Z4736,Z547,Z547⟩,⟨Z1359,Z5962,Z1359,Z1359⟩,⟨(R (R u45 Z2312 45) u61 61),Z6838,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4997,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1527 93),Z6202,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z7361,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4003,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1114,(R (R Z5256 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u36 Z1822 36),Z6410,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u103 Z2829 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z465,Z4406,Z465,Z465⟩,⟨(R u84 Z1238 84),(R (R Z5582 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2122 109),Z6614,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R u44 Z569 44),Z4770,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1407,Z5998,Z1407,Z1407⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,Z5068,Z979,Z979⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6294 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2590 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z332,Z4079,Z332,Z332⟩,⟨Z1146,Z5426,Z1146,Z1146⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6454,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2860,Z7587,Z2860,Z2860⟩⟩,⟨⟨Z496,Z4531,Z496,Z496⟩,⟨(R u93 Z1281 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z6700,Z2187,Z2187⟩,(R u124 Z3087 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4819,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,Z6046,Z1442,Z1442⟩,⟨(R u109 Z2421 109),Z7008,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R Z4892 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),Z7151,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3821,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1034 84),(R (R Z5136 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1653 u80 80),(R (R Z6338 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z7439 u16 16) u80 80),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z365,Z4206,Z365,Z365⟩,⟨Z1196,Z5494,Z1196,Z1196⟩,⟨(R u103 Z2013 103),Z6520,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2885,Z7661,Z2885,Z2885⟩⟩,⟨⟨Z522,(R (R Z4688 u62 62) u126 126),Z522,Z522⟩,⟨Z1341,Z5838,Z1341,Z1341⟩,⟨(R u44 Z2246 44),(R (R Z6788 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4967,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z6156,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨(R u93 Z1076 93),Z5218,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1756 102),Z6368,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2782 u126 126),(R (R Z7460 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4328,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1224 u20 20),Z5537,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6578,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7756,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z555,Z4745,Z555,Z555⟩,⟨Z1369,(R (R Z5972 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u109 Z2317 109),Z6855,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨(R u93 Z1532 93),Z6230,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z303,Z4022,Z303,Z303⟩,⟨Z1119,(R (R Z5266 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6418,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2841,(R (R Z7486 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1243,Z5601,Z1243,Z1243⟩,⟨(R u44 Z2151 44),Z6624,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3018 63)⟩,⟨⟨Z579,Z4777,Z579,Z579⟩,⟨Z1411,Z6012,Z1411,Z1411⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1018 84),Z5090,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1590 93),(R (R Z6301 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4103,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1155,Z5436,Z1155,Z1155⟩,⟨(R u102 Z1963 102),Z6462,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2867,Z7634,Z2867,Z2867⟩⟩,⟨⟨Z500,Z4540,Z500,Z500⟩,⟨(R u93 Z1293 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2198 44),Z6730,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4826,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1446 124),Z6054,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2459 u16 16),Z7067,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z4907,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6122,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2510 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3826,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u84 Z1038 84),Z5172,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1657 u80 80),(R (R Z6345 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2714 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4230,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1200,(R (R Z5504 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 Z2023 103),Z6536,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2889,Z7666,Z2889,Z2889⟩⟩,⟨⟨Z536,(R (R Z4702 u62 62) u126 126),Z536,Z536⟩,⟨Z1351,(R (R Z5845 u62 62) u126 126),Z1351,Z1351⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z6792 u16 16) u80 80),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z901,Z4974,Z901,Z901⟩,⟨(R u93 Z1499 93),Z6178,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2527 49),Z7319,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z6384,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u63 Z2802 63),(R (R Z7465 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4362 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1230,Z5567,Z1230,Z1230⟩,⟨(R u103 Z2066 103),Z6588,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7803,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z560,Z4753,Z560,Z560⟩,⟨Z1376,Z5980,Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z6880,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u20 20),(R (R Z5040 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1555 29),Z6256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R (R Z7403 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z314,Z4035,Z314,Z314⟩,⟨Z1133,Z5299,Z1133,Z1133⟩,⟨(R u36 Z1830 36),Z6432,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2847,Z7503,Z2847,Z2847⟩⟩,⟨⟨Z481,(R (R Z4462 u62 62) u126 126),Z481,Z481⟩,⟨Z1247,Z5632,Z1247,Z1247⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z586 u16 16),Z4800,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1416,Z6020,Z1416,Z1416⟩,⟨(R u45 Z2386 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3397⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u84 Z1022 84),(R (R Z5100 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,(R (R Z6308 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,(R (R Z4115 u62 62) u126 126),Z343,Z343⟩,⟨Z1169,Z5443,Z1169,Z1169⟩,⟨(R u102 Z1967 102),Z6474,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2872,Z7639,Z2872,Z2872⟩⟩,⟨⟨Z504,(R (R Z4548 u62 62) u126 126),Z504,Z504⟩,⟨Z1309,(R (R Z5696 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2229,Z6763,Z2229,Z2229⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z692 u16 16),(R (R Z4836 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u84 Z1450 84),Z6066,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7071 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30532 ok30532)
