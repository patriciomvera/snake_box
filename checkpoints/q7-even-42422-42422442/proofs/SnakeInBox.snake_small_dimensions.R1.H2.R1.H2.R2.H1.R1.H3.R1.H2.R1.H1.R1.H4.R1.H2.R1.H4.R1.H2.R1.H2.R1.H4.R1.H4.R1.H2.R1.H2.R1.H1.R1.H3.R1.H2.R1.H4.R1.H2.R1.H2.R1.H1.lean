import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s26098 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212047613968) (lf 9076843027138708570180) (lf 90117)) (node (lf 15772016811) (lf 7084369466302363254814) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 1130533257969762312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485231) (lf 8781478916191355863048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4899086345) (lf 12886237248) (lf 4899086345) (lf 4899086345)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 1130533258775068692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783927) (lf 1062926486464200716) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731940489) (lf 7527046280379342618640) (lf 9731940489) (lf 9731940489)) (node (lf 1564861) (lf 139650057355316) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 936849887965347896) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 9076861015148939018260) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552459926) (lf 918833285130780700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 117661435084876) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 138004682244206) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 8707800041680603316260) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 109964249595932) (lf 1044949471350030416) (lf 1335435)) (node (lf 15906218125) (lf 8855355976573503766558) (lf 15906218125) (lf 15906218125)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 891787501600555016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 1135019269370642508) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255881) (lf 1130531059885998102) (lf 15101255881) (lf 15101255881)) (node (lf 135256306679992) (lf 747675612059320334) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5704687637) (lf 9298023783451228373008) (lf 5704687637) (lf 5704687637)) (node (lf 1548349) (lf 9298077847537477845046) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1044942876092203076) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 828744803398647830) (lf 3162407) (lf 3162407))) (node (node (lf 6509797393) (lf 1008911876090232860) (lf 6509797393) (lf 6509797393)) (node (lf 98531217821732469624815622) (lf 139652204838996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 6124958618387998687240) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3514795) (lf 8707691956389057855526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 864780749256523806) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 7527055302971760164908) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724066449) (lf 698139315632504846) (lf 114912724066449) (lf 114912724066449)) (node (lf 1085498367919587536) (lf 9076897037348888281096) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 918828891447050372) (lf 1080987066810892384) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 8265060175009817395246) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 6789140490831622602772) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 118208171532435) (lf 9298167898639304491024) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 9371864829330008408128) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1130534361642156102) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1044917585512824854) (lf 3359031) (lf 3359031))) (node (node (lf 6778363941) (lf 15033171996) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 9372081013107238862932) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 6789077433839769534472) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309935) (lf 1062940780115361830) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4764917767) (lf 1080971124496269356) (lf 4764917767) (lf 4764917767)) (node (lf 131954281660560) (lf 100067101294636) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309182611) (lf 1071941932995690510) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 9076536751577721241612) (lf 16980549875) (lf 16980549875))) (node (node (lf 783713206178758790) (lf 864770297587531792) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825655861) (lf 9372026949020989390894) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 936839992360697894) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 9002839851673342902292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 466965) (lf 918828887084204060) (lf 466965) (lf 466965)) (node (lf 17114325175) (lf 112163608428616) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 8707691955289546227748) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981061849222) (lf 1144046255204073500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 698140414741495816) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 9002749773083725561864) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3187075) (lf 9076861034940148318264) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 878307490117713936) (lf 8781587036667273412678) (lf 548875)) (node (lf 59926403915789) (lf 8855256897381701435422) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 1130537656016338952) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 7674728314962298044424) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 110510650499205) (lf 1080969474624847936) (lf 110510650499205) (lf 110510650499205)) (node (lf 93089501971846011145191444) (lf 7896161321232462676012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134471) (lf 1130538756333289492) (lf 14430134471) (lf 14430134471)) (node (lf 140204310192311) (lf 6789140487533087719438) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 936828446616682632) (lf 95667175669776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056381) (lf 9371909858729212428340) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450695248) (lf 1062950677531951160) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178765) (lf 6789140491931134230550) (lf 3178765) (lf 3178765))) (node (node (lf 2080612369) (lf 1135006070465789980) (lf 2080612369) (lf 2080612369)) (node (lf 97926681115943860034904130) (lf 139651667968076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 936838891037130788) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 1597468) (lf 1071971069114302544) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 123155906297886) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 1130512367516958732) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132323242064) (lf 9002947931467330224136) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 42334217805837) (lf 15033720928) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 100067235512366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843413) (lf 1130534358420930582) (lf 1843413) (lf 1843413)) (node (lf 2072827) (lf 8781695092272004923406) (lf 2072827) (lf 2072827))) (node (node (lf 116558232961156) (lf 8265042144118633463824) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 8707745990788493377558) (lf 3457321) (lf 3457321))) (node (node (lf 794689) (lf 918844280247222300) (lf 794689) (lf 794689)) (node (lf 1035937878814244998) (lf 139652339056726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 6051198663690790535176) (lf 15906726059) (lf 15906726059)) (node (lf 3309923) (lf 7674728331454972461094) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221666949) (lf 10603749406) (lf 13221666949) (lf 13221666949)) (node (lf 11745468561) (lf 8855220876281263800364) (lf 11745468561) (lf 11745468561)) (node (lf 132506252353737) (lf 1130494775464869902) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880275) (lf 6051198665889813790732) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 1135039058432458864) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107859607) (lf 117659421818926) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1071946878649925659) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087))) (node (node (lf 819742003734659206) (lf 810734797835190300) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 131954281152576) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1044949473161969744) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 6789149506826970382372) (lf 3506487) (lf 3506487))) (node (node (lf 1026919682631049378) (lf 963886874261880860) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147973) (lf 9372081014206750490710) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 8559964864919107715080) (lf 139104396091627) (lf 139104396091627)) (node (lf 3482023) (lf 8560172056890246201400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 1008901984982138926) (lf 11208302727) (lf 11208302727)) (node (lf 3691405331) (lf 7896071249239915102252) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879364) (lf 137998239793166) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 8707610877302113878028) (lf 16443416757) (lf 16443416757))) (node (node (lf 44531361898509) (lf 954842291477118992) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 1062940781927301158) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743073) (lf 8560172037099036901396) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 237595) (lf 1080958476085461020) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 7305793448880598712356) (lf 3293509) (lf 3293509))) (node (node (lf 7046750245) (lf 7895981169550786134046) (lf 7046750245) (lf 7046750245)) (node (lf 15638012041) (lf 1130494775062216712) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007367613317292) (lf 7305658325498614562824) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 8781695123058330501190) (lf 1204357)) (node (lf 11068532865973856010252) (lf 105563719991326) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323533) (lf 137997837139976) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 9076680864566774104072) (lf 1974385) (lf 1974385))) (node (node (lf 109960357789828) (lf 13423370312) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 9371909854331165917228) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650887) (lf 747682760361295894) (lf 16577650887) (lf 16577650887)) (node (lf 16577896633) (lf 8560027918612425900046) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161191059) (lf 7822230214356251344912) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 9298239976024551850036) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 1130537659237564472) (lf 843877) (lf 843877)) (node (lf 3211535) (lf 8560027923010472411158) (lf 3211535) (lf 3211535))) (node (node (lf 532511) (lf 12214255644) (lf 532511) (lf 532511)) (node (lf 8412670172896167502018) (lf 8855446073854818779212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258185) (lf 7231754255613330292744) (lf 7047258185) (lf 7047258185)) (node (lf 3359067) (lf 9076843009546522525732) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 138549404860444) (lf 1071984263253835880) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 8265096195010743402526) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 1130531059214909452) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194349) (lf 8781695088973470040072) (lf 16175194349) (lf 16175194349))) (node (node (lf 95117487743109) (lf 16912769148) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508503) (lf 9371765740242601426990) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 137998776664086) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 6789077440436839301140) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 8265060158517142978576) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 8855446061760190873654) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 138001863671876) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 8781541974282720559126) (lf 3457325) (lf 3457325))) (node (node (lf 352291) (lf 13690830876) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 138554572243056) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7305577260705321746440) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 8781587019075087368230) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1006706695) (lf 1080971123556745246) (lf 1006706695) (lf 1006706695)) (node (lf 16174669969) (lf 7527082324569524437036) (lf 16174669969) (lf 16174669969)) (node (lf 1008921229187940496) (lf 891797947900542990) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329415253) (lf 6125057699778824273932) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9961448981879765196806) (lf 1144052854756982908) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135801968320663) (lf 8855392014166615818286) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 90170356400164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747966) (lf 7674593213570546450452) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 963870386419851398) (lf 954849988058529820) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341871) (lf 9371900858127027437632) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 1071971070926241872) (lf 16443580645) (lf 16443580645)) (node (lf 3440955) (lf 8560036937906308562980) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 1144030862041055260) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9372081028500401651824) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091621) (lf 675614719486377992) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277173) (lf 8781541992974418231352) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355835527) (lf 819754099167117364) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 7527172396562072010796) (lf 12282388627) (lf 12282388627)) (node (lf 16443416787) (lf 882790749048438804) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 8560226075896518934540) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140957193) (lf 1143993478645252112) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 7822338320538517733428) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 1098969578946330662) (lf 8523620447) (lf 8523620447)) (node (lf 70926889525313) (lf 8781541973183208931348) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1269899) (lf 11677319196) (lf 1269899) (lf 1269899)) (node (lf 12953559225) (lf 8855392028460266979400) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 8781532974780047196196) (lf 3260743) (lf 3260743))) (node (node (lf 3825508361) (lf 9371720695450234617886) (lf 3825508361) (lf 3825508361)) (node (lf 1053954476615417994) (lf 1130511267736879112) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574767) (lf 8781397851398063046664) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 891820486949388356) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 89620801110044) (lf 1107994368575193158) (lf 1204359)) (node (lf 12684992677) (lf 109961766567966) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132676) (lf 698140415009931276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202601) (lf 8707754990291166740488) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9597722763) (lf 13691805772) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 9372026947921477763116) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1130511268676403222) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007273) (lf 9076536752677232869390) (lf 2007273) (lf 2007273))) (node (node (lf 1220629) (lf 100065222246416) (lf 1220629) (lf 1220629)) (node (lf 1400987) (lf 109963377180726) (lf 1400987) (lf 1400987)) (node (lf 942187) (lf 138001058365496) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 7305739397988488773654) (lf 3440925) (lf 3440925))) (node (node (lf 237585) (lf 1144014369366392860) (lf 237585) (lf 237585)) (node (lf 8412670172895966150788) (lf 9372081008709192351820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404873) (lf 8707493781512778776584) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375457) (lf 1062939680603734052) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 783715955963707422) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 9371954882630858309662) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078755344) (lf 1130534357749841932) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057856721) (lf 8781713103371979554824) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774698310208405636) (lf 963886879429279828) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 9371810776238875213870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672121417788) (lf 8707538824106122330132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 131951059927056) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 8855337980866691924032) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 936831194455736342) (lf 3457327) (lf 3457327))) (node (node (lf 1400995) (lf 1135019264605519900) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 9371909876321398472788) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722466349) (lf 8781316786604770230280) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260781) (lf 9076843010646034153510) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1543626759) (lf 918841537910636588) (lf 1543626759) (lf 1543626759)) (node (lf 16174817425) (lf 8855247897879028072492) (lf 16174817425) (lf 16174817425)) (node (lf 8855446076609772716176) (lf 1044920335231418382) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13724936101522781798452) (lf 7674584201973245181964) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 96217938911371) (lf 774698303697944592) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076626847213796245654) (lf 9371909855430677545006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 7674674278363839266836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 188425) (lf 1134993975837704220) (lf 188425) (lf 188425)) (node (lf 12953575583) (lf 9371954901322555981888) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 1130538760359821392) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 1080987063388209180) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 698136016694919176) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590605) (lf 7674584199774221926408) (lf 139104127590605) (lf 139104127590605)) (node (lf 3252619) (lf 8707908139066776682552) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 1144013272338382900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1130517865612050452) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 936825696897597452) (lf 17114783987) (lf 17114783987))) (node (node (lf 9731956877) (lf 8264852992934283558928) (lf 9731956877) (lf 9731956877)) (node (lf 516147) (lf 116560312827956) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 882806692436803640) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 8781587009179482718228) (lf 3195139) (lf 3195139))) (node (node (lf 2080563215) (lf 1135002771930857500) (lf 2080563215) (lf 2080563215)) (node (lf 614467) (lf 9298167929425630068808) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1130538762238869612) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 8707755005684329529380) (lf 3490125) (lf 3490125))) (node (node (lf 1333122668064718884) (lf 9297942726354516951070) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 7305739390291907379208) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473791) (lf 9076734940747651481668) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 878288798419763216) (lf 9076861041537218084932) (lf 286725)) (node (lf 15771984011) (lf 7379517371482252951582) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114897932) (lf 1071941932593037320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 9002839845076273135624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4899086345) (lf 12885450816) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864357) (lf 131952938975276) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 1071938082556829716) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781943) (lf 6051198666989325418510) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 94567664025616) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548467) (lf 9298113875234985246772) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 1130517868027969592) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 1062930884510711828) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459918) (lf 12080021532) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 8781587017975575740452) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 112163272884252) (lf 8781713142954398154832) (lf 1597579)) (node (lf 130303739076749) (lf 9298077834343338311710) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 828747552983023628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084186193) (lf 8560226073697495678984) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 24740957921293) (lf 14227767363) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759956) (lf 9297969756748374245422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843415) (lf 1062934734277804054) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 8707800029585975410702) (lf 2056315) (lf 2056315))) (node (node (lf 46732801187861) (lf 9371810759746200797200) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7305793441184017317910) (lf 3211559) (lf 3211559))) (node (node (lf 6510092317) (lf 1080969471201902620) (lf 6510092317) (lf 6510092317)) (node (lf 12027736550504384708614) (lf 123159664394326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 8559928836122088685576) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 8781478932684030279718) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11074117765) (lf 878307491057238046) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 698140415144149006) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 1107960283714732040) (lf 7986913395) (lf 7986913395))) (node (node (lf 918828891648401540) (lf 1080987068958376032) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669491) (lf 9298077843139431333934) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 1139548161054572732) (lf 7231862348601457147924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 100615985488007) (lf 9372080975723843518480) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 116561118134336) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 1130537660177088582) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 9076861016248450646038) (lf 3408183) (lf 3408183))) (node (node (lf 99517413499013) (lf 16107044892) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9371954913417183887446) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 7231799291609604079624) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375473) (lf 1071947979370119206) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4765048839) (lf 1135001675037114412) (lf 4765048839) (lf 4765048839)) (node (lf 131954281644176) (lf 8264961094718503436332) (lf 131954281644176) (lf 131954281644176)) (node (lf 8929188018558074372242) (lf 1130534357884059662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 738667313292935180) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 900799095143366672) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 9372080992216517935150) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 1130517866820010022) (lf 15101305045) (lf 15101305045)) (node (lf 70927023841393) (lf 828743703887020052) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3825377289) (lf 11543085084) (lf 3825377289) (lf 3825377289)) (node (lf 12819226783) (lf 8855355999663247949896) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 1071984265065775208) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 8781478931584518651940) (lf 3195205) (lf 3195205))) (node (node (lf 8486322024707295297670) (lf 1144052852273938460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077641) (lf 1130485978969063432) (lf 15638077641) (lf 15638077641)) (node (lf 8855504637150434525356) (lf 9076536749378697986056) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3219847) (lf 1062950675720011832) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809545336029200) (lf 9076734941847163109446) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 9297978755151535980574) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510062301381) (lf 1107970729612066824) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144046262788374702) (lf 8560172030501967134728) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 79174032212100) (lf 1135012670153392192) (lf 79174032212100) (lf 79174032212100)) (node (lf 93091568025198314593337380) (lf 8265096202707324796972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 137998642446356) (lf 14430134423) (lf 14430134423)) (node (lf 135805189939383) (lf 7231862345302922264590) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1204243) (lf 7084360451406527102992) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 8855446060660679245876) (lf 1564851) (lf 1564851)) (node (lf 15101321425) (lf 1130533261190987832) (lf 15101321425) (lf 15101321425)) (node (lf 3195149) (lf 7231862349700968775702) (lf 3195149) (lf 3195149))) (node (node (lf 4362330141) (lf 1144013269854748700) (lf 4362330141) (lf 4362330141)) (node (lf 97926090784102505085681668) (lf 9298113888429124780108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959)) (node (lf 3473751) (lf 8707908128071660404772) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1089541) (lf 123156241842204) (lf 8781713156148537688168) (lf 1089541)) (node (lf 11142112669538808283150) (lf 131951999451166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192781) (lf 936833944040112140) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323209296) (lf 9076734907762302648328) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81000833945388945089052676) (lf 15033172035) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 1130537656955863062) (lf 1745097) (lf 1745097)) (node (lf 2089211) (lf 9076861011850404134926) (lf 2089211) (lf 2089211))) (node (node (lf 116560313360530) (lf 9298059812248247402512) (lf 116560313360530) (lf 116560313360530)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 8781532967083465801750) (lf 3375405) (lf 3375405))) (node (node (lf 6510092305) (lf 13422362652) (lf 6510092305) (lf 6510092305)) (node (lf 8486466154191170060422) (lf 131956428636256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 6124985639985762959368) (lf 16040943819) (lf 16040943819)) (node (lf 3342691) (lf 8707745999584586399782) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (node (lf 16174669997) (lf 9297942734051098345516) (lf 16174669997) (lf 16174669997)) (node (lf 123709085524113) (lf 1130504671069667342) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 6789068428839538032652) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750407) (lf 1135039060579942512) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802102669479) (lf 123156980039726) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1071946881670430756) (lf 1728667) (lf 1728667)) (node (lf 70927023792239) (lf 8781388850795878055956) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 963857191810515078) (lf 819741997224149020) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309023) (lf 138551351017536) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1130531063778312272) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 7231871364596804927524) (lf 3522871) (lf 3522871))) (node (node (lf 1026915284114751620) (lf 1008922871206674460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 9298240000213807661152) (lf 14027399367) (lf 14027399367)) (node (lf 132507057873069) (lf 8707538817509052563464) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178869) (lf 8781532985775163473976) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355786375) (lf 1080959579020197934) (lf 13355786375) (lf 13355786375)) (node (lf 7717969971) (lf 8265006130714777223212) (lf 7717969971) (lf 7717969971)) (node (lf 12544200348022960848916) (lf 698140415546802196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298262528114529304756) (lf 8707691942095406694412) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1140973577) (lf 1008885487810871312) (lf 1140973577) (lf 1140973577)) (node (lf 466997) (lf 8265006135112823734324) (lf 466997) (lf 466997)) (node (lf 16980353237) (lf 1130533259983028262) (lf 16980353237) (lf 16980353237)) (node (lf 70927023743041) (lf 8781532965983954173972) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 253979) (lf 1144008871808172060) (lf 253979) (lf 253979)) (node (lf 8657575993) (lf 123158724870216) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 127553751744616) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 7674728330355460833316) (lf 3162439) (lf 3162439))) (node (node (lf 3825524745) (lf 8264916051025648255006) (lf 3825524745) (lf 3825524745)) (node (lf 8560226109437932765320) (lf 828747552714588168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 8707755023276515573828) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 1008895936393117712) (lf 9076843028238220197958) (lf 1335429)) (node (lf 11611234469) (lf 7822284265248361283614) (lf 11611234469) (lf 11611234469)) (node (lf 130306960629957) (lf 698136016963354636) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 882780302345797640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 109960827576454) (lf 1080973874818842696) (lf 109960827576454) (lf 109960827576454)) (node (lf 101716973740181) (lf 8855446056262632734764) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430036119) (lf 1130494776001740822) (lf 14430036119) (lf 14430036119)) (node (lf 2023657) (lf 8707601871202370748430) (lf 2023657) (lf 2023657))) (node (node (lf 12013723795) (lf 9297969740255699828752) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 9372026952319524274228) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 1107986673805738040) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 8707601875600417259542) (lf 3244303) (lf 3244303))) (node (node (lf 794655) (lf 954863182198259740) (lf 794655) (lf 794655)) (node (lf 7822338331541218279556) (lf 9298167931624653324364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161865) (lf 7305541231908302716936) (lf 7584161865) (lf 7584161865)) (node (lf 3391835) (lf 1044925282094219300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 138546787147804) (lf 9076870070726705397868) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 8855392005370522796062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 1062934733606715404) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 9003056017858387312648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112709673787525) (lf 17046683683) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633258023) (lf 105564793733166) (lf 65424633258023) (lf 65424633258023)) (node (lf 778267) (lf 747687708499165220) (lf 778267) (lf 778267)) (node (lf 70926889558125) (lf 7305586274501646270484) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2080563219) (lf 9298077826646756917264) (lf 2080563219) (lf 2080563219)) (node (lf 8389107757) (lf 9371954895824997842998) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 936857584546742342) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 8560226081394077073430) (lf 3506477) (lf 3506477))) (node (node (lf 417827) (lf 954875276826345500) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 139654083887216) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 7674512142180183867400) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309929) (lf 936839990548758566) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543577607) (lf 1134996726899245086) (lf 1543577607) (lf 1543577607)) (node (lf 12953428113) (lf 98967589650476) (lf 12953428113) (lf 12953428113)) (node (lf 1080978823225868432) (lf 1130512367651176462) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 68727329300565) (lf 6789140486433576091660) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87420906365067) (lf 1144052852273938499) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010591510958326464662) (lf 9298113871936450363438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 137999716188196) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 8781397857995132813332) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 188437) (lf 963857187447488540) (lf 188437) (lf 188437)) (node (lf 8523341855) (lf 8265105220901695832128) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 1130534362313244752) (lf 15638241477) (lf 15638241477)) (node (lf 3473723) (lf 8707610890496253411364) (lf 3473723) (lf 3473723))) (node (node (lf 3691372583) (lf 1080981565829988380) (lf 3691372583) (lf 3691372583)) (node (lf 13490512009) (lf 138002668584987) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 6125057697579801018376) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309941) (lf 8560226100085774745656) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 9371846803936382615596) (lf 16308953267) (lf 16308953267)) (node (lf 16443416773) (lf 1130511268542185492) (lf 16443416773) (lf 16443416773)) (node (lf 13798732086116386390102) (lf 8707800028486463782924) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 44531361882121) (lf 6715326490739862650896) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526455) (lf 8265060178308352278580) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 1130537658029604902) (lf 6510338079) (lf 6510338079)) (node (lf 70926889394241) (lf 9076689878363098628116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1946329101) (lf 963865983540641820) (lf 1946329101) (lf 1946329101)) (node (lf 106115624304824) (lf 8855401035659521736776) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 1099008061853302892) (lf 7986798663) (lf 7986798663)) (node (lf 3293511) (lf 882795695508586532) (lf 3293511) (lf 3293511))) (node (node (lf 7046897701) (lf 7527055295275178770462) (lf 7046897701) (lf 7046897701)) (node (lf 1679437) (lf 891797947497889800) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567834670) (lf 9002758780282980319240) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3383707) (lf 8560226106682844512324) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 107212987154460) (lf 8707908152260916215888) (lf 1335431)) (node (lf 11611185293) (lf 7896107270340352737310) (lf 11611185293) (lf 11611185293)) (node (lf 8117504253868195217548) (lf 1130485979237498892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 8781541966586139164680) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 1080976071694614604) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 891797948437413910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 738668412804562958) (lf 16443580601) (lf 16443580601))) (node (node (lf 46731190509587) (lf 105562780467216) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056363) (lf 7896107283534492270646) (lf 2056363) (lf 2056363)) (node (lf 876611) (lf 1130512371275055172) (lf 876611) (lf 876611)) (node (lf 3473693) (lf 7674674279463350894614) (lf 3473693) (lf 3473693))) (node (node (lf 532509) (lf 918839882200645660) (lf 532509) (lf 532509)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 9076428662987640897544) (lf 15638257865) (lf 15638257865)) (node (lf 3408225) (lf 1071946879858491428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 810734798842003486) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 9298239963929923944478) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078722576) (lf 1107970729880502284) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177961) (lf 9076861008551869251592) (lf 16175177961) (lf 16175177961))) (node (node (lf 918813498284261508) (lf 1135023667417153620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 109962840309806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 8781325800401094754324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 47832447049751) (lf 138548129792016) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980123837) (lf 9298059838636526469184) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 1062958374113345606) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 8707908120375079010326) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 1144026463994478620) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 9298167936022699835476) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 9002677715489687502856) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162479) (lf 1044926381605847078) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2617368583) (lf 11544059948) (lf 2617368583) (lf 2617368583)) (node (lf 105564794618000) (lf 9297969755648862617644) (lf 105564794618000) (lf 105564794618000)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101522781667380) (lf 8560027917512914272268) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6420178585566483398790) (lf 783705503086903312) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 8855446057362144362542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 1130511269750145062) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678910) (lf 8560117993903508357140) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 466967) (lf 1144001175226662940) (lf 466967) (lf 466967)) (node (lf 17114341567) (lf 9298239982621621616704) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 114359612211280) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 7305739405685070168100) (lf 3408193) (lf 3408193))) (node (node (lf 819750800901554310) (lf 1135030259721961500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 1130481580922486792) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 8560027915313891016712) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277175) (lf 8781695115361749106744) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1122313) (lf 954863187500105782) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 8265060173910305767468) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 1044920335634071572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 8855148803294062952464) (lf 9731956873) (lf 9731956873)) (node (lf 516139) (lf 117659824472116) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 8707908119275567382548) (lf 3219847) (lf 3219847))) (node (node (lf 105014031999119) (lf 1144009971319816220) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 9298239987019668127816) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 138004548026476) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 8781541981979301953572) (lf 3178833) (lf 3178833))) (node (node (lf 3154485291) (lf 6715425577628246376478) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735783) (lf 7674674271766769500168) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506559) (lf 936856483223175236) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286727) (lf 878296495001272336) (lf 8560226107782356140102) (lf 286727)) (node (lf 8633859947400709554314) (lf 100066161770526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 1130534357481406472) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374758) (lf 828737106817253384) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 598025) (lf 13087801408) (lf 598025) (lf 598025)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 1130534358286712852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 6051207674188580175886) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940557) (lf 6715398548333900709904) (lf 14026940557) (lf 14026940557)) (node (lf 1548459) (lf 9371900851529957670964) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 1044936279022436408) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1071938083765469204) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 1008905279020367900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 131955086458956) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 138005084897396) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 9002947946860493013028) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 1335324) (lf 9076861048134287851600) (lf 1335443)) (node (lf 8707709974640019669132) (lf 116558836432926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1130504670935449612) (lf 1712209) (lf 1712209)) (node (lf 70926084153425) (lf 8707800026287440527368) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 42333143965709) (lf 14362001443) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002839869819446395028) (lf 9371756733043346669614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761481) (lf 1130533258909286422) (lf 1761481) (lf 1761481)) (node (lf 1024123) (lf 8781587005880947834894) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 7527172381168909221904) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1062957274601717828) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 7674728322658879438870) (lf 3260711) (lf 3260711))) (node (node (lf 532497) (lf 1135012667535654940) (lf 532497) (lf 532497)) (node (lf 1035945575462789314) (lf 131955757547606) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 8781289765007005958152) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 9076626837863919976486) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221601413) (lf 918841536971112478) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 738675560569667598) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662547) (lf 6051171644292049518604) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 1135030262339436640) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 9371864819434403758126) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 1139548160517701820) (lf 7305649324896429572116) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 118208171532423) (lf 774706000279355420) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1130538759688732742) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1062931984022339606) (lf 3424567) (lf 3424567))) (node (node (lf 125905692565637) (lf 16912449564) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 9298239994716249522262) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824881924623630434348) (lf 7305586267904576503816) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408241) (lf 7305793459875714990136) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9597689991) (lf 1135014320024813612) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 9297978762848117375020) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1130537656418992142) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 7231871351402665394188) (lf 16980549845) (lf 16980549845))) (node (node (lf 9346855575561) (lf 918813493921284112) (lf 9346855575561) (lf 9346855575561)) (node (lf 466999) (lf 100067638165556) (lf 466999) (lf 466999)) (node (lf 15101305037) (lf 1044926383417786406) (lf 15101305037) (lf 15101305037)) (node (lf 70927023841377) (lf 7305793440084505690132) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 466953) (lf 954857684640038940) (lf 466953) (lf 466953)) (node (lf 17114325167) (lf 9298077857433082495048) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 9076626836764408348708) (lf 3227973) (lf 3227973))) (node (node (lf 3825524773) (lf 7527046288075924013086) (lf 3825524773) (lf 3825524773)) (node (lf 14027399305) (lf 738675560167014408) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368015970476) (lf 738665114269679624) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375485) (lf 1071957874974769208) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 936857582734803014) (lf 1106053)) (node (lf 11068532865973856059428) (lf 9371765731446508404766) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323589) (lf 1130538755527983112) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788341934) (lf 8707745983091911983112) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 900799099506311300) (lf 1144019869408149568) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93091568025198314593337364) (lf 8265105209906579554348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 738675561106538518) (lf 14967038151) (lf 14967038151)) (node (lf 9372058511608756486326) (lf 7305649321597894688782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675923) (lf 7379508356586416799760) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 1071957876786708536) (lf 15101305041) (lf 15101305041)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 6509813789) (lf 864791188308672540) (lf 6509813789) (lf 6509813789)) (node (lf 97926681079912863791333380) (lf 9298122895628379537484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 6124949611188743929864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 8781695104366632828964) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 131952334995484) (lf 9076861061328427384936) (lf 872488965)) (node (lf 11142328850567594852390) (lf 138549069316126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395921) (lf 1130517865075179532) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 936823497874341896) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000834017446539126980612) (lf 15033983072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 8855256906177794457646) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 1107970730551590934) (lf 1843401) (lf 1843401)) (node (lf 2056435) (lf 1062927585975828494) (lf 2056435) (lf 2056435))) (node (node (lf 954862087049461892) (lf 9371846788543219826704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 8265105215404137693238) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 7674737329858134196246) (lf 3391789) (lf 3391789))) (node (node (lf 303139) (lf 954873077803057180) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 138553498501216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 6789068426640514777096) (lf 16040943787) (lf 16040943787)) (node (lf 3178857) (lf 8781532975879558823974) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7231862348606289805445) (lf 1008895937332641822) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953444497) (lf 9371729710346070769708) (lf 12953444497) (lf 12953444497)) (node (lf 132505178546321) (lf 882790748645785614) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056519836713138) (lf 8559955859918876213260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961376916589078724614) (lf 1144046257687216240) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135801968418967) (lf 138550143057966) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1071946879522947108) (lf 2056395) (lf 2056395)) (node (lf 69826975227999) (lf 738671711339446292) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 963870386419851410) (lf 864777994168942620) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 1062963871671484496) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682161262724) (lf 1080980466318344220) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 9372026976508780085344) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639757) (lf 8781325793804024987656) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195253) (lf 7674737348549831868472) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10134610055) (lf 1135002774548742190) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 9298023798844391161900) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 738671705165357076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 44531361898505) (lf 1080943082922541072) (lf 44531361898505) (lf 44531361898505)) (node (lf 532537) (lf 9298023803242437673012) (lf 532537) (lf 532537)) (node (lf 16980353229) (lf 1071947981182058534) (lf 16980353229) (lf 16980353229)) (node (lf 70927023611969) (lf 7674737328758622568468) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1302683) (lf 864786790262095900) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 131954818023496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986864231) (lf 138004279591016) (lf 7986864231) (lf 7986864231)) (node (lf 3211591) (lf 8560172045895129923620) (lf 3211591) (lf 3211591))) (node (node (lf 7046897703) (lf 8855211861385427648542) (lf 7046897703) (lf 7046897703)) (node (lf 15772262603) (lf 1130504670667014152) (lf 15772262603) (lf 15772262603)) (node (lf 62129856929839) (lf 8560036922513145774088) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473789) (lf 8781541999571487998020) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 1080971122617221136) (lf 1044943973791891526) (lf 1597573)) (node (lf 11611234445) (lf 8265006123018195828766) (lf 11611234445) (lf 11611234445)) (node (lf 121509793800333) (lf 1130481581190922252) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926084202605) (lf 7674737322161552801800) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 109960827576452) (lf 13690830883) (lf 109960827576452) (lf 109960827576452)) (node (lf 103916265447589) (lf 9298167914032467279916) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 1130504671606538262) (lf 16577650839) (lf 16577650839)) (node (lf 16577798329) (lf 8781388847497343172622) (lf 16577798329) (lf 16577798329))) (node (node (lf 14161207443) (lf 9371756716550672252944) (lf 14161207443) (lf 14161207443)) (node (lf 1466523) (lf 7527136373262611120182) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 1130538758749208632) (lf 942181) (lf 942181)) (node (lf 3277079) (lf 8781388851895389683734) (lf 3277079) (lf 3277079))) (node (node (lf 6509813777) (lf 1008906378532012060) (lf 6509813777) (lf 6509813777)) (node (lf 8412634141899923931268) (lf 9298239989218691383372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 7674476113383164837896) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490139) (lf 8781713118765142343716) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 139648916504604) (lf 1071986462277091436) (lf 4630618117)) (node (lf 11745452199) (lf 8265105202209998159902) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632368042000) (lf 1130533258238197772) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194345) (lf 9076842994153359736840) (lf 16175194345) (lf 16175194345))) (node (node (lf 112711552868493) (lf 17046986878) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 7896071250339426730030) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 747687706351681572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 7674521155976508391444) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691241495) (lf 117657408552976) (lf 3691241495) (lf 3691241495)) (node (lf 8389107741) (lf 9298239977124063477814) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 1130517868967493702) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 8707800033984021921814) (lf 3359023) (lf 3359023))) (node (node (lf 1351843) (lf 1008918473160097820) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 139654889193596) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 8559955857719852957704) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195245) (lf 8707908129171172032550) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 1144003926154002462) (lf 2617319431) (lf 2617319431)) (node (lf 16174817453) (lf 7822230229749414133804) (lf 16174817453) (lf 16174817453)) (node (lf 1080987069898653840) (lf 936833944174329870) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 68727329169461) (lf 7231862344203410636812) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87420906365063) (lf 1144052856904466556) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925158) (lf 9371900848231422787630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 828753601303609382) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186097745982) (lf 7231952420594004721684) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1543675913) (lf 1008893184392282140) (lf 1543675913) (lf 1543675913)) (node (lf 12953575607) (lf 8855446067257749012544) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 1130537660848177232) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 9002758795676143108132) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952352403462) (lf 1135024762163740700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 698134917183275016) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 6789140484234552836104) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162487) (lf 8707800052675719594040) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13355901063) (lf 963869287243235380) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 112161729380396) (lf 16308920467) (lf 16308920467)) (node (lf 14295802005) (lf 1130512368053829652) (lf 14295802005) (lf 14295802005)) (node (lf 13798732086116386390070) (lf 8781587004781436207116) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5435957261) (lf 7084261372214724771856) (lf 5435957261) (lf 5435957261)) (node (lf 12953526453) (lf 8855355988668131672116) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 1130538757541249062) (lf 8523604055) (lf 8523604055)) (node (lf 70926084087873) (lf 8560226080294565445652) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 85837127663780156267462668) (lf 1008901980485435420) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 9298122893429356281928) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 7674737337554715590692) (lf 3342663) (lf 3342663))) (node (node (lf 7046733833) (lf 95668115193886) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710789) (lf 1130512367248523272) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503521126143666995246) (lf 747672313524437000) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408255) (lf 8707800059272789360708) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 94568939094044) (lf 8781695128555888640080) (lf 1597575)) (node (lf 15906218149) (lf 112160789856286) (lf 15906218149) (lf 15906218149)) (node (lf 8707800064226900869260) (lf 738675560435449868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084202577) (lf 9002902895471056437256) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 13624270987) (lf 1080976073842098252) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255893) (lf 1130517865746268182) (lf 15101255893) (lf 15101255893)) (node (lf 2007225) (lf 6789149494732342476814) (lf 2007225) (lf 2007225))) (node (node (lf 3557007381) (lf 7822284257551779889168) (lf 3557007381) (lf 3557007381)) (node (lf 2056347) (lf 9298059833138968330294) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 936856485035114564) (lf 942147) (lf 942147)) (node (lf 3490077) (lf 8781478923887937257494) (lf 3490077) (lf 3490077))) (node (node (lf 794653) (lf 12885426204) (lf 794653) (lf 794653)) (node (lf 47833655336967) (lf 123159530176596) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175145189) (lf 5460875831733246869512) (lf 16175145189) (lf 16175145189)) (node (lf 3440993) (lf 7674674288259443916838) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 819744752982736926) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 9372026940224896368670) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461164236816) (lf 85221547442188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177937) (lf 1062924287440945160) (lf 16175177937) (lf 16175177937))) (node (node (lf 7527046280383705464964) (lf 1144030864524427348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730988573316399126) (lf 112161863598126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413)) (node (lf 139104664527037) (lf 675621316556144660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84023517546408279781031942) (lf 139647641436176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 112163071557696) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424565) (lf 8781695096670051434518) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 14227767324) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 9371954912317672259668) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 9076464691784659927048) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244399) (lf 8781713119864653971494) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764852231) (lf 1008900885470511148) (lf 4764852231) (lf 4764852231)) (node (lf 131954281660588) (lf 7084369473998944649260) (lf 131954281660588) (lf 131954281660588)) (node (lf 14295916691) (lf 1062934733740933134) (lf 14295916691) (lf 14295916691)) (node (lf 13724904574675183108148) (lf 8707601870102859120652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 711647915559436422) (lf 810727101253779472) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653868811560468630) (lf 9371954891426951331886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 891803996086911014) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443547838) (lf 8707691946493453205524) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825393673) (lf 864785690750451740) (lf 3825393673) (lf 3825393673)) (node (lf 12819292335) (lf 9372026958916594040896) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 138002668978256) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 7674674287159932289060) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981531652258) (lf 1144037459110920220) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012101) (lf 698139315229851656) (lf 15638012101) (lf 15638012101)) (node (lf 139104127393965) (lf 8707601867903835865096) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309943) (lf 1044936277210497080) (lf 3309943) (lf 3309943)))) (node (node (node (lf 4899020805) (lf 1008906383028650038) (lf 4899020805) (lf 4899020805)) (node (lf 64324987412517) (lf 9371864818334892130348) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1130531059751780372) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 8781713105571002810380) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697059465) (lf 9297870661063897497616) (lf 114908697059465) (lf 114908697059465)) (node (lf 417835) (lf 123157382692916) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 8781695095570539806740) (lf 3293443) (lf 3293443))) (node (node (lf 855771350710796430) (lf 864790088797028380) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 9372026963314640552008) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 891802894763343908) (lf 3211601) (lf 3211601))) (node (node (lf 11745468587) (lf 98966650126366) (lf 11745468587) (lf 11745468587)) (node (lf 59929625468997) (lf 1130531058946473992) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192058031) (lf 8560117987306438590472) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539327) (lf 8707908145663846449220) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155659) (lf 783715955024183312) (lf 8707800060372300988486) (lf 155659)) (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1098963530357309448) (lf 130306155323595) (lf 130306155323595)) (node (lf 9372026984762366017710) (lf 7305793433487435923464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 110510650499207) (lf 1008911880586788928) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419007622332438) (lf 1130537656821645332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135805995245751) (lf 6125057700878335901710) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14026940553) (lf 7527055287578597376016) (lf 14026940553) (lf 14026940553)) (node (lf 1548443) (lf 9298122882434240004148) (lf 1548443) (lf 1548443)) (node (lf 8657838161) (lf 1130531062167699512) (lf 8657838161) (lf 8657838161)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567))) (node (node (lf 253981) (lf 1080962874132037660) (lf 253981) (lf 253981)) (node (lf 46734412161093) (lf 138552156323916) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 138005219115126) (lf 16577781959) (lf 16577781959)) (node (lf 3539285) (lf 9076734923155465437220) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 548892) (lf 1062963869859545168) (lf 1597587)) (node (lf 1433647) (lf 117658348077086) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1130511268005314572) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323242088) (lf 8781587002582412951560) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42334217707533) (lf 14362001475) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 7527091332868290822190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239497) (lf 1071941933532561430) (lf 15101239497) (lf 15101239497)) (node (lf 1040507) (lf 8707908115977032499214) (lf 1040507) (lf 1040507))) (node (node (lf 98966046916740) (lf 7822320286348798918672) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575901) (lf 131953610063926) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 8560172038198548529174) (lf 3326247) (lf 3326247))) (node (node (lf 794641) (lf 1144019866924613660) (lf 794641) (lf 794641)) (node (lf 963880284776317062) (lf 138552827412566) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 5534689829625983565832) (lf 16040960235) (lf 16040960235)) (node (lf 3260771) (lf 828753599491670054) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 12953444525) (lf 8264925065921484406828) (lf 12953444525) (lf 12953444525)) (node (lf 132505178579089) (lf 747682759824424974) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662515) (lf 5534689831825006821388) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603766799) (lf 1144037461594194016) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505339063) (lf 116559910174766) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 1062939680268189732) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 7674584206371291693076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782210711) (lf 783713199668314140) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 138001997889606) (lf 7852630117) (lf 7852630117)) (node (lf 3473719) (lf 1071939183277096982) (lf 3473719) (lf 3473719))) (node (node (lf 810742502000967812) (lf 17046683676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512069) (lf 9372026971011221946454) (lf 13490512069) (lf 13490512069)) (node (lf 110016824881924623227781164) (lf 7674521149379438624776) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3457393) (lf 7674728341350577111096) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 85221681659918) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 7674593209172499939340) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973581) (lf 9663905808) (lf 1140973581) (lf 1140973581)) (node (lf 4362543157) (lf 8264961099116549947444) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1130531060959739942) (lf 16980386013) (lf 16980386013)) (node (lf 70927023841345) (lf 7674728321559367811092) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1261038683465875464) (lf 1008900880973791260) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 17114325151) (lf 9371864833728054919240) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 828752499980042276) (lf 3260741) (lf 3260741))) (node (node (lf 2617548809) (lf 94568603549726) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035209) (lf 747682759421771784) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298226494919463764140) (lf 6789149491433807593480) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391869) (lf 7674737355146901635140) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 918841536031588368) (lf 8707908146763358076998) (lf 1138821)) (node (lf 11068532865973856059404) (lf 7527136360068471586846) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724033677) (lf 85221279006728) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 8781532959386884407304) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900799099506311300) (lf 918844288233209928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93091568025198314593222676) (lf 9298122878036193493036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14967038103) (lf 1130493676490096662) (lf 14967038103) (lf 14967038103)) (node (lf 2023669) (lf 7674584203072756809742) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 98965710602256) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 9371954894725486215220) (lf 1564827) (lf 1564827)) (node (lf 123709958095056) (lf 1130534360702631992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162383) (lf 7674584207470803320854) (lf 3162383) (lf 3162383))) (node (node (lf 253969) (lf 918834384642424860) (lf 253969) (lf 253969)) (node (lf 97926681115941660810297348) (lf 9371909871923351961676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 6789032397843495747592) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 9003056033251550101540) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630585349) (lf 131954482479132) (lf 1062977063999078504) (lf 4630585349)) (node (lf 11142328842320922066958) (lf 139648580960286) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192777) (lf 1044920335097200652) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 8707908112678497615880) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 95117487743115) (lf 16107462768) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508519) (lf 9297978763947629002798) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159665344712) (lf 1130538756467507222) (lf 123159665344712) (lf 123159665344712)) (node (lf 2056427) (lf 6051207677487115059220) (lf 2056427) (lf 2056427))) (node (node (lf 116560313360516) (lf 112159850332176) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389107765) (lf 9371909859828724056118) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1130538759554515012) (lf 1892547) (lf 1892547)) (node (lf 3440941) (lf 8560181045397803286550) (lf 3440941) (lf 3440941))) (node (node (lf 319523) (lf 1080973869248479260) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 7231790284410349322248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 8560226090190170095654) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 1080953531370700830) (lf 1105927) (lf 1105927)) (node (lf 16174817455) (lf 7084360466799689891884) (lf 16174817455) (lf 16174817455)) (node (lf 132506252353681) (lf 1130511268139532302) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 6051207673089068548108) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 1144046259834699888) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015642742935) (lf 139649654702126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 1107975678689460260) (lf 1663131) (lf 1663131)) (node (lf 69826975227967) (lf 7305658332095684329492) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 963870385950048390) (lf 10603446300) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228243487) (lf 7896161332227578953792) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 1130533262801600592) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 7674593222366639472676) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113556504708) (lf 1135023662652096540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 9372081019704308629600) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 9076473698983914684424) (lf 139104127639725) (lf 139104127639725)) (node (lf 3228021) (lf 8560181064089500958776) (lf 3228021) (lf 3228021)))) (node (node (node (lf 11208351879) (lf 1144009973803499566) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 9371810775139363586092) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 1130494775867523092) (lf 14295916741) (lf 14295916741)) (node (lf 69826975260759) (lf 8707745985290935238668) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5435957263) (lf 1134986279256293392) (lf 5435957263) (lf 5435957263)) (node (lf 106115288719541) (lf 7822320306140008218676) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135)) (node (lf 70926889525345) (lf 8560181044298291658772) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1269907) (lf 918829986595848220) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 139651399532616) (lf 12953575609) (lf 12953575609)) (node (lf 7449927751) (lf 1071986464089030764) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 8707745998485074772004) (lf 3227975) (lf 3227975))) (node (node (lf 7046750217) (lf 9297933719155262193694) (lf 7046750217) (lf 7046750217)) (node (lf 15772246155) (lf 882790748243132424) (lf 15772246155) (lf 15772246155)) (node (lf 62129856897071) (lf 8707610875103090622472) (lf 62129856897071) (lf 62129856897071)) (node (lf 3539325) (lf 9076689904751377694788) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 1135014318145765392) (lf 9076861042636729712710) (lf 1138823)) (node (lf 15906218155) (lf 8855301933377975222302) (lf 15906218155) (lf 15906218155)) (node (lf 130305886822541) (lf 1130484879725854732) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 8560181037701221892104) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1006739467) (lf 13691543628) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 882790749182656534) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023609) (lf 9002749776382260445198) (lf 2023609) (lf 2023609))) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056371) (lf 105565330604086) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 101165472677944) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 8707610882799672016918) (lf 3424537) (lf 3424537))) (node (node (lf 6510092319) (lf 1135007169977434140) (lf 6510092319) (lf 6510092319)) (node (lf 8412670170696942895236) (lf 9372026965513663807564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145191) (lf 8559919828922833928200) (lf 16175145191) (lf 16175145191)) (node (lf 3318163) (lf 9076861023945032040484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 9298167906335885885470) (lf 11745452175) (lf 11745452175)) (node (lf 12396716465226405969936) (lf 1071941932861472780) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194321) (lf 1044909888931430408) (lf 16175194321) (lf 16175194321))) (node (node (lf 112711552835717) (lf 17046683715) (lf 112711552835717) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 8265006131814288850990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658288700) (lf 8559964871516177481748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838725143) (lf 123154966773776) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 109964048269376) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 1044943975603830854) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 8781587010278994346006) (lf 3408175) (lf 3408175))) (node (node (lf 1368227) (lf 1080976068271767580) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 9298122900026426048596) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 8707529810309797806088) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244397) (lf 9003056034351061729318) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 918828892922937388) (lf 4764803079) (lf 4764803079)) (node (lf 16174653585) (lf 8264952087519248678956) (lf 16174653585) (lf 16174653585)) (node (lf 1080987069898621072) (lf 1130517865209397262) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13724936101522781798484) (lf 7305649320498383061004) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 96217938927759) (lf 711647907975233552) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 8855401021365870575662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1130504672680280102) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 7305739396888977145876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825393685) (lf 1080950779503951900) (lf 3825393685) (lf 3825393685)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 1107999867945271376) (lf 16443613413) (lf 16443613413)) (node (lf 3522875) (lf 747687706687225892) (lf 3522875) (lf 3522875))) (node (node (lf 100617059360903) (lf 1144031961552699420) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399365) (lf 1130480481410842632) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091565) (lf 7305649318299359805448) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211639) (lf 8781587028970692018232) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13356032135) (lf 1008905283517022260) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 7822338316140471222316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443416725) (lf 936833944576983060) (lf 16443416725) (lf 16443416725)) (node (lf 13798700558169410289718) (lf 9076734909961325903884) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5435957257) (lf 86871082516496) (lf 5435957257) (lf 5435957257)) (node (lf 105565532897460) (lf 9298077846437966217268) (lf 105565532897460) (lf 105565532897460)) (node (lf 6376054815) (lf 137999850405926) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 8707800032884510294036) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1080959575597105180) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8855446071655795523656) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1108015261108060268) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 8560181053094384680996) (lf 3457357) (lf 3457357))) (node (node (lf 7046897673) (lf 7822203200455068467230) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 7231952413996934955016) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441023) (lf 8781587035567761784900) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204363) (lf 95668450738204) (lf 9076843033735778336848) (lf 1204363)) (node (lf 12684992653) (lf 8265060166213724373022) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898132620) (lf 747682759690207244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084186217) (lf 9076689871766028861448) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7453250302387237781643) (lf 1135019267223158860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 7896017207143898185774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761493) (lf 1044920335768289302) (lf 1761493) (lf 1761493)) (node (lf 1908921) (lf 8560036925811680657422) (lf 1908921) (lf 1908921))) (node (node (lf 5704491029) (lf 8265006115321614434320) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150015983770) (lf 8265060179407863906358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130517868833275972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 9076626829067826954262) (lf 3522845) (lf 3522845))) (node (node (lf 4362313745) (lf 954868679756480540) (lf 4362313745) (lf 4362313745)) (node (lf 12027736542807803314182) (lf 131955623329876) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145161) (lf 6051171642093026263048) (lf 16175145161) (lf 16175145161)) (node (lf 3490145) (lf 8560118003799113007142) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 819741998096760862) (lf 11074084997) (lf 11074084997)) (node (lf 16040452239) (lf 6715398563727063498796) (lf 16040452239) (lf 16040452239)) (node (lf 132505178579145) (lf 137998105575436) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175145169) (lf 1071931486695702536) (lf 16175145169) (lf 16175145169))) (node (node (lf 918828891648401546) (lf 1080981571400237142) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957927) (lf 7896125293534955274286) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 1130517866685792292) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 6125057704176870785044) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 100615985488019) (lf 9298113855443775946768) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 8265060184905422045248) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1071965573368102982) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 9076843001849941131286) (lf 3522869) (lf 3522869))) (node (node (lf 3557138469) (lf 14362001436) (lf 3557138469) (lf 3557138469)) (node (lf 44535120437257) (lf 9372026969911710318676) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016824881924623630630988) (lf 666607520231620616) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3285391) (lf 9076861025044543668262) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 1080958479508570156) (lf 2617434119) (lf 2617434119)) (node (lf 131953073684624) (lf 7527091331768779194412) (lf 131953073684624) (lf 131953073684624)) (node (lf 16309215443) (lf 1130533258372415502) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101521842143284) (lf 8781388846397831544844) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 783705509597364358) (lf 819734300642738192) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 9298239972726016966702) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1130512369261789222) (lf 8389369933) (lf 8389369933)) (node (lf 1148555359906676926) (lf 8781478922788425629716) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 172041) (lf 900814488306286620) (lf 172041) (lf 172041)) (node (lf 12819292319) (lf 9372081002112122585152) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 1062977065811017832) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583015338118) (lf 1135039055815114780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 1130484879457419272) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 8781388844198808289288) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3449251) (lf 8781713129760258621496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 139273) (lf 1144014371850010678) (lf 139273) (lf 139273)) (node (lf 64324987412501) (lf 117659287601196) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1062934734143586324) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 9076861010750892507148) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940559) (lf 7379472327789397770256) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558540946620442) (lf 131953475846196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 1130512370469748792) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 9076843000750429503508) (lf 3318163) (lf 3318163))) (node (node (lf 999886538786652302) (lf 900818886352863260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 9372081006510169096264) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1130538762373087342) (lf 15638257831) (lf 15638257831)) (node (lf 3244369) (lf 8560226089090658467876) (lf 3244369) (lf 3244369))) (node (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 8707691939896383438856) (lf 140203907735727) (lf 140203907735727)) (node (lf 131954482479139) (lf 8781695121958818873412) (lf 131954482479139) (lf 131954482479139)))))))
set_option maxRecDepth 524288 in
private def p26098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c34c8f871f0a190c048802b008200f47b58ec70a960a14233838f0dfe197289ac03d012144ce0a98ec6872f0df41cb5131a19644be06790f90edd448e2918608882b0df402284148ed31dcc3b4867688ef11d423b91231ed544b634986991f123e1c7c286cb0c8619d2895c5a50b851c762d2871ca1ef15f41bf83d121ed44a611d9080a24f14bc2988028882b105c1ca4409882a102426851259f0608de2b790ca842f08dc10b809b0409448e2a58f848beb19e429e439f9efe17d41cf91168fbb0f242d0439f8d263e1c2a781eb1e9e06dc2bf81e103be18ec155823b0b423a3c028910b1f0615b41e886991eea3e247c28377073e1b2c32187730ed219d23d2c7e30f4a147a3b4c7970fb91bfe37f87688f831f843ea45f58f8217d27c0c6cb0be51f062be837f07a21a7c1d58f5d0926057478745f59f023dd42fa857f1e9e07ac88b45f580ae0ddc349869f1f123e1c7ae857303d63d3c0db81df2216089c7c1839f0b4a18543b985f50f2e1f02890c09901f2037a88fc5a70bc5447616581e0a2370dd4017838ea233169c30451178d3e3d72886c37d221944561bf83d107514436024910ca22715fc843511188ca11d41c78f6aa21f06dc0f0510d87ba0e5a885c23d210144261b385030301441e006801d0aba11cc1cb421f88ea04a210ac21f042a0c7a882d05f0ed90a6e006801908ee0a6c09651038ee6440c2ca448f89861062245c48f09161342881c7970f65440603b906aa1ff157423990b48e430df439050fd8ae611fc1d050fb80ce024216dc58700d60eaa16cc2d906160b6a87cc7d90e2543de24983aaa1eb00440068148a0bb00340a543a586fe0e9238ac7bf0e292bb61f48092855301c41d442a585520c0c1524a4f80ee4172339c49107490c9628f86730f4a1f8c3eb432386462bb41998a4e86470ca4191832514b543ce25e84b706c21b720a8c03b0116005c05e414d82a200640a650f18d024212877c5670a86190c2ca87ad0fc21f5433a45e9836a010c0e345e58bd2148c2f250ed8fda1cc63e48730846307ec11850eb8ac2073a874c5a70c0d0b1e04c80b883070c1c18084fd03050b0e16382c3063d439e087814aa1c3148429186069fab3f4c7eb86131fa940f611886a720791cb6870872c8ed71eb43f0876b2195439604c80bca1630bfc85887e4a1c31fa43fa504782da411c26850dd82da12dc86e41e38b12078a84bc199212d1ff60d390e08eaf1ff417f875f0ead438e15d87f78fee1d163ef8744a1c3063c0cc8954a1bf063c0d381a51429437606f8182a1b742b41cf50d986ae181a362c1a70d89435e0d2818f0332253286ac1710175434e3d787cd8fc61f32868c01b0a79433e2bb90caa19b161430450cb86ee0e7a864c37700c60e82863c7bf0fa143160248128a18706dc2c2853ca18304542458462a17f161403481dea17b42b43bd50bb8032007c06e50b987860edc5fa50b78fd61e163ef8784a16b0df41ef8041072d42ce29e86ad0c921342858c7f30e9942be1a2836c871b0dd41c650ad8fc21daa855c193128d42a625f84cf0835429e033808c9d63057c0ac81651d61429663d815f02a62fec0338c9ea14742845f0815317b942860af815918d519163568644a13f0dd42a283bd0719191632284d0a13b043c09440c38a060d9c36f40bf817e003c06146898d5613fc34486dca1370d6c35586790db912c619985bd0d7106060b68180880713ec84c4401880212c420147c589be16d43e250998d560d6c36f5097831e255a84ad09516b22d543718b56a12b42545e686e71795425637586f1179d1b160cc81a5134104be27686c4825704ac008812e812b06d401f855f05320732049c095001a024a849c06701251bee02483928df3002c37d86f8875b01d41d650918d5619e436e84c10c99423e81b87988e2f1f7c38b43ad86fe12642c383aca11b154c1c8508b836e077a843c1b7210d41ce1bf9072a11306dc2c581dea10f0b240f0508586c2414a841c6370c1542060db857f03bd41fe13682d4a0fb043c0a746e18d561b8283dc1b703b541de1bf90768fa70df40da804b0051104e2ac841307211eee3f087ba8dff1bfc3e94c6198c6318426850798ac2012c1ca507789260f2c1d343cd879a41d62be906ea0e7124c1e583aa813f05c404f4235847208d418f507186fe0e9a837c37f075141ae1bf906aa0db1aac0f185850b121b82835c58b075141a62c481e0a0cf043c0a4506586fe0eb2831c37f0b160eb2386c7d90e191ede3ec87b68e7f139420d47078e0e1cfa830c6a90d89417e3f18762a0bb162c0f0505b8f6e1f643b25059841a1e6c82bc7e90e591e363d0878ca0ab1e343d087488e3b147c38e8760a0a71aac36d50518ec61f8c3d7504f82da05c406e504d8b4e1782314c7c30c511fc629685330c091f1e29085230c091f0e3f887f30f851c0e38187c6a0830cc4820504ba06e1f92824c1b903760c7a823c11503011cee3f4873aa08b0e041c184d0901720344058028a087116c24240b7816e070c112504189c216dc35c503f84da07f419e831e8f471f9c3ad47218aba0e5a306c7e10e41182e305852b0c191d76383875c8def1bdc3d1851ea07b1b5481dc7f90e731f2439c47358fe61cd281cc16d03051f1631486b90f8a1f9e3f487e6a06f1fcc3f8471d8fc21e8a382c7050e39) (q (ReplayFast.packedGroup 6 0x1e4425a47518f2612d217fc75105fd1d3e3a982fe8dfb1d3c17f400b8dfa002a380c70100153e1e29985e09f0b160c1d2423780ba08da16dc37f05b50aa61bf82a89f0706d48754383870643027bac063219d04be354812e8df70df437d4f6b80ea41da209c37d08253d761be908c9e9f01cc8434f0f80ea41ca08bc16f022d1936356864c840b06e410246d98d561b6236ec6ab0db91b7e35586de83bb06dc0ee43f187020fc20e7c1b5039d07360da81cc839306d40e441cb836a072a1c9c37d07250e661be83988b5f1abc2d746c38d521b0a360c6a90d811afe35486be87570dfc1d54277837609da231c38308c5071e0da81c682ff05b40bf418582da06120bec16d02f91b1e35486c6872b0df41ca439186fa0e423e8c0730fa10abe2c382ae9d8f01cc88942178372085a747c06f22511a261b0868881871aac061476386fa41e21d3c05d00c63a1a041c40f0729014e02983a71eea020c02e8e8f01f63b1c0298763094a424a763c3a71eea020c02e8e8f00a603ec1d38f750106018c7a780530ec6019c0458011007a053c76382c92215077e014852f03bd3966080808a874f39641bf80530ec6019c24983a69cb30f4c0294cbf80d206dc11d81de8ec732fc029876300d23c3c03089151ee932fe029876300d2020c48ac58b0f6b0f4c83747639e1e1d8c7a7479581f6022a3b4c6130b29078625a82ff03c21e523b1c05300be020c03583d300a644d4899475581f6024a23bc01f017110562c1906e83b7441486540839eea014c04181db075e0ecc7b580411efe0244787801902a6087c763438f8ab210520edc47721fe020c7ba856906ee014c3aa8ec703b63c3c7bf8f6b006e1a747c28467071e436c3b0475588ee014c01e906903b711dc0ed87691ee9168e1ae903e88ef076c3da8f5c83b7020c7ba80531e9e01a448a81da83c31e843aa41db9e9e32fc76385a303b61dcc3cb87b301063dd42b4847703c1168e7ae80531d8e00f40348f7506ee11dc89a808b07be04047b58e59006a056c2d187631e1d32fe7a780831eea15a488581db0ee61e5c3d98f4f010643fc0f0c5951f1206dc02980830c323e0c11e90be83b7014c87b8f8700d206dc0418f750ad20ddc1d090fd08fa3c3c16481e103b6161465f8f82a21705847ae50ff80a6020c2a185451f0a43fc7b550f780d20ea2393c7590e4d293e01e8a4ea10b0afc18f47638eda1f8c3b19111213941a67878067021e43ec25284ab20fa0bc409647138ede1f6438980cc88ef014c041853f0a8a11da833c0fb01b91da6041856906ee1a5c34e8f871f0a190c23f876921f93dfe02083df21f537660a7801f01bd24561d783b3122932fe1138053029a053c0bb80110116038c06b8e8f046e1dbc87c80d0813b027406f4a4f80d202423f0c23b0fab022c00780de842b040410a81508fa306dc16890688b4706dc2d1823703be16147c147b583da020a029c0831bb207dc7ae87b500ae014c7ba47b59bb2020c0fb8f5d03de3d3c3e884990f691f463f08ec701063dd42b483771bb20eec3e8847d07421dbc3ec871303de3d3c0db81f71eba293c78782c900e6419c0ed8177044e08ec3ea8e8e949f05646ec47e182be37623e8c0831bb23dd41dd81ef1e9e06dc0fb8f5d0fa20b2403981db0b461dbc3ec8713010637640f78f4f00e606dc0fb8f5d0592076c11d8e8f044e05340bb87d581d603423e8cdd90f6b056478747a7836e0b2c2c481dc8f0706dc0f081df057e08d21d4c1b7075119ce2c386728e4b1fa43c146458c8a134408a84628b530dd41c742178b52085a33ac5692195078e03981b705a2078a2d1c23d224912660db849880a7015402981b71e9d014e02a80531e9e3c3c24cc2c9149d0ea62c4911c8107020c34f8f7e873f01d487b42af86fe01d424c83aa8107020c7bf857d073e0ebc1bf82af00d60ea2157c2af227e3d3a157cf7f010615f41bf839f075e01dc1d440839efe020c88b42ad8c6a1682041c083055e37640348f4f00ce3c3c1568f750aee013c1bb8f7f0d261a647c38f8508fe190c33b87db0f7e1dc41d142af9eea0e7c7bf83b51ed61a7c8868f5d02c63b1a142c7e30f69020e7bf869f1eba3dd41cf83af1efe1a4c34c8f871f0a15cc32180831bb244d476382a5050a1b6c7b582390f961f843ea85a30afe15e47a78f83055e44b22d1c6991f0a0a147ba86931f0e15cc1bb8cbf1e9e018c15781af0d263e1c34c8f850c86152c11c87d10f961efc3f087a70e4a1f5428f81d5225a19d42d182271f061b2431a8606997f3e247c381b7221607847c190850d962c0248acf6b0db7010404842398a96119c32e40839f0a3d741cf8f7f076a3dac2a9910d1d8e0a9414281eb1e9e15fc7c48f87073e0ebc7bf8cbf221642047c182390b421b2c36d825101062452387c7e10e1d1ef63ec87bca21b154c886513d89f6143a886c47522191d363f9874d05fd0e7e7bf839f227a1a7c03b8f4f00d644fe6ec81eb1eb91da615a876888ef11dc85a8f6aa27b3dfc1cf869f227944be8978236a27b44f40338f5d02b63c3a89ecf751bb23d7489e807303d63d3a89ecf5d06ee013c78786930d323e1c7c2857308fe0ac487e86430ed144ee2998608a26f00f4046439f873e37647bf913707ab0dfc2be83d5075144e60db8a4ea26f0e7c6ec8f7f0d3e0fa47ba8f5d06ee) (ReplayFast.packedGroup 6 0x3a140f6847f027a3a2202dd05f0f5e00c638785948003393c00383af00a60f7c0008f511e9a3d2c02e85690a8a432c85687ad0b2a18947ab4001875e3a5c0ed80ef075e451c1bb8f750eda1dd43b790f9215a1eb4018877f20be016c3ec8cc319823db478890bf01a2033411382290002025c7c68e5b007604043cb829b003211940a98f931d92141c096843508760a4c1f98611042a0dbc13047d9875e3dd485687ad0ede43e43b6905f00b6451c72c87d90202398c06880cd044e08a40008e830a8a427c2ca83f30c4a05441108f989d073dbc7b882210c62097a731c3af1eea42b43d68e590ede1dfc080817903263c4c21a822107e605423eccf75215a1eb43b6905f228e444c89287151cc500c6393805b035e019c3cb87d91d0600c406680971caa398e2a285950c4a398a018d05f00b606bc0bb814b029a439c08582ab03aa032437c80311caa00dc72440318e2a00c476141db9d3603bc0ed8f5f02b63c420edcf75215a1eb43b790f900b6451c72c81ed1eb2076c8438f610a8a03441108595044e1844080825e9d373dd43b790f90eea0ddc02d81af00ce1e5c3ec81db03da3a0a74bd147075e3ddc7b480ef0a8a452c74d87b10efe3a5c21d4e9b8b2a3a5e3128f7c9d07019c3cb8e5b012e03340bb814b21ce042c76480310e01398627386be9cb3150431085949c9f0f4c00342c18582053a58dc58320c9286e1ef8f6894070d9c1d1c50320710a6e1c585a907e60fdc29f8f8b044218c488f405f89ca1062003c007074641b402f4007800e01a41d1906d01260244020803b007a038c3d58053053643fa3f4d0bd086d076e7af8e5303b63d62092c125022d1c5601a8e58800f41b400383a300bf0a6c74240598a9616a2003c3a320da001c14d8f06800f41b41d1800721b6016402e8053012604040718f750eda1dbc82f90f90536017a389c713143604d458d4713827204dc501429b96d204e409b8b19227e286202fce4f012e033c1148f15055a14fc2a98f0b006a41e202ccf0d02b61a7c7ad4007800e3a1c748856b20da3a1402f83a300a6016474681ed1d12054c741913505363a5c2a1870f0d2e165474c87ad215a1e4a387c6251d3504f634b8e9880b301ac89a81531d05001e049810101c643ac1d1906d00a640fc02c870f000e3d448468e510ad2025c389400780a641b41d190eb0126038c81f81010e1e01647ba876f0ee243e438a87e91d8a03340688007012e074c09e847f0d2e3982762c3a3026e2da23f4c0591f12033404b815b1ca51c3e02c8e5702f2025c06681530e1e3b143bd803d0fd2452c21a503f8126040407190eb074641b40298f0d1e223c1c8898e4f00ba3dd402080970ede43e43bf80cd032610ec21a862107e61f8c7894f89a17e421c0f6908c87470e8c0298f890d3e0e8c029906d1d0a3e2486d9077221a3a0c0ab8e889f1340fc7c486db80d61b6a1d1d06d074601a43d5904100a601a40488041223a1a7c0ad9132a0830e8c03487ab00a61b6c3f94f0986020b721d1c3a30d3e3c227c8c0410aa60e52784c3a321d641b40298f911e1244cc88681531d813e461d190eb20da056c029911d221a058475743a3a1d6014c836914920820e8c86044398986143a1d1c09301c645148a387f300820e8c0809142874705e402c8097019a1c3c87c877b0ede10e41db83a308fe3e4221ccf770fd2164c21c914b8a0e3df27c8c6971f2145260ad90c0a28f15ac2bb8f76a28b3d341db8f50a287396c1db8e56a2830d640be513f86be05f2899cf5b07623d62896cac902762aa2894c069011d449602c8e551eda3da404b856902f21c4e38990caa1ff393c7868f0b21fe025c01a83f900ba02ac384870d215a1d94288511d9e1a0ec47855105806a15a472c91050741076e01a8e590ad2076a88bc0690f89444e7278f111e1a3c2c2b4805d006a076c72c51118efe1d9287fd0ff1c9d442e27e817ea1ff05cc75750fd8f5a165223cc4790e4143ae0359070a1b701ac3d450cf8a06061265eccbb197a1342860cf11076e3c3285fc1791e2142360bc8f06a10f05e4784507987f20e32288c38d0a22432a836c06720da43ec01e80410022052c0a7835f2072130425b84fd095e1a6423d50779d1a0ec4745506d80ce43ec008814f02960d7c029804120da40e427e907396d606744d5506d80ce41c43f9c7f31eee0ef47b450698b060eaa820cf5f076e3d6a81fce91076e3a327c4ce91077a3a2a7bcd0bd087539661fc909e8fe70edc1d88f6c8fd30fcc1fc83fb1ed23de43f1c55907291f7e27e90388fb7066c4d547d981de03d472247c989f6139428747c5847a1efe2c2908a8f57162c1d547a98afa0eaa322d0450c891e8635287c48f3f06dc836408386fa020a3cbc03b1cb11e560328794855b15e4156479386ee43f2258c6a509611aee35286ba82eb05a40ba438986ea0e221c5c375071507560d781d487430ddc1d046d18d4e1b4236bc6a70dad1b4e35386d28ebf1a9482046b78d4a1ada1d1c37707451ae635286b88dab1a9c36a474b8ebe1d2a38fc75f0e3d1de63d0879e8eb31e843bc47018eb21c02005c79700151dce3cb87728eef1f243bb47298f921ca239ec7df0e791d463f487508dfb1fa437e44b58fe612d23a0c7f30e811e463df87da8eff1f643bf470b8fc61c2a28fc7ab0a3d1d4e3d4851e896b))) (q (q (ReplayFast.packedGroup 6 0x1dde222877717091b4e33886d28eef2a0c222844b084a2db457f8bb10656137c2de84a9173e0e1c32a86bb0fda1ddc7a1840089b30cac26c80a91ef3048c0ba4f7781ae1f7a7b9c7c71d853db62bf81dc9ed300fc0484f5b8f1a1fea7acc3f109a13d3602381c69cd702a42de8d991cba07c47354f4b8aaa07227a1ca83170a02a44e14f15830e270a789c1c9038e1484006908a9e2301d48384f0d8aaa00fc0e541e188b60782785c4fb0db93c0603884149d931294832405988ce0162018c06f00613b1e3a6872b041d3a5e296913a9c7718cc2d043e1846a3efc1f08e3b1d2e07ac7f04ec58abe0722761c5790b411f762a987dc9d2f1a7c81682351f7e0f840f78e3a9d1b158474b4e85808e3a32731c5012071191e32382769af3011c2af829d039935de3c48480873301141c942bf8ac2012c1cc4235846a16141f08e3b1af235dc11e908b03ba005c0068e630c6a40b40fb81f51fc23e5c16282bf1d0a0c7c1098eab8b5a0812731c235047a16148918235047a1614845800d03ba0f8471d8d791aee3aac81681f703ea3f847cb82c5057e398a755c3e11c7608d46bc8d770d3e3f840f88f970396073410c821304da0c7c1b0860a873f08ec1cf4e9b821e0a5c0964e998532073274bc04b072d1236246848909a13a5611d9120878f0f1c3b14e9388ea1bea1ecc55307b2020a23cc04908f1020e02280829d1b155414b81cc9d1701d483a4e838a9a0e3273fc63f07b2168272fc3ed0b5d396e2be85a08b4709b416b439f81fe097a11ad03307c238ec11a85a3205a396c1cf8e7f0086397a72dc00d0022003c1f08e3b1d06400c1df8e5b0c7e4092741c3e11c761f4c72f4e5b875e0f8471d83b5202e15f434f85a11fc215540f88f96873f168c816800d07c238ec74183e11c763a3c8408eab044e014404b80e5225e405c1f08e3b073e396a2d1c00d07c238ec0f781f703ea3efc7f08f970096011c02190031e0239fc1e085a3202e015c7458f43059241ec113823b1d56025c072912e9d170f840aa8e3a8b470f8471d81f71fc207bc7df849902aa3d0a11ac3e11c7608d481685a31cbf3e5c0f381f11f7e397c7f045a387c238ec6bc8d770aaa07347458f431d0601cc2d14e8b87c238ec0ae81551fc20a5c780423587c238ec6bc8d7703de07dc0fa8fbf1fc23e5c11a801900e63d0c0aa8f010f070a5c09342359d0a1e0c29081cd03960a441098235063e0b1483d4e8584320a540e343c987920e52741cfbf03d61a7c7f04e63839a072c14a8213063d397e7638e5b82b23d0a72bc55f0399286e136835d05ad1f86290906e8db715540e545a38afe1554887908b039a168c0e544238ac207321f0c6db08463efc88b903300d20f8475587e1202e017411b876d0ede417c87c877f143639fc04b8e4f204a03a406782272102422c81685210c361c5421b900307e601041ef83949c9f041c1f280929c8b18fc2d043db80820f6c0474cc38ac2072a50dc4231f7e01a43cb47e188463efc2c580690f691f6610d81ca8ed7019c04544238db6108c780876b07be0f4c1f283e92006405c812902d006e3dd43b6905f213e1c541f98e7f0202054410d87d88ed7108c780876b205a054c7a190fb007e1f660f48f968efb00fc0e346db875e1b6c812877b820e024a36dc6db205a1dae2118f010d3e05847f046db875e0edc1de90170db6400a211c03d0846405c387c06b07a60242211c03d07c23aac02e842301c6041c08090251cfe1dac3bd8fbf222e1c3c11b90328ef7108c08390250ed60f8475581011cfe038c02e803d0e1e3dd23b5c3b7076240b488690028e1f025c3b6876f20be43e406681791e8643ec7bf83e920061c548164423807a1c3c7df842301251c3e034808a88470f7c80183e9205a0f9481283e11d5601742b483af21961db482f87151cfe00f40f68fe103d23e5c10d8297038d1076308859487ab01ac1ea43e181f6019404583e11f7e1d5401f8f9703d20fa481643e181f601943f0424380820f8404741db883a12ec211403184861efa003c5690ed5000600080690062001c8318e8c800f076c0718031000201a400383af00a6022c020803b1d1639143e28e950e1e0fa4748470f8ade186c288c5450877085438a44358cc214f20edc031000e0f7c74583e91d22014c0008e4f1d1a076c742806100d20ebc88b8e950c360e9c3cb8e4483b7000488b8031000e014c0008e4f1d1a0fa474883df1d161f4474c83af1d2a186c2a285730b2a1ec43bf81db086d0e9e01a83f9086e1df43bd905f215a144214dc4ab02510a4e3d7859480b705e423f8a268063014c077800707d2016c1498053006200040348007075e1f147c68f93046e18747bc429380a6141c7c9405b806201740298001000e0ebc2b490cb0eda42b482f87ad0526151438a85950c36016a149c05300ba0ebc2b490cb0ede1dfc03482930876186c1ef87c51ee10a4e1ef80530a0e3dca02dc0690f8a1e5c72f4031800e014c02d80ef0061016e1e983e91eed00c60038031000201a41d7805307a61f143cb8f7b1cae186c38a83f900b50856828859483b70fe4722810107e60fdc0a882211d2504f61fb909e81a3427c02dd111086d00c61e98a1a8003001c1f4800700a6393c0008e871d223a348a383a707be3a2c1d7854500b61c5472280310f5a42b41d0879700ce) (ReplayFast.packedGroup 6 0xa72125c17102da30dc125823b053b01bc070424b897e131c31e8c370a1e18ec31886110496095c07d829d1876133c25f843b185e35ac672850703ce33042ad81cb0096011c20d8d2118f60fe40b989b488770f0c0f781f519da307c65985650ab605140e58cf10096150c21d8cd8853b12fc263850f09962fdc5fd8c0f17ce2f5428381e917ca156c0a281cb0f06301c025917117ba119c23d81731395092e31e863b186e30ac25f84c70a1e46ac12580f5187a2f52125c17102da35246708bf700ca036c125829d03d2014a615c4bf098e143c61591aa91f323e40c388ea987b01948274c2b81ee03c46154c3b9a9207bc6704c378c7a18c4263830f097e18ec36f91b1186e35246ad850f18aa35446158c3b04a230f467081b700d2422447f908b1a66347429783b3237d30f60b691c4987731540738d5106320c3c0b6919f18760914670891b0452469c46d4c3b82de05c40db806921ee00a46ab803d0d9631dc0b988f0986f46c431884cf06320c3c25f8c4d0496094412281b700d243dc47f841b186e304c07a91b8986f0c3c26386df01de314461b8c3d18761b2c49e4c5181de46d2626cc4d098e12fc0b6850f18a2304c63380f50a0e46b448d4c5182da03bc8d44c4da36218c4263863b097e05b412b850f237646f46268d2900d631448e08d63076e34fc1148cdc9ac733941148d6298a331641db8c509a5305b447f88471102065c4544c4d82da470c6948c4d238b08a48e04c4d98b20ef46264d299ac60ef469451c399ca0ef466c51c193ea2acc0cb8acaa37f05bc0b8816d0e8a0224014816d108146f60b7817102da1d140438089216e00a4420c8250336061c42051bb897e133c18381b700d2422c47f85210a56106c73585e6a36304248d8508980ee42228d8d1b3236146e6318830f098e1b7c6098c67123624f48da86e70baa24ea8dbcccb03ea358a8dac8e7120602a449751b3a36646d407280e917ed46d65ea80ed185546ce5ec8c1301e631528d8c16d235f23dc473818b123546b68d388eaa35705b48d4c91b234e235c0cb88eaa34f068c0c588f8843f05bc10f4695803600742bc8694a34b2fcc1db918f23062fda8d1d18f17f544c61cd8569231e44c28d0c54f0b41467e0b688011006062c404519d8a4e14a4014519b87ca02428ccc8291096062c44250b79052066c4424925824242da47fc16f02e20df4020802891c70ec4690438b924a238c05488fe853b00fc14e411ba0be1be408d838aa3171984326469b8d3e2faa34ac54f062a132c2d3853d0d361a54326478382de011c3c14cfd87ae462a67cccfd076a33e28cbc54f060e12fc2d0852b0d321b0c2ef5195860e0c542bf8f4b053a443c333804705e20a8a0e7c047039d464e856847d074146462bc8604a31f2fcc1d98beea31b46341e083c31a3946365fb83bd17dd462e2398390a313017489843a180ae0e828c3c5a7218546160b7816d0926052a8c1c55907ae10341ca512782de05c4893518184522af28bfc6cb16cd45f629585e6a2f718e42d051798d8617928bbc55f0289257e47f895f014a29c28bac16d0e8945ce1ff83c1071945c68b8804b00822f928b8cbef007e32e287ac2c921e945be65c83b519753c3e787916d89220b5a14ec16f02e2072c0da85270051051614c81c8828305040a28028839f0a740e7516b86fa0e0420c51698ba2172429e516786be14040a3818082fb0d7c0a1817ca2cb3fcc71183b5200918be317911ea2c70ec41df8df8a16f136c32a86bb216e11b622d846ca2c337747c581ef1ea5073e2af81cea2bf19fc27f86dca2bb139c89e515b89ce41828acc58903b940fe19d84e7207e1b0a8abc7350e55455619d9060a2a701bc83d515183f616e48a7c0a9041d45360fd81d30459430686087eaa29717c48a4c35309f21b52145c73d0515451e1ad83728c5316d42158628a28b156c0e5514389c216dc37186270d7144fe19884d90caa1c7c3f790daa27707ec76351338fee1b5a892c74d0e560832820c2f506e51cbe039907a84230cac13382e1037e0a2439782109433156c0e447458e8a28623a7c6810db91d160c389aa8697074c1a5816b05fe1d3c3a28739208144863a282fe8457074c115511d88861f22381c1bf041a0bf4145462783f61f943f687350e621c0c116820d03d2189a889c7330e0a05d287fc1c90abe156c36350db8b7a137c35d44b189be12c2397c73d0e5d43063c2846c8ba7002c3a945cb8ba6172c29e46b7865e195435b4f5b9eb61212812c341204942f605890bca17f17c436a50bd815e00a2846c4c3083d421e20d90798ab20e5a83bc28d0e0e1e1a836c36d0f461ae2812c4e7204941462c281dc851f1e1c383828ea0830adc0bc822aa07f0d6c27d83730d221b7215cc1d305711dde2278776a06717c4314502d8e721d1a812c5d720c1405e14b8047039918a631486d4a00743b41064fe184ce074c3a78fbf8e7208b27bbc35505e60dca7a1c3631eed39be2c383a49cd71a74361477784a612a473784e71762112c22287771cde139c7358f429f2f16f44ef4f43888a2e12737c445170a1ddc7cb8bb1088a112c3bb8f971cd7179417a8107020a2e7c73585bd150539ae5b68a8313863d0c1c38e6b0ec639ba7cbc3371f13199c36147778eee0cec27386c30d3a0dcc1ac8f7d9e2a28aa7bdc6650d85)) (q (ReplayFast.packedGroup 6 0x5c40b6912703b200f404480db18d6310c0b980e711cd040e01f8078810f021c01e8041078e024c08381028eeb18ec2a785e2820705b43a2815302051c2e31d854f1cb5040e6388c77077a040a1e3c00d007a05b4044815307ca413c63b83c71881021e727808701221e5c04583d10e1630ea388c16f02e24672385c25904a60f741ef90a887bb0c1c25f85e50bc6155c36143d182de05c429a85370051021e04387951c9e01a403c8aed07a205b411a83c718b207a462343d182da014c62283c782f203bc47b408780d601a403c8e4f099e131c25f84cb02da021c34f83c700a632f466083b70e890f1e0b682350e8a0a7469b83b11a42087c852429d83d20edc66e423599c207a46a441338b021822081c69f18f501e610e914480a301446a680790266040c662807900a235341f18234820701e40288d4d07c6357c081803f17fe011c63f816d185e07dc0aa8d0921ea328a081c0511a9a01e408183e31abd040e03c80511a9a040c099c3e517fd040e03c80511a9a040c1e58d3a8207040c692802f0b1e01e41d78c2f03ee34243c18c7f026635bc1218d7300b21d848568237039e3172121c55f1d3104ce3e280730539040e03c805107ae353203cc243001a040c692917507a233a403c8c5d00e20194099407987a233a48ba81031a4a090c00680791946019c03a813397fe34ec1dd8d5f220e0f1c8868553026501ee34f82a280f301446a680790ef62ffa03cc3d10262090c062807b00f2040c69280511a9a30bc2be863f0fb90f468ba81031a4a090c0288d4d00ee01a469d8bff0776357c2a9857f1cfd040e0b687450486003400e810317fe0f041da8d5f1a760f4467483c70afa01446a683cd8aaa3912081c385048601446a684cf097e01ac69d83b31abe040c210863f020e114a081c0511a9a040c57642438486357c1ee83cd1a4a45d41e0809317fd0f361e68bff07ba1c2c04743cd87ba0f348278c5c879b05c40b7837d0e1600a40db8ce907ba0f3461982431abe0c6418780c501ca202c1dd8d3b082a35bc1228229100d1c2e0b8816f0fa633141218d5f008207d45ff43dd8486357c0288d4d02de05c40b6810717fe1d141e08d250fa607d466243d98aba33f21e6c0511a9a04141218d5f00a235340b683cd1a4a0f6401d8bff07821d121ecc2431abe0f6469d837f02de05c41e8802919d206d438543d98486357c0b683d90e890f3602283cc87b301446a683bb07662ffc692803b079b103c86a43c9876a432a1e3c1e71989090e0288d4d04862ffc1e68d3b063205bc183830f02e205b431f83c701fe04143a283b51a4a1a7c3e985531cfe0dcc11285790afe091412e43c780a2353431f824317fe0f3469d816d209e114c1e383d91a4a0ed43a243c78c7e133c18c816f060e0c3c25f817108421f4c2a98e7f044a15e42bf824504bd090e26784bf0236041c31f82430842114a08dc103019f00ec047405180a230cc1e48045078e04041ee808f07ba014461983c70202046c62e83c906320c3c0348ce9019e357c2a982ad1ade091411480ef1211033e1e3806919d2033c385c1e919890f761e383df07910f460b78171036e01dc01443c9884a12fc267841900a230cc0b883c70076040405d43c7819e33145ff81f51abe30f406783c68237014461980f9019e3314827806517fe01bc08d4133860e0c5434f82a30399033e0288c33084a086c02184cf097e05c40608cc3083101460288c5d019e073c67440cf819e2ffc0e881eb185e04cc684429d82aa328a099c1331d0a31fc067815f17fd04ce0678bff198a04cc11ac1f51abd073e11d829c826733140678bff00a23174747811b83ce33a2067c05118ba05c40b6806520cd01460288bff01d2109426784bf0142107c18c8307019e01ac69d811b1a4a04cc8da822507be1d8a099c06b1a7605b404387451f220edc6af411b87f20ec4497808716c1033e0288bff084a133c25f80a1083e05bc0b8811b1a4a0fe444b80ce8237028418c816f060e05c447f87d3104a225c11280a910b5033e44c89b1005200f40b98c7e80a33134016805101d2025c21284cf097e028420f81331a1208d46b780cf20be1c2c1e381f71abe0f24692837507f20efc44a838d015602b42a5811b040e35cc0e78c7e87930f743b143c783e2331211ac1331a1231343e2807302ba328a099cc4d005a03a404b80a10e2208d46628133047a0f2484483771a7504ce626802d01d2025c6b781f51abe0f1c69d837702650f1e2bf8077222908d6050809701d23134388905f005a109426784bf083e31441e48d6f02660f1c03b858b1a4a41bc38a83d11abd04ce0288d3b077244bc11b82270ede1e9c87c8235019a04cc651870180e60b2483d4133898e132c098847f0266126c45286f88793014426384cb02da0f242c2823d1e9e42243d38ca3093634ec11a879308fe1dd451388a502661c02388c0510eda033c6b783c90b0a08f47a790890f4e328c69d87930469033e3b6871100a2033c11390891a760ee411b4c4d989a33a2628c37706ea34ec1e38d248793109426784bf083e0ebc1dc83c3077e34ec6af8d250aa60f247ae800d093e41a2626c1eb185e30f634f8d08987705b461bcc37133a06444a74c378336061c5084c2f99d207bc6af4c2b801a038260fc16d17f646343a2443ba2220e3214ec17102da) (ReplayFast.packedGroup 6 0x18ec12b824b063203ac060841700ee0faa066c69f019a08840a2800d00f2016c0438149063103360a2800d00f2038c02d808707ba0fcc34f831900ee01bc22a8459236e18bc066869b00a607d46a4469b877208dc3b7877f086e187430d8d6a88b32fdc5ec8bfb18062fcc8d282370c361fa21eec145001a01e402d808702e203040a4869f063105260378108828b016c0b78307097e05c41ee845900f2087402187d3028a05248bc824b84b2092a22cc69f08b11266070810888b3016c043831908b2422c8449127010e0c640e7810901d601141f5421f8092087a075c087071e03aa22cc0870632016c0e781b702de05c422c837d005201140844459810e0c640db805b02de05c422c802906fe0fac075445984a2092402d8307097e052438543dd80b6021c29085230ab2153c2ad871102920c64845825107b90c6622c849917f5052626784bf0166106a075c319183d016e31e80eb00b6052434d83e308821bfc22c87970a42148c84583dd84920f723cbc1490d360f8c02d86ff08b2021c250878301d6110431e8307097e1e5c124908b0a5639ac2ef47978d360f8c02d86ff010e12843c180eb088218f418384bf0e1739ac2f246ff81d61a6c22083e30292016c31e8307097e156c10e85e30bca14ac37f81450d851bfe1e8908b049a30ea11cc6ff04711a6e34d805a863305b43a2831903ea0f0465c431982da1d1422c8d2122020ed4066414980b6003403c918302921c2c34f83188e1705b422c80770e8a03341da83bb1a41052602d800d00f20f8c22c8073029118be62c81f5188911562c2823d223110460c389c0819b34dc0fa8cba80b703ac07f810501c6021c5ea8bd9012e10445fd8455075e0f2c2208bf300ba18bc5f2884d03d22fac5f380cd00e6016c113823d225e300a02dc08717c22fcc26384cb02da1e9c605849b00b5033602e87c5180608dc897876f044e43e483d80cd059205e45f0462f80ba18f4043855b00f20874006862f0bc6300c295912f044e08a48458be688ab021c2088bfb01d604145ea863d02de0c1c187817102da1d142c98455112a1c2c0de8079043a011c3e9917117ba05cc3cb855b03920a645f58c0f06e60dac4d1479797ba12fc2658c0708f6119c4e6470b97ca07a48358be688ab0c1c18a8bf3231e46941d9840d0ab233f4024804b22e2301c5ee82a7050e05cc4c34411810e18f418384bf02da153c34f83e30b421a645f587450e1614ac3618897043a17821e8c8a508a90c66405826384c607c40f58cb284c733540f38cb681d70c641f1841104c603ac006807300f205260a481f502b232320a4c159193d03ae131841106320f8c403814907a207d40758c5887a33114075c0eb07a11e0e68281f5196d12860fb882a81e303ac0788c12829318f4183830f043a05243cb426388220c641f1863d08b201e410e82630fba00340a4445988b233940f38cc088b307bc0fa8cb288ab34140f78cd482930874131855b039201e4023816f02da0bbc0a490a088230c641f1863d010e05bc0b68bfb08222f9c0f681e917d62f942ad8079043a1e0c00681c904c60bbc0a490a288230c641f1808717f60f2c5f983d70c7a05bc0b68459109a2f945f58455001a01bc039841117b22f845ea817901ce235c0b9829b17b911561eb8bef00720f2c5f983af02de05b440387c507522f646018c0b046e1db482f8e8307e61154250814b00b62f8222cc63d010e01e410e804304be0e7c5ea822717b2025c073805d22610c66043830f062a1164385869b17f6225418c8beb03da2f9c2c591391e1e1eaa44ac087001a01dc03c849997ce07a45f2431982da1d14385808717f6164c31e8319061e10548278bd909322f9c12281e904be08745f2449982da12645f08179212e23ea34dc16d010a1d1222cc16d0e8a18f404388e30d3623fc22c889519f207d434f8d37076a348247fc16d0e8a238c31e808717d61a7c8d18459881a15641c884a908b11a6e31e80870ab601e410e804b0392098c47f869b234523fe17a8cf891c718f4183830f05be225c10e8796914b07dc0f58ce4912f18f4043884d1056202c8cb840d112a07940f88be6912b45bc5f2484d83e607dc5f2482b97f607c4660480b8c7615fc8d0480782e205b411d80da810f021c61d87dd861e0c1c1b9479786e6098a111c55b0446072a34ac84b031620a2208c41121a908d6415818910990226114912d13e9021e043816f02da040c0448c8d00ce052c0a482c90f2e32cc60e869f1982393c029918508fa133c26384bf099632f41db80631efe441465c4089898e12fc0b682350f2e022431e824b0a1e09641e3c7fd07a108d60438319061e05b4032806900ce310c64881e9193e1a546538245045227d40c389708113021c26784bf02da1e5c34f83c70fba201c164880b1efe08d41f284a108361ff404483d182da0a76473818711ed02261d7808907a21c442f18253216e46fa11ac16d01261d140838235053a238c69b480b810e1a7c1e39185100f131c2658c9f03d232441d4891509351f760b784c7099605b40a48c9f03d232441d4913909350f1e3cb816f02da052c64f8c1903d232440db9117075223fc6538cad192e15b48318c9b078e0ecc83d822704761f7462143c7836e23fc64b816d19360ecc3a283c7197e422c62182270fbb025c0739188878f)))) (q (q (ReplayFast.packedGroup 6 0x457c0a742cd859a192a6adc61f1c4932e60078cb88fa71f4c60f40db8446008c06d4d5784ee0c7a2edc5db0cc61b0265fccbf1501192e089864a997f06fc57e464b8c9609da3fbc34d0ce232fc3fb82b89aa30cb426e8f789a9b05a40b589548f471e8c8574c4398861d7a6a4c199138134fe3f2875e9a7707a47114d37869a32fa684c11d1a1134ce0df8a929a533b1450c86c09a4b1b8c5d64d218be207ec7f04d05867634125c9c58721652e46090846c8dfb0f9489b428d85c60a3213ed0570dfa09f410648a5914a2e4c54a85b9179522965c885b511492e465c88a92878f0d041e3413387da04ca68ec55b0bbd345e010801b01b5344e00883928c8f191c00fc01f0032037a15dc2e305751186230864c9a1b0d3465f86710272438a15ec34d22660af265fc4f5197d2d4e8b38b529a1304844e54d0589d63dea0e8c2fd04ca0742680cbaf159617c45d54cfd8a42181a17dc13905f509c613882d685ff175435f428b85160bfa2ecc4ed0bb12f0e27b8bc299f316c48aa45d98bb2198c35f443589da04bc36185cd0bb210d265bc57d0a7931de18182d68ccb199435f473d86be31da120c241196d074616a81d104590bee1a6867121c6133a119c6e3161d08be11982fb045d1c6631a80c28dc3456482886e08847012c21142898e321cf414447d380220064045465f8086395a32dc33f2081145632f85150cb5180630087d299e300340944ced8546011c15040bd802e003405e4ce9992e1b02672c023002a02e2670c03b22513376501823f0185336638f878e99ab329c01f829e99a3304430f8c00999f07b46fa4ccb98121acc6004b918b7a2e42662c6e3152d28d62a78cbd234104d609c81351469330e27f86e0994f0a7c65381ca9983156c2f04cbf8ce21b5a65ec52b0bc104fe0a1813f005132ee19f8f889973003406f4cb781363aaa659c00f10551a161af8684995b13d433884cf08b604e47ad4bf38c9e2fca3a7c3610e9d329e14f855f0545328e1af82d4993f0ccc1078c9ba1da1aea64bc2a10ab6238a63dc1fb18f5324601e812885670d4439a82b2991b07ec1054c7f86b240e263dc3330d3643b43c14c778a02051c0c24b3386920d445994a39869e0d4451c45578aae15443204c719bce374c0f98dec8bf717ec82947b18f6e1ec2635c11f08d9317629785350c0931662c2860698ab0c2c1b94c51802e41ea626c6710272373a623c3b31c2931160c0806d2071310e3f29037099d2ffe5ff8df4988334646b681f319a530f668c8d6d03ee30423eac0650fa930ee7d38df503e23d5a619c1d305ca379a617c26d0d020b52611c5b5167d307e033814e983b01cc3e24c19a0a245648294c138d02105a607c4f50e211a16342814705ad301e37b90fc9807003483d4bff9bca07a471b4bfb898e1b722e3c26f054117162eb83dc8a27171c28985c497ef1a0487986c297e706f415043a386ce140c1d14bef861a08925f5c6ab0d522f3a5f3c5d5025d2f9625b908c97c31abc0ff831e85670acc1164bdd8dce2eba5eac065011d2cb62db81fb04191c6e398871a8f3f416c2e143a38f3e01bc1d14aed8a42448a513c585124b01cc845481f882e1a0440f49158302411c0a748ff965a04dc503423984720162471c2a10546011c0e548c39182230c29e48a58b6e29ea44bc26f0051225602186da909b010c16347978f2e0a9a415c181207201b406f481f8a060d9c20b8181207219fc0368dd8900f007c0a747e980d241ea3eec4170266030a148c291063d1f6628183670dc11f4e301853c8f0716f43c147ab80861f623cbc3130449194632887a48f2719ec341853c8f07029c10745f98bf217f429e476986a240ca1d3c3b1074d1c461a890be861f15941874283831e0a0a1e4c05707911c2e19789248583044c16044cf869a133a1eec33f07b91bfe0378e948da701d48c246b789b61ada368c33b228d016601b80588d370ccc86d467386fe19ca030c0610f2518be1ac87de8bff012c66145f58676456a2f9c0770f5517760258f82899f13d436944b389f60d8436e44a18d020b5a22cc5ff01850ace81b86d50da212cc159874c88ab13f428744178a060d9c36e43dd8cce1b021e8d0390e890f1e2ee812e878b19f42fa431986ce433a18ac5a50be50c3e2a087688507061c0c988ea849708a4125426390d220e40c6881e84970ad45544223803a43420e7c121023e23720a4c545071905161e2840d0ec503ae021822281a3012c03c405b80b60142066d0c70cb9021e0738bd480b7021c1838315019a03ac2ad8079043a011c0e482a30d3203440e7805a81a30f445fd8be703da2faa02dc4cf00b612fc07580790096010c20d800d008e08740de80cd010e1f140a280d1029234140b18c7a829346cc26784bf083607dc6118109236903468d9802b17ee45c45ea8c0307f22fec30d918d01a1051610e863b232a1792075c0cd010e0c1c263830f062a03ac0a28be517d621345fd863b0d261a6422a86e118160a846038c0f18061b2c1418b00828b016c04380cd01d6131c18781490f06340431d869308aa344c3708d17028a34320a4c05b010e033407584c7061e07c425080530c761a4c22a86e1199e334466581458d9618745d940eb84c62f945f381e517d5033602d80cd098e12fc287816d078d033602d808702e205140068079019a) (q (ReplayFast.packedGroup 6 0x3a34232876307e6158c2118279040e11cc6b386430cba02043e587cf0dee1c3400480ac8487027c1d783c30b22164c0fb81ef019a440466d40cd86fe0e6c35784cd063a131425e81b5009617fc2b08423220e1d8c74682071eca2e4c13c858307e611948a18cd719ea33bc121912b19e61ee432180cc8a37169430985c2864b3304693424b813e15d41d78bfd17e2108c746824b0a8619a4604424b813e2fc48838583180a0ebc74684650ec60fcc21182790bfe081c2ba8bfd0a3e146c28e824b17f2186c2398c090cba1f3c3db85c30649092e28f851d013e2fc40da85611eca2fa41d78e8d08ca108c13c857517fa092c3dc90c703da19745f682991811147e0da809f17e215847b28be9220e160c60284c506fe12f435784cd063a2e4c60681af075e3a3423291070ac6108c13c84731812190c32e87cb0dee1694192c0d11801092e8838583180a1d8c1f985ff040e15d45fe8145180244dc895409f86fe1abc18d84cd0d5a0c742628311097a0c5c0da83250782147c7b28b930a7a160c04f807500e201ac5f182dd048a2f6c5f48c0d0496301204fc325078206d428f8f65075e0ef404f8be9035e1ab4357837f0a7a160c60284c5097a133418e8b93181a2fe42b1854506ea3dac8388be308fa0ad40f68bed0d3a302432186770fae1e942d281179982300204fc1b506fe0c6c2668317099200fc70a81cb21f644d408b8029217a03ec04f451f864a0ef41e083af009e32dc5fc42a99a0607b4671404f8abe156c290854506ea0c4418b82a90fc2013c03a807700d62f8c5f48c0118122f6c2b59195180a1694114851f181a1a5c16991328a3f06bc32182b50a3e1c9c0ea43258aea0c945fe83af196f01ac7b44575836a155465b4325877e0ebc6a591890d2e35a47b58ca1231a44e467381af056a15d48ca8d65231e01c4838847d0d3a359c2a5837501fe0c942518456864b190c31e8d6d1ac21b2c2d28324a32b1abc35585830c6e18128c7cc5b19ce0c6c1888d65048a08a4554518d8d2e0c4418b910105b946261d78f6b1a0e0c4418b916d230b07ac67351338d5a1aac2c39132a2db44e48b685f2a2fb00bc09e4f658d5e1ab41bf8f648ca30a1432885be892b12548be45b38b66000c3d24f919d1a11d47c8517d8d5a1aac2c482d10d193a6e0238e9aa2f30ecc02c51758a8a0f0488d51738a82150c6ba8d55028a350a888c6af0d5644428b8c6971ad132de35786ad06fe32da872c043043603e48724cc18c7a33028b7c5451a61456e016854122e545161ff838ca287338c66d8cdf028a33aa660c6af0d52330289bc6af0d5218443098c0119830874660513389221a32898c3bb0782346a897cd31076a3042896cc0d1a8a0ed4697512997d2337c1da8cdaa24f25344d0d1270322061c4d05127942a066c4aa512389263c4288ad115076e0ef468d51159a6a0ecc68f51118b06183a883c6af0d5a06d41be85610a7944162b4856b19bd43f669c8d23076a2ff221ec5450a8634b221dc3f70a9210ec21e50f986761b0a87bc05d0ce9023e034808ea1e705fc3a250ed852e17a2873c1810e893e2619f84e71f11438e1ad86dca1bf13f41ac818082370f9408d50db8086086c0e585211249197e14c865ea1ab019c89a4c3b987607ac0f28de4a1a3086c2ff50c9843622522bbc5772191433e6a48940a1970d9c0c04d339a662c2a860c1e51bd542fe1ff820914a142ce6f286b31bc142a61b98f7706b61a32852cb130caa2efa850c2eb16153d4e7a98ddd1bfe07946f74f53a14207c40f58f52a1433d840f38fa0a11b3f8c7cc81e51f8133c600c8cf0a0df0cdc73f8372a0d70cec3604f818ada3e0217dc26705f5419e2ea84eaa0c70cec5f3505b86ca414a825cd73037e014a670c57d074917362e68e5e8eaf1a9c0fd87570e2130be35b8655218129b61788c2e864f0c9c53645db8682176a230c10119c109d613a84609fc30d247f0470386561c0a40dc193033a206a823c19d12b540ce2498f7a9f9f06744a54a6d866229b27cfc017001a03020efc1b703bd3e4623982a29f0701cc8734f7b80ea0eaa7bcc017001a02e27b2c58b0a793d7e0fa81e71f5d080e10185ae9ea337dc1d98df89e933f241da8fce8f2f1e5c1c94f0f8d721f9c1a3875b06d93aae2de8e729cff0c2c18082a0822304440944a6d866a29b222ec5051cfd049622e81249d33156c2f34e958ec60e4437d855d054915462a8855505413a0e2a983969683269c5a080a512451e5e02587969cff0a0c137c5050ffa067446b412584de049272dc52122f9395e3ec8367055e06024a6c193035206744a64e458ab20e4270ac06b011f00fc0474295807e2f52148c295052131c670a8e571c8a07a40fa8c709caf38540fb81ed18e139166ea81ef1e91385670a8e4503ca07c46384e459f3e079c6fe4e159ebe3d440f58dda9beb14140d486c5033a23823cbc33d008a01243cb431386260c1415348f58a5a118a44bd049112e0c7a15cc3490571201e28290df032606a447a4665802e201a275c4eb0cc937b67b186cb1ec9379e0b68d5f0309376682b820c9a430d3419586a71a41374e2f88331228535ce2ff8a191adf17a40ed4cf9897e33e402d4d6b830e27aa68bd04b0d7123fe09a88fe81b7345c06d853c9ac701b40a54d5f859a0c7a611cb5518462d5a325c3671826) (ReplayFast.packedGroup 6 0x29cc5b3821b08410a6e004830906221aa43558b7d16f61b9c3598b391ace059e34e837280c700ac00280631a56059c6608d7082cf15142b980090c3e16543d787ad20be42b40308ca9006e3014017915b071a30e41f98105043602fa08dc6af0d5608f462c40638ae6002435786ab0c161f1c30282270b0a018c3d6811b19b615142ca861f198233aa08dc5730012046c2ca861f03de393c08b406380c6046e2a285410649018e00490ad00c218342b9811b00c607b40f781d50aee19c472784cd097a1aa43558bf117da33043d5869d180210845eb8ccb07fe2e6208dc00919b6324c01b8be919821eac6758c210c3e08548ad4037807e046a015c005011235b46c08d31198235ec35587c7001200ac3d58c3f07fe05243b090ad00c232c401b8167183a33da0b3c1ef1822046e083876a806f1abc3568015007e430c60881ef19ed00ae01580350396086c61f400582ce00143098619198235ea002c089000a14840b385730cda002425e86a90d56132401b843d0d4216543d7905f202e11ec08d86cb16fa2f445df84ad179a1bcc5ae82f5162642940908c86823736146989179191500de1cd8089000a14840b3866d0bd616342b980090d5e1aa46bc869d053634c46458545006e16543d787ad20be42b41c6806107e632c42ef80731af60ffc61f811b18790a6e004830906221aa435586cb16fa2f442568bcd0de60dcc5ae41cd9a1607dc6004167811235b40b38d670b861b2c30a859082cf35b436580090d5635e434e8c7d1a0e33046b0861516fa0f940b18bfc800b022435786ad0d5606d4002853d0446059c0e68d6d0a3a170a0e6c57306ee002435581cd0a820f8a0e6c69d039a19bc08b41cd802a466a0b3c1b50d5a1abc29e8015039a088c2b9808906ee0024355829b087a0f8c0b3919b022d059e355800906ee15cc21e83e30cde1c2466081668e131aac46781ef0d960bc48878cf687c7184c1f184a5112519be66081f71a150a6e00a81cd04f200246918d670c8608e463e829b0b8733046b0429b804e005400485c30536224a002c0890ab600140b386130b8718546b641678112358430c8d7a800b02242af855b0a4e14fc2b98009036a00146b08d271aea16543d787ad20be42b48bc8061046e32046528c5f008e043c0368029013230d401a85a908ca4272002c0890abe14fc2b98377001216940028d231a5a165432187af0f5a1e9485681af00c208dc66d8c99189e08ec49240058112157c33684250736002426284c9000a126c098866d0d521aac252849f09461a845be8b7b16e22ddc16f8f4f0d9a1b2c26d850919ee35b46c2879d03de119c38b8166800b157c29f8089001200146b385910d9635b22c8c6a90d562f4428fc6b31ad900162d2857306ee1aac2ca87ad215a1eec0308237000a1bdc3218cab18ca01b428f866f16fa0c541f282271812422c2a3c1ef19e5147e5b983a107ca3022002c5730b2a1eb485680050ce90f8e30985a50ffe233c45f866f180d02261f180888a3b1b2c30a88ce81fb01fc4964089811218fc22b8452811303fc00484c506220f42041c0fd07a101ee3658c0480130ebc00480830112155403d87630d2644b428e854708e6147c89785c3180a1c2460085910d323022384c6af0d5218e42ef45918d9616422e1c083075e01ec3b1851d011200242a3912f0a3e15542398693225a1abc35483b51a561b2c2e18d2d0e12177c69385918c2a1642384c6110c72164469345c38d3202222c8c6a90d561acc2cb8bd08a8f151c1dc83b51a3d151e5fc83b117e1147e1d783cd0111147604183af00f61d8c00480890aaa1a4c89686af0d5a1aa435581b517ea346c1df8d3508e635046a386cb0a3a15fc29e869922f623546a186b31a79147604183af00f61d8c004808917ea44a434f81eb19fd01ee044851d08460ebc746910d00f5147622b808888e715e471d4457855a133425e8cc121921082156c4cd097a106c075841880f70c2418b866900f50226044808300120ebc87e8bfd1d1a11d40af8c7c81130024041809f075e1d8c74684a90111027e8988bf507662fc2044c0890012020c04f83af02060ab412a8456855b02240048083013e13342628311097a17fc6608421109a40e4125c7fd08ba23e20a2c1ed17d9040e3628df5123e066c475409fa1722fe41dd8d348113002404190b9075e1314188809f07760ecc5f8808917f1027e004808321720ebc262831117ea34d41e08d1b011317fc3b1844501fe094c81c912681070c4404f8065098a019c0c2806900120ebc18d83170992051408182430106155434982ad05ba126c122824b0762315c6718c9d0112354a125c31b06220914262818519b6313c64c80891a55090e0168762810744540414103828a002408185550ac2445469c41038012040c69e809f00d2337c0328c53028a34d401f83af099a12f40e582070436107c614876307f603a404b91151a3634e401a8693055a02b46a28d411a8e1c2411486170b4a1eec7c04145875e1dea04fc03f075e0242041cd230762352a004c3af001232dc1254009813e15d41d782431a461d8c74680d1005a3584004854708e6359a016c4cd097a0344868841e8013090c2ba809f1a4615841d78083186200b488385831aca05146b085a50bfe06d47b28ce7035e13141bf84bd0d5e133418e8b931ad2))) (q (q (ReplayFast.packedGroup 6 0x12f42648f0d040e0a5463080e9012e02b214ac0fb07d20a5218ac05702a2001415683a91ae20fdc3108b8482a3001402b82ad062a0e840a883a91ac2186c5c28005055a015c1cd8315074200240a883a91ac2186c5b683eb07f2022461a43a98d5e1aa468e43a1800a0ab40378005055a015c320831580121abc35681b50aaa0c5429e889111320fdc1fc859f0d5e1aa42ef87ab18690c562aa80090d5e1aa42cb85df02a21eac61a83f90b362d820a8c3f70c2e2e1202bc005055a002435786ad0d521aac0da80571a46155418a8d270bbe18b46958d3102a214f42bd85991a5e1b2c5b7431580ae348c0028d1f0d5e1aac18a86110c2e4644695431580ae348c2aa80051a3e0ab400486af0d5a06d419283fb06290c965c28b611132166429e43158f56309a10ec60502a3167c4484057800a347c15680090ad2015c62790f70ee61ecc0378e591a4d01be35786a90ab608742f3405780ae33ec0fb80bd17e1015e2b4858f000a0e6c00486ab017a2fc41f5805703de19d466d877300de0ea4018823b0f6634bc6958abb16de17c4365916f0b2902f601f87948113086c023c10102a100de01a914480570fdc1fc8c8101d6305a002c00507ca0c941d085430ad20c540448009187a33040e686b30c3e16543d787ad050a417c3e690ad00562fb45f881ed22f22fa45ef8047006e16fc2898519040e196413c81c6806f00241f983ff17ae086c08286ff017a2f6c3e28237180900ae19283a10a860c5400481f703de33ec66b802f22b60e3461283f30436041437f80bd18961f1411b8d0e800b0c941d0864f062a0014044802b0d420024262831103ee07b48738495006e2fa2015c3110012131468a90e7092a00dc01543a1862a00140448d071ad20a6c5fe83a1092a46121d0c29b17fa341c0ae8ca086d718dc08d4325800a02241928d670d1e35a2192c315064a0c54002836b0d1e34521b5c1f705361a3c60643259a2207dc0f68c09064a33ca18ac0050d3a0c5434b8d82862b1a74002808900121a5c6b48d2f0ad210f414d8c0d1b0e0dac2ca87af20be45e488d8c8908ca3a6c18a436b8c3e33041f04315853630340ac8cae826b187c6c3407b8c3e1652003c43d0ad2440a002c36b00f60014308857301120ddc004869d07ca0c540038bfd181215142ca87af0f5a417c856917900c22f7c5f190171d3611941f14007800a01ec1b58315089211342b980890012001c80b82971e9a14fc2ad81350b661ebc3d6905f215a446c03084651d3632948ad821b183504d614b8f4d0d3a15cc336839b0012131418884c91ace190c1d0849b1942018423f87710f2219dc0c08255100e04d2003c00500f60dac18a869d011200240038d6718fa152c321805908ce1d9c86386571ada1acc2e1400780ae15cc0048545000e16ca18ac3e50d3a18442b980890012348c5f8843d0b2a1eb485687bb00c2326469881ef19b63d3c16480730b0a330483d8d2b1a4e089c3658314874312ac74d436b80f6001430885730112002425e84c90d3a0dac6918d2d087a165432187af0f5a1f34856806119320e84232847b0cae405c2ad8d270d6634c21d0c03717e23a6c0af8c7286d71a742b9800906d600dc1d085450a3a119474d8547181216cc3d690ad079116ce3088591801216521e4c5730791151e2a286110ae6119c2ca87ad215a0f245ef451d87421514308836b006e1a742b98377001212f426483e3202e11ec28e8c0917be085402c451da23616448c9876087c70024290855b1e9e0f8c2a38c0887c7151432185950f5e417c3e691750b520e2432b85b318010e86044836b006e1a742b98009097a13246b38bfd0a96190c1f187610ece42b486383a108fa14742c8847b202e156c6b08d6d0d66195a2c8c4af00fe113c493451d88ca119c74d8c7c87c7152c0048059223631f42328e9a86d70024158c4c50622439a03dc3e3000a01ec30880890c6e35940448d6d1a0e15cc36582b1006e2ff40f5836b19cd0ac6683866d0736131418886ab062e1324650849b05ae11fc1588b2e86d702246608d610a9200bc004836b0eda1dbc82f87bd071a0c541ff822721b630c21b5cd6d1a0e13341848311097a1aac11b8c5b01fe1bfc618842106d501ee1f180050c2215cc004854500f614742ca87af0f5a417c85687bb00c2325401b8bed005e07bc66086370292335c6858d0f07fe0c54612822721b514763088573001213341848311097a1aac0f681f70b2a1eb485687bb00c20a6c5f18be9022e330431b8c11180a08dc18a8bdb044e03fc86d842117ae0dae1b9836b168101ee28e81f7053618dc03d8c108a3b346436586371a1d0a6e00484c506220f9414d43e38112348c67d81f703da2fc466d832587ca041c047402b8056335a14dc03721cd018e0fb8d0e805707bc5f64005800a022435486ab0056018c6918d651982358408d8ce705360f945fe832507c61a746b386b317a212b42528bcb178a1bb43388b5b05e62cd21f1c3e319cd0c961f28bfd064a1acc6b3869d07c707ac683432587ca2ff435486ab064a07ac683869d1ace12b45f584ab0dea2f045af807f08ce0bd44a18c7d04a63d32192c6eb0dd212b48678b570882094c452429b9ac2002418486a90d560a6c1928b7f0dd61ba459d8b7909463ddc5ba867116390c9600484cd097a1aac37185b70b6a) (ReplayFast.packedGroup 6 0x18e1e68cff0afe07ac66f405d80ae0024262831107963dac873404f809e015c02e800500c60a6c5fa406380c24654602405d809e015c002805d1a8207bc1b58cde80bb013c02b807b0012017434e91951afa018c30f8d8080c7150403181ef19dd018e89c82ab059635fc2b386430b2a1eb43e083cb0cee11f42f9405d809e015c8ca8062809f015c02e80ad012a159403d8613009e046c82f83cb03ee01ec2a08009098a0c4467d802f006e052461283f321ca0f4208dc5650c2615040048292809f01ec2a0800905262fc403d85410012417c01b8bd7009e1eaa02ec0ad012a159403d86130a82002408d87af20be1a7402e81b117e2302401b805917ae05445ef41b18d3a417c03d8541001207bc66d8cf3006e01646108c6f02a3086c876411b80f615042c840ad812a159403d86130a8200140048d1b17ea02b410a8009006e30a410d865f0bd2350c14b805918e902b60fb8cfe812b0014030810707ca023e01f85eb00120c6c188808f17aa337c629824504522aea030c009098a0c44030404f8796013a03dc00500f6330469e4083a322350203dc5750b86330403d8c01001207340f78ceb0796162c7a782b080f70f3c0838e1480c30f3c0418e1480bb0f2c8804057855a015c0378d4e80af015c68f80051a6a15d46a58545001201746a980ad061d017602e8d03000a34d42ba807b1a9501760028d350aea352c02e8d5500ae081c68f8bd300121a8c0308ce3227201dc15582cb1ab202543e28d52812b159c321854506ea1694309830f21de1ebc3d686cf0d9a0a1482f87a50f82146c2e081b1000606cc33b83f507fa1ad40f085a880c3001469a85751a9601746aa8057040e347c2a2800900c214840e280951aa61694309830f0f5e0a142e086b31ab902562ba8d4b0a8a002404a80ad8f5e417c01b80ac812b15ac35786ab0b2a18440f7860717f20924035808a80c315d46a5856b035e15141ba837f00121abc26686ad063a131425e81b51726405c29e8d5918f2160c32180590e3a354a02ec0051a6a15d46a581b50abe3d9434e82a880af001469a85751a960ab40048057185a01846a78d1f0a8a00dc82f87af00ba340c1878d5300f707dc0f68bf9222e338a030c6af0d523a6202ecd1f0a8a00dc82f87af0d2e35646ae856700f5015e0028d350aea352c68f800901d6010c2f48d4f039609e42af8d5500ae0a5c63c80070c3e357202bc0051a6a15d46a582ad02a1001e2a280590472417c28b8292800b00141568057000e01746a5854500c235540378095023630b402185e90396054414b8c7922f21d8482f90ad0f5e15a400486ab21ca315c11b8d53083a1f1a0a8cd0303ee02245fc411b800a0ab402b800700ba352c030806f012a353c2a2856900121abc355803720be1ebc08d8f4d052e340c0f68ce3061e08f46a9411b8a8a00dc82f87af07fe355425e86a9099231e423d846714ee2e2c2db8594812b081c02b8005000e01746a585450012353c04a8d530b4a184c10d8c2d07fe02f63cf8036812b001c0028095015b086c6164095800e00146a7820700ae01746a5854500121abc355803507fe00dc3b2823d0e1a338c0f78bf9017a315c04b80e7015901862a280090d5e1aac2af806f0f56353c61683ff006e1d943db8095040e146c6a9823d19c607bc0f68060812b157c0e59177007e340c0fb8bf880c32fe404a8d0280bb0014156806f0aaa001c02b800500121abc35681b51a9e01746a9856f0b4a018429e857b0afe3564671811b219230b208dc1af0a920ddc01b87610dee190c34c8d5480c3001c0028d4f00ae155415687ab185a0ffc44c405d8c6a1abc2bc86ab0c09001e00486af0d5a1aac0da8151000e15542bc821d0a79011e35786a90c5a177a003c15100ae011c1fb83f900ba184400282ad001201bc6b08c350f5643942af8c5f000e43da02ec005055a1aac1d48c350f8e1eaa023c15100ae0014156804700ba0ea46b0811b19ce152400486ab0f8e3dd43d5876d1862417c01b405d800a011c1568b85008e001415683a90c4218946bd4047800a0ab4037805d0c22054402b8005055a002435786ab047a018414a804721ca30840f780bd17ad011e6248c1503de086c0238bda852b15142b4910321ed01863548d611ada30c43d5855f1ace1acc5c3405d8c22054402b8005055a0e6c00486af0d521aac02e8295047a0c546b08d6d18b6339c2a48037047e1d84856857708fa183c2c08d6900c232841d0869d017a359c1f586b316c90e866738311062e341c16a81eb17fa03ec3e9431580ae00241e4423d847a16143074295800a03a6156806e80bb017407483a682a3015c00282ad00121abc35481b502a20a5430883151ae203ac2ad85e718720fe41d08d65079315a428843a18d5a0c942cb85ca864b167c4474315852a054402b80090a920fdc18a8c05005e0e3482f87af064a1554017861100121eac6c08c3901e6141c21d43259aca15a472c431580ae0fdc14a861102a200141568009099a131425e84c9062a359405e8c6121ee1dbc3bf80ef086d0c5630880090d5e1ab40da855506490a560a8800500ae0ab418a8d650aaa0ea46b883f70a92002435487ab187200d401b87650e1a0a5460280f30742318c7478cef03d6343c742815f19090e8604b8b85170e16dc05642958aaa1eac61c84cd098a)) (q (ReplayFast.packedGroup 6 0x3f12043c26d05de0a8a041c26d05de0d54169407b86b2410203bc5350a4e0e041be8419083608842f0406f86c229b2031d08f0a11018682780f1010e2f6202ec05d113a16f4430405d8b6a16dc42c405986b2398a02bce7f20fd013e1b19038808f13948b54043803a0054048403f8782311a01bc363030100d635584fb208900be1629084805b148429585e280570ccc2db84d70d7100263b180b50bfd001e2d38cfd0bbd001627390f88007000c2118309062e001c00283d71f21001e00380030ac20df400486af0d5a00bc861802b006a354c016830f01a2353a016c035000e000c21182991aaa00ac883802f0b1235642a1864304f21ebc3e6865d08ca00b415f40358056000c883802f0d5e0df435685612186108c14c856304f2012c004918307ae3a3423280351ae236046be85410d66187c2ca90d30a2900d600183d70ec60fcc02591830056441c01785890ac617fc1038009006a0f8409a85410a361ec42ca40358012000c21182990d5e0df43568561005e430c88385890096460c1eb829b006a1d8c1f9802b0bfe081c35580371b0a35ec2a1807a806f18643658b7d088e03f201ac6a90d5630446068c0519961b2c5bf402b8006441c017857f005500be00184230532034434f802b005e0f5c3b183f3006a1dec00191070ac617fc10380091822045c6048cd10d6615042ca87b10a2500d6001842305321a5c34f802b005e0f5c06882df000e441c1c280350b1a0e6c8b981ef19d633bc67b8615019900d6001869f0056034401a800308460a6434f802b005e18dc1eb8009006e1aa467b8cf30d66187c5bd40378d3e07bc015402f8006001c671824307be07bc5fc402b8006158480b80071a9631f414d815f17f900160028002800f000c2128005805a0afc255824280070014001858b00ee3b248804003800e00142ba8003009e10941568009036a00ac6918ce7005e15241fb81af071a1d8401b81eb1a0e1a746b380471aca010c2b8803e808f0dfc35786ad0d521aac2c1853d0c1e1f1c128851f1265010e62d8ce706360c4402e8d64807f348c2a48375007e35942d286f70c8645c201fc23f222100de00285750006013c21282ad01da03cc62d90e5186100ae001802b03de336a015c04f000e000c004917d20be1ebc0f781f719ae39642b3869719e9001e0028575000600ac6b08007006b07bc67540078056001400380631ae1001e0158d27009e00142ba8d610c3606d401b8ceb1eca157c6ba80772272162c844803507f230d402180090436071c83282790926124450d8297000d00de01580050aea35840f78002806b013c21282ad006a01bc6934035800a15d40278425055a015c001802f009e151484f905f0f5e0014001804f084a0ab400481f703de01bc6858ceb0d2e01dc3e283e11ae2159c30d8594800b013c21282ad000a00d40378d3c806b001468d80351a72013c00180090d5e1aac8be905f03de1ebc66f823d061e350201ac003000a346c017804f084a0ab400481b50aaa00d469e854907ee0e343b287b7007e081c0238d41006e188c6a340478c2e44aa01fc0051a36013c01a8d3d07ee000c01780090a920e343b0855506ea1abc35681b51e961b6c00a853d0afe025466f8d4303d60a6467f40378d5e1ab42bc853d064a227201ac0050aea346c2aa804f084a0ab400486af0d5a1aac0da80eb0752011c6148d4107f2351c192853d0af616648bf8d448007000c002857517ea3c341038d1b0aaa013c21282ad00121abc35581b500de1eac69e8c290a920fdc01b87650f6e00d43088617010500d635786ad225635042bc8635113a14f2001c04f000a00240018d1b17ea34e401f802b1a7a18840308c290e2a1d943868035000a00ac69e8069220a016201acc29006a0fdc07a843b011603ec6298097033a02aa030c04f084a0ab40444059809e001468d800900c100ae027842501d1000e0278425055a000c02c806f1801001e003802a80b300fc00484c506220f4c87d90e680af01bc6b04003800600fc387400380ae0dfc02780090d5e1ab40da8bfd180a2fc42a086210b060dd41fb853d0abe30240568bd7011e39643d787ad20be1f0409e80590712000c5ef86510a3202f45f4821b0bd20a5c0a240bd8b0644e403b82ab20ca11f424886771819023e0478bfc815b18842a0871520be1ebc2ca808f8ad62fa4031c0770f89015e027800900ae2ff45f8856500c62f5c030c0610e29018e0278bf107ee17ac21282ad00120c6c18887ab21ca14845ed8b61094a419403b8be900bb09148c0405780ae0172030d05f00c1017602e803f0396086c01f81cb040e1504027800900c6309c1fd807b861e1ec428d4063807e072c10385650a82013c00483f70a360a14030c7af1cb1017601f804f0c2e16940048d230a920fdc02b81cb0f56081c05e8c3080af01ac29087b4809f001402b804f00ba018c69c806117f9018e2aa857517ea0f9c2398107011e350202ec04f00ae01ec00280090d5e1ab425e86a9099206d402e8d1b1a720dd42a4855500c63a1434e8c7508f6350c02c84670ec2025429e88bb0d66351a04ac5630af215ec2bf8d411a8a337c2d28643035e1bda031c00500c6166c0028cff00f606d435686af0aaa14f400a86db004e008c11180051a3607ac66f84571d1e1eac0ef8c53185209241ff80e5101d) (ReplayFast.packedGroup 6 0x18bc0b686a9067617d41b9821700850a5627e821c85270d8c3ef420184021732142cc1f0022429a140c4fb21c5090e27d860a847f3524409423d8d8612dc25f86dd2092073211cc33f0cce33a211bc681096508860389070843b1394222850e842b15743634015802a225a09fc015027d078600a843483bf005430041cd802a0f120e5c015230d071600a85f8836700543c94141802a05020d8c01522d106b600a853c80530054014419f89fe19fc36c4189a0f2107c1c9415180820e4a0a4c14902a229442da8a5882a316f42db8af482932bdc52d85b91621051684b88fb030e23b2034c0f31ad6259a033cba9159217c45d240658292019c6a380650006334c262831103d207d467b8c110eaa024c03481070122357481c90f5076e439a033c00319a605146b681e900cd05266b681458d3e0192033d10119ed019668c800319a601940f88c1080cb019c0838d190006334c18d84cd061212f418b806518820794645829f19ee0a042308069101630fc1ed8d7b044a108485f8d3080cf000c62080671a32000c669814908c2202c0a240679a32000c66980670293079467b40679aba0c4418b846100ce35b41db83bd1a8e34c47bf916c80cf30fc6ae800319a60c6c2668309097a202c6bd8225083e08241fd8a7480cb000c66980651a3207c40f2814880cb000c6698065182207d434f8d6c80cb1314188913500ce024c3bd8065196206146ae8c6901761d148938179145210bc12c8a2a829330445278cf6828b35ec6ae800319a60c6c2668309097a107c61f822507f60824538413d86b6330a09ac7f300a5046e7588dad02a6370208bc01120b903ce0c9819d128900e60d6854d0072174a072c42f00c61c4206bc501009d034627d86d8802b005485b40bb897a1314287409f8a06426203bc35500ed0236177907e80f313c43884015802a0344456407785de168a02dcbff03ce07d47dd404385820c7a01ac3510ead009e1ad9052804716e43b4401d9c5a079c7d9401580b620a425184bf097a009c00e8539002a0bd41798277029e437c04f836f06e20934079401580b612b4021852f0a4e009c00e8015004600d41ac83730672072c03b8f4304b2077c2d08c7080ef18bc1ac84ad0a5e149c00e802321ba093c11d85a101ad00d641484ad0a5e149c01a85a104b2027a01ac4a3004e00740a5807700b6143427284e7006a100c29a852f0a4e14e4350868d21520d54181833905a6179c8458641049a023203bc05b022e143427284e709c6149c00a85390cd61a6419b807b06e60c2c653825504a6023202dc52f003a005402d85f50676001425680431eee1a6434e8079221e31c2030c3b70786381a02dc05b01ca142c2278023002a110c05d8449003a010c08d8821100201dc03090448237027c0cc816d101a01dc82240e588aa20a40c3884a813f061c0cc880280b7009c00e84a300b6142c04f816d21be41140a783091eed027e02d850b095a010c2518117004e00740a5874500ee428c822407786fe0df41888309013e1a7c1b9405b895a010c29785270a1e13f43a285a101ca016c21380771131045e0138015095204a2073c69d0009035e00e8015011631c2066c44f0a1d030626d845b024230ba023c35f030100d601a80c101a222b42218631008d030606680e701ae030440781991045030601a80cd04aa20a408d8035019a149c00e801506fa008c06080e70c6a1f140e58117014a04f409a83f7028904f600a8527039614d42f3802301820df409e8e72822f005429381cb0a6a179c01180c106fa045c40b88050b7a04f208dc03501a222b406686310be90336442811b019a1a5406888ad0a6a14bc7a1860e819b034445684fb004e00740669198828b39b473281e91ca904f609e814503d23dbc1fc8e5c828b3ff41fc8e7a827b3eac1fc8e68826b005429381cb00a60df409a820910b20ffc7d481e91fe504d673381e91ce1046e0d2819b1001045e4008023002a02ec40b880f0a6a149c40285e701523aaa073c259006903767e98fc707663f3206bc637006903460ce8828809f035c027405d9a2e452201ac05d18ba009c00e813d09f60334212915d006a011c02d80dd01a2208a06ec425008e061c42280d1884e039a02dc82f030e214201ac5350a4e16c42ef84e500b600d202ec05d233231741b38503004e0074068405d81ba0172073c4ad0e89037629a813480bb051408d8c5d00ba40fc09e405d8a6a149c2f08ce50d56009c00a838106fa04a408b88ad09f6052406e90450842017402840dd8a6a149c2f08ce5003a008c272850d00ba39cc77b80dd02e63a8c07388008293009c00e864b21bd017602e88cb10ca16e4450414598ba045c25488ac826b14bc12686088237317408d81350a6a14bc12986091e86466209ac8290a6a31742978609048e04d466e8189033e210a09ec11b18b904d60cd8808811b007400a84ad011a04d43a280e5085210c444e4135901a2054407842701c9027e04f90fc823722b408bc027003a206c28180cc81fb035c50140f38a6a008c18f8253040903c61028d5681cb0dfc1be80e522ca0ecc076c3bb1c1103a6349841681cb0dfc1be8fe7007e4012068c64b0301033632590ca817b06fc00040ad86ce457a055c0891e9237f204ac6990d3a37f2043c337010d023e1368361094102267a883bb0782))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac7dd4239869208aa11ac37906f61d420f0c62b0f8645220efc9a3134a1b8c4d341cd89fa004c0c041c5881a39120ddc2f51a0a04aa09fc13f023a04844d6413f92fe047c5774013802604fa0dcc01303c106de00981de836b004c0e641b3802607120d8c013036505060098140835b004c0d840e1802606b2014c0130051037e27682fe81b71a6415240cd86a240f2045c4fd004b139c066401da2c2006e00d8fb503ce38ba00dc1f503d237ba009c013003609641b0401b802614dc2988529036e06d400d8361049a094c30488af0116009402d82350bc2168411f83890c2e110400e8052811714dc298801306c209343048253003614a407d82630bc2022c0db90351d5a0ab47e0408b80260d8412985290a6e098c2f08101020e0e24045841f0986143c06d83590561036e009810701160d8412982630712040429485370bc2107c261850f01f640e4158408b80260d841298263071203ec25b84e518fe0ac2012c26306c1008607e825c803700842988529036e006c0dd81b5004a08e406d84ad058a022c2d08337053e44d46384025862a0f3c16540218472004c29b8531003606d40108025049a094c30484032132030c1cd84c709fe03840dc833706e2037c0838001037e21ca06fc5290a6e17840db81b5061d009601280de862b14dc29885290a760eac44388c70dd6230a06dc0db0a6e14c4294853b118e231437188c281bf14dc29885290a76037c44388c50de2230a187c2b11ea50b7e61d8fa71ece079c70242b185620b7c41b818d10390b7e15883e30b6e214c0c6830e85630e14460423f836e06d47e08f9903ce38f211ac1b7036a3f0c7cd81e71c7d065619984b10b7a400a02dc05b17fe3d5c0f78f9281bf037c44486ef1115037e37986f51191036e06d88d10dd2232206dc6ef0dca2332009c8110026036c0cc881881b7063c408401381b6004c127881106b2006c01080df0fbe22a40d0882481b70c944084013915e004c11a88b0818f0e0c268401390220694440801306720cdc1b88235018e14dc29485e1036e06d416f908c818f1bbc162823e80270dac06380130a7614a429b81950a6205b406d836b10220ac46334195832a08d429b8529048e17841b4816d062a01421b4c0c706d6004e009904885bf16dc42d4195818e20441b9819501163522063c36b0a7614a429b83590a620d5c06d835b06aa0da440880c7031e06dc41e82df1071031e0db887f10aa21bc06381d31d410dae40882350a6e14c429481b70a761b8c3778d4901160dcc1aa835b06b20d5c43f885506d6036c06381d305ca3a72045c2f50589004e0db8013003633dc1fe81e70116304221ac4fd0886143a217c561202d107600690708817102c202846f09a1106e008800d029d10661a88dd2804b0094162407b866e01ea01fc3bd007d0bee17182fa80f31ba403c408d86aa0232047c2f1011d0ffe0018c8e87fb000c669402b8dde00aa13ec32b04f90be6622891483a30be40e842b38d4e0aca1fcce450f2d0fd6199878287d30ccc59643e78a06395a148c00305210f96139864c871b0d6c8af41b9837206ec355835b063d0dbe1b2831e86d721b443586e310dd0da629b853106b64362131c33b0d5206e40dd838d115e08d4126835b047222d429b853106b6181c1b581b7036a0f3c13185f11f363f0c0f2836f1fc90b7e2f881d31f8508e61b4823905be22241b583e3909e063441642df87c608d416f88410d5214dc29481b903760cec368835b047a0c7c3488bfa87c708e437483ab06d621540c6883484730da411a86a903760f8c1e78887067609341b58f7710d221f46a68cf920920d6c463825306de217411c8d2110ed0f8e29b85310a5214ec1e788c286d30da445742df8a6e14c416f4369846a14dc29886f50dd60f3c46382df06d2210211ac811046a0f3c0d588a8846b22041b583cf046a0dac0d0819510310eae1f183ab11110f8e37a86e911190f7e2318f5887b711bc1c143cf9f120b121b5c16d0d520daa012c4fb002600940dd81b5095204a41e786dd06020a9e153869d053d0f3e34b868f05490f36227913c879313c436a43c58d2e105a1d5c6ed11990ea63718710874f07ec85843a183a60ada1c4c38910c6217c2da88568737218c42e86ef10bd0e3667c831e87130e2446485b9113d0e262de85b711350e1646285b710b90dae1ac833b20910b16009801b095a02442548013004a04b425182c50d3e1a4c1b583819d62046c0ad837f82c2369a162c01b0a620d8429484a90026009409684ad072e128c1d581b7036a0dfc0a790df0e8a0214638869705020e04162887110f2313443a438190f622f462688b886ff0d840db81b506fb0bcc638436b836e006c01281bb0296328c0a74361904a066c4404325834a220218ec4ad072d0b2e18e82cb11610c7644588890dc6223218dc1bf1f310c562db8836861f20c42db881c85df1b8c81a42df81fa182406142d38ce20aa2165c6e70de22332162c08502420bac6d88daf1b5a0ecc34f8db485770aec1628eed077e3b92162c3b507723b9a15dcdb11b5e0ec46d942b1908e031c43342ad8452219a154c26705750a8e2e482a30dbe12dc2619061060a16ba151c301061a418414dc4bb0b5d0a6614c8dc71e36058c75a4299853236cc0ae8ed88533055c0aa8dfa842f0d6427e8c4521be) (q (ReplayFast.packedGroup 6 0x325a28cc51107b913be0ce81a704aa095c47044d58caa2e4222cc11f160910ae0ce819312b10dbe0d4836e8743116440f436f834e0e841b784bd0a860674473819d0a7a13bc011804309aa096428c85090f361f9c4e284b112c50e861b784bf0a7a0de4011854109de064c0ce84d50a0a235c03489490656093412c894712ae07ec21585b9037e4164284409f827204dc47940438a060d9c6229109140605b4355833b013e1b44120804286df12f429e802307420de412a833906b6064c0ce84d504a624d446e88df11da235c277813904ce10ac0b6850322123114284814f0f32044c3a0836f067a14ca1d0c53d032606741298c1311ad0cf61a483a0847b0cf4355866707ba176c2e7823c8a7b06a429e43a185ca0e822a4c6711eb5151e19d8f768a7b14f422a4545834e239a29ec53d033a271a29ec5430a7a12f40ce84ef09aa270c21585090f3240dc03c824d12e1150e011819d137d15060ce819312a514fe12c84be8a7b096425e453b805629d2280c6ed1765118649e86e9033a23b2027c6ed1235008e0d3819d11ce1184280804f004514e626386f313c514de4f685bd14751186230845c8a5f2a142da8a8288c306a40c984608a3f1bb437a8bb2898f269437289a688c328441268022885b04840df8ecc84fb1cec82b827d0e050dd60ce819312b508c60c9894e804713341c6802280b30d248a64023804608c402c819d12dd08c6011819d137501660118059045f06740d388e480b3008c266819d00b21ba412c89b680b30dd42668059018a459c1a884f10046096423086d50ff21ce4129822f0462074c52f43758046018e0c98a1c8047008c0ce8970804714bc2668455033a0dd44e3819d0326018c1ac833b04a6196c2168d290046141c374805312d206fc4c3402389e2270c4b1842b0045018e26a895712b610ac03c86e909e2018a1bac1a7033a14dc8b384c711be23b447888ef06920dd2263c19d04a6271c28f89c3138a258c21585f1098d14de0c9819d12ae256c4ac842b0b6a1ba427887688a6b0964299c19d034e236a298c8f10dca23ba297c1a7033a149c473452988ba149e12c84cc8a3f1b944e2451d8b723e5a28dc5bd17a1146621589c280ef01dc095451785ae0c0c1b945158b6a16e44f745138b6a16e453245118616325a219c0a5014e258a216c0ff00b10a36196828c869b10b421941cd86be0732169c34d05a511ae2359094856319ec1584379866e0de2169c13905a513fe08f8ae8899b06a425e42638652098a263c3330f4112fe0c98a10897b06744ce44b5953216d454d44b3927224242f8893c894b17c45a443ef925e16f4481420387de080a250d009203a0ecc7fb449b869a126a0a0d1530281118e23186a082831cf4628814089370d44482444188823c82247c4b7091d050639e8c030281125602984951bf6079c7ce449583e24302248c6b316410ff63728b94847f08fc1fe8e0503de3e9a243c4b709861082146c267023a0a3222bc4571699120e37986ed1769120637a893888d711ac37a86ed0de62f4223dc6f3176111de5a484738dd22d32235c46b0dca1ba45ad446b96ba1bbc5af40b7867a02da1fcc3910aba0fe2232d0210c26409a0e7c1cf11d204744884433927210ac497436f8d5607f41b742238d161a1c11143fd87fa08fa216c433085a2e12076d165007e03b47f344638a4219aa230c5f11709117e22f864c827b41448ac813c86eb17c41ba44578dca2d2a22ac1a7033a239a096c019001a04b2220c1551dc510f673c8e750d9639da21dc5db036910de0da905a886b176c06184170cf206da08ac649022a118a20ec6f5174910362928f8687cf17c40fd82b30fc90f3e2c98b6884ef0f9c13b400b80160f3a1fec1f7199d0fd61098219063d0f9e29685330c121f621f2c5b50b6e29e21f1c5ab05f1021e0498c708073021c01c43cf810e1d4a005c08700150eb604386f8875711dc0a5439b926a06644df439583f60fd215cc26705710e265f08de7003e09da1c2ca7f037e2bea1bdc6e50dde2f1a1bcc35b20810dde37486e517890dd627886ef0c510dae8a9907b00e645021b4c0771f06023204cc35f039a02643ef43198b0e0c621a0c341078e0e44722855d0d810d862ae8390810f209c0ce8086863341941d6807106310b16350859d07ca0382158c27323150a8e2fb82a2828314040a08184853f31c412b85fe819b07ec06642638f4612c211ac0d501a600a20bec0d502f9021e455882706d2021c11a84f7053e04dc1b584dd02d20b141ba837b06ee120c15887890d4a1c94469826308d10a7e27b836b09ba0b141bd8377207e0a043368481053e1e2211ac849010e22dc162836b06ee437c09884dd06ea0dec140866d090e1e243928384810f0b141b5837506f61a9c1b484f5104e05a426e83790f020e241b0823508d611a409886710232048c32790df107e021c41d4389830e209a1c2c11f08d50de61bd83790d4e13d425a436b8952228a11ac37b06ee08d21b4c4a3114d0d8635384f505610c960e283d90d7d0b16162888285630dec1bb82b0862b280c78083e6836719840d9430f808a1c8217fc3a520e214840068394846b08d46bb419f81a2067c73742cb883a0e4a162c19b104d0ac611a878909050ab62728434853f13dc0b582350d4a061c41942638c9e001211fcfdd1c6e) (ReplayFast.packedGroup 6 0x2ae12b811315022bf412b825904a2006c5c1832b037602ac17382010eb61f9c0dd84b11759051e0dd8bac8227006c12c8113168d050e70d8e310766383a089c1bb17ba2eb2078cdfb1bfa0ef46fb40ab94d606fc5358195167d00be1818f08804337fc0af8edc803703c400d81f703d644240dd802104a603f42f288a5140600bc7a58e8f1ea500be09e802f124a14840e44021803603a400d81f703d6008412480f12212044c0a180ab03c61f143ec40ab803644240fb81eb01e200840898143028e10ec161836702da1aac638842307ea0b343ec8b1b01560fac5b54113849207dc884836702da1aac1d18c7107ea044c1668276858703fc5014241a2120d9c0b686ab06e2280c20b80c3040b09046af4021803607dc0f5802083ef03ec50141eb80361c6420b825104b2095c88480f1059a1f441b3816d0d5606ec63881c9038e148c007820506860c7a078c3c50035009e01381e903ea37ca013cfb703ce38ca00dc9a104a6006c3be80fb020e32fc013401b9342094c0788f4b003606ec12c85e5114a09347a9857f03ba24942a5413d8a7604f40f681f71bdd04f67da81eb1c5d00be017813d03e207cc717413d9bfe07d47ec40f1803606ec4d0825904a622942f2824d197e00bc0e481c70a420034845853b05d61422017cf611f1607dc6ee401b8d3e006a013c38d0001006e0dd89a104a6093412c8cbf06e222942f2801b0efa03ec08380010d1204f41c6814d11fe000478b81e91e75006e028835b0d56006c017801d0392071c2908523001e182410282c3004d00be35587a7005e009c2d690cc803701443558c19003645840e481c70a4a148c007801101e114ee7ec8dff03de3e82299cb0d0b6a2c2a28ccb57032228da288ce9715da19aa277ca1f03222cfa0cacab716ae07ec0ca4499801e003424c44b7801e30aa21dc2eb05da2baa21bc10f218906ee0dd825306d90896722822485c7074c15e42a389ea14ca0dad03b00b1032e27685d50d7e19845f383010bb20a8c0da85fb01c103262ee8d6e8017032c064800a83770db412c81ba85a713d41698671027213ba0ddcbab03760db417a833b0cb6199c28c4211842205940ad8dcc842338040ac8f1c83770db4126836d0422295c0348967096e0474305843b152e151c531826705c634345468a6306b2291c0a081d31f4606ec769421186da10dc1ac821102cf13b419d81670d8510de1b682110a1210dc276833b21fe34140958511071a182c21d853a8a23053447f8d09037e3aba13ec27d0e6d08461b6824d042114264ff818713090846540850906da182c2a38511154225d45558ac1023a02a410845118a8e2ebc2888af3136a2c7c0b48d208a232ebc353854708760cec682812b1a52152457e85b916660cac1338d0919061444054913a8a932b9c29dcd09037e3b2a108c5b9042114464ba898513ba34844ca450986da12dc208c4111451133e1989150887710ec5d744b7871a010a24dc4ed197510ee2f88aca886f151c1b6c2fd168d08061b690af068e2b720dcc4f9178506de1b285d9086e06e4181843b036e0804070443b8cc2424221bc52b0c0610da17ec19b13810a2626c812305110af627c8351027619c469b82bd0ff20bf47df443589ce143a02ec5f100b90afe2518216844b0afc11243fd87e219121d4c35108690dbe8168058869b0dbc21d42fb85f6260409089b285f7047408f8af080c70dbc5c4836f00c606a40ce899a845f0dbc59e4063845e0dbc0118063069a2e040ce898f136e01ec37482fa869b151c1b781a9033a266c1b78b8709360dbc11781a707fa13c426b84b707520d34284879b0fce00ac12389008753135c278890707521fec3bc834d0a1112de129824d096e01e455e44b78fea1f9c29d449b86de08bc5c2443b833a26c221ac5f10c4d0ff637483fc87bb133c09c8548845f06a41b7819d045e09644cd42fb85f6260219fc3dd0cce0cfc2e282f50a22196a031c06306df06a41b784bc86eb268c37789a486df008c25b836f06ea126c021853f047b030c20b85810a060cec354835902da304c11e843b086a44640ff8be120d6191c6f3453f84a6010a1b7c4b706760dd41ac849b06de008c0ce81a706e6159417a82f30a9a094c12689c30dd225ac4c589990a7e25ea2a6c8f10dd223b229fc5b90a9912de1ba849b06de06740d384b70dde271225bc53f13be23b488480fd04a601ec609813112ee25a44c38b270b7a0cf2215c32b17220b8c133907686eb0dd424d842b129a008c282819d0326092c2a08957049a094c4a380690b7212dc1bc894b0a9a252225bc33b0e9e2fdc87884b70cc6447c8aa442b89360dbc047c19d032610ac377895680df43c40378a27011d15964eb86e913a50dd61b7849b03260dd4374855f833a255a2adc3371eed14fe4f086e513bd0dee1bd86e90dde2ed21bdcbb10dca2eca1bbc37706f62f2224dc49b0a7e12f42aac259074114fe29f845c8a9b04e419e454b86b61a047bb82f318ed14d609c8137140114ce09c867120850cf60fd8267065606fc19e8dd90e8513be82a9042893713bc29484bd004614cc19d8d0504b201ec0958d29033a069c1278f7711b223c449a81cf11ba237c29a849b0d4e0cac0df82d304ce07ec63691208a8706fc29ec2eb1d8114ce1b7819d034e0964298426d867e199c1ee82f104da))) (q (q (ReplayFast.packedGroup 6 0x2f9c06f8ec502ee0bdc0d182fc8403066c1d441418512008c100814101be14145f38177a24e0c0c34e8684828305040ce896c8283141489380cb011e01e4144802304ae090416f849f17ce037c09583011d8a050417b82c714ba05dc2a142c78256111c283834303a63b42145c19d05f908be19581bf045d0a2604780cb032a1bb40d189d6836f02b48934195811e2d12097c32f0515023e047824d025e065437a8472832b06540978501169104be047824d011e03f409781b70dea120a0dbc08f01fa04bc0ca846a825f023c0ca824d051206dc1a6408f811e0c6c0ca812f031b06741638986825f0c8c0c6833b1eee04ba17ec12b13a212d4090853c825f0c8c0c6808f05fa1ba40ce833b12f626641a68139078e04bc4b585b106790bf6191818d06763ddc191818d1a0a023c0ca819d13c22c9c16989cc831b06541bd808f831a0c8c2a3808e831b0634120831b032627f20c6c3e305fa0c8c1ad808f18320f8c1298441095e06347e744af8326252a220c32306760c6c6948d0502561102226c4ed1cd5110623e814d01e6074c0df8ebf02a63c1a047c3e3032a023a1f1c323032a11f429f837588821bbc1b3c19d13890a2e0df81fb0d4a0d2413382e1224a1acc14543238646065423e8505224e0dd437a86e9033a1aa44d3834d1826140c06183670fba13b41f14375833a06a44d14323832a0c8a144c3750dea1bcc4ef422f84ce0b84144419584b20654128831a832b08bc37680cb032908be100844d20ce08ba24dc17709fd1136257844d04ae141c117819d093512be23e8505095d0d0e0bb819d12f9080606582de82ef0474090899e8197032c0bb894c81970804065834c84030d0c37982510636066c100895886870d0c065822e8687094418d82570686284412b81128403095c10043198632105a25ac4b512d513ce2938441833a270a0b3c167069910b6282912708822522064c279134a0f1c833895d0256267c064842c89e302a44e344ef87e20be2252c4a5169913662528ab288d70634235434784ce0d1a02ec6e300b913560c9855e844b0e6411243dd89ea0f72267c4dd18d5032612b80c887af136c26a41b989e606e218dc279063501e613c8078864b0f5c19244c78b6e2e6225fc19713e90d2e13382e1069512d60df898a89372574825897c892b136438d84ce89070634508434785c21fda1a2c345068e25ea115c349045511ee22084cc88d7255c0d18a1688af115c47881a31245115e0d081ab134d110613c831b049a115221dc30b1cfe33b436d4411896a29f21b6c63d0d810c8e191836c87eb42ec6b143a98a721bb426342df8906115a13bc2df04ed0cb62a888e286432e7c08f89c2863701e418d82410a0a064c4a6824b064209642af4321929a0c840c983a906f206744ad86e50a0a092c60787f50fce094c19643c98a4a1484346438993aa1b944eb407980f209042a04079832601e20dac351036a0f22137ce5f01c1065e1c48a2e80f3065c18d824100f2096413740798046126c1c6845d0abe0ea482380790fea1f9c015825301e50ea60ce8958871317c4515422b83f608aa1b6c47b16910c8e37786f51695065e1208323032e068c4a7432d928a00ac4ac4323848212fa02ec5b706660172190c49b06990c6e12082fc84db171413642fd832606744a3424184820b9e0ce898283ff1aac0b687dd03fe0e2216fc44102c6057475e42cd99722f52163c6e9131509de6e88e0502ae36fa11fc2df1e9608fa120c1a9033a01ec4ce423380f2270a102c8ed11de00ac46c42018686044a0f5c4f1138d06560d189c6807700ec163411382da1aac1b380c3082e280c10291088193111c6b9403199360832003cafd03762eb4089836d04a609340038acb13822a0419681fb0ebe06fc2db9002800f0db412c81bb000e06541b681bb04a6093412c8007006234945d740319a02182c5498bcb1a662b6c4ec832b03f61a940b48fe116620bcc8508f63023a3d3476f400786da104412c824d04a6001c0dd81f70586280c0618241006207ac064820104662c2a100c00708220b0c0dd836d04a6093412c80c303d60d64120837306420324501803103ee0804119c4950c463d4a100c0c30bd606ec5498bcb15b627640fd86a502d23f846098b30832b065458541eba2321484826411386da09645d540ab83de3a1a013c7310fda1d7a00dc0271bc23e3c0f78f54800f044c00382531501001e0f580ab003606ec21d8007161a2bcc5758b0f0652137c2998f0e800f02ac21d811303d6006c0dd80070492229454a8a7b152e29ac1978276800f02ac0f5801b046610ec1008fe3040210ec0dd80071a023f92100c43b03760bdc166814717060cbc26f86b90fca1fbc81b875d04022adc5aa8b59181e2d4a166c51909de0cbc26f86b90fca1fbc81b875d04022adc5aa8b5922962852119c1bb05fa308a089c1eb0156006c0dd82070bca2294119824d02260b345868af315422c2c5878333075212c2166c1bb040e22942f2831a822707248708d01022508ce0dd8207114a179421d8fe305ee08cc7cc81bf161a2bcc5758b0f064609de26f8f0e84673d347a5877d1e0640bc71e815503de3d141648fc083d702ac00d81bb08d6094c12685e5114a182c68081131f2a34cc0ca81bf198a2a520cac2331619044e7a5877d1e2640ac71c81ef1f79) (ReplayFast.packedGroup 6 0x42406980d5046a00540bd81250639136689190fb007d125607d8f7f02fd08c625484ad216a12641cb40ed86022fba030c11721f500fe24a80ed007e01820cac1950461135e36990a2899b3ccc79783b11e4d131e6d78db3077a36d2261c19b030e285a25dc2ed05ca2c52252c427143902d622280b5052a042425b8434892b03b424a83bf0762385a24ace0b07723fa2240d03520621884814418b831606a223ec4d9094a2ae221cc4bb087110d6272821d17ca130c84343e5874a39bc2c180d084e32bfc09089cc8027004c138802885df06ec07286f1005611dc0dd80e3042e120417781a901ca106402142ef84a605da10bc02b03c7066c0d441438286078c1dd83b51ffd078e80883c11fd9044e2f88b2a819b1f6c8398067166d0306718815f1df9019e251862f01aa437c7a1861100ce100c14082530fba16040f18523095a01ec0e485a100f6044c609841b01220dc463840679e861844305862f018a085c056807b09520a54129806705de0f940608a750be213d406686e3170d0f962f884f512c6033437189c4818317c430885e5018214bc81a86e3150903062dc80c085df2e844e38b89150e125458040c1815203e473e40678c221794305806705de03044eb8b8f16122ee489f8a9085df2edc4ea8b8d151e125458340c187ca0bba056c4a91e862b1c2668217052a184412985e51e8610d423580ad0d920304371860b206a128c03340ad899a094c14a84351e8611f403d84c709ae02b44b98a45227e2a7a26bc97b149a44fc55244c7958a02b455f447d9e8610d414a84cd04a611ac3858acf06f22a7221acf43099a2b3410bc62f09fa03fc21a40c1899a3d0c23e821701820f763718acc8183131c22d83dd099a11f410b8f43159a2aa4060855b1539135622287c8899b13347a1819b12e113367a18ab2898f3d0c56344bd89522b1a25ac9630336299c2578199120512be12c8a8289371b8c0604483883a1206064824d009d083e1989113041d11ee7898a191e961df409e447786f2001a239c521197911ae2db85b51481118e7998fd302ae3bd2230cf051e8e055c7f2437f82363ac41bf4411882211842dc84c688c3146c5cb445d92c216dc4dc44578a2a27942db8a2288ab14dc510444d92d214744db4447826e04e450444419c4e056479b4021804205940b08db686530ca4836402380463422216c0231a01001e01180068377008c0dd441d80463522207c0231a990f8e0118a38878f008c4ed43a9804624c21d0c02313290e260118a3086f7008c5dd437780462ef21bac02317450dbe011895486cf008c5034365804627aa1a6c02314f50d0e0118a6a867b008c54543238046277218dc02313690bf6011898485cf008c4e542df804623aa16cc02312810b1e01189748573008c51b42a980462f3a145c023152d0a260118b768483008c49440d981b2004a11ecee704673bd41d98eec84632d2c0c8819b12b108161c9839900823652100c67105ca3c7a0ffc6ad0d5e03820f5c2ed05ca245a0dac3651e1506ae0118baa834f069c0d4c0231381051e0118146834f062c07941a38baa037c247830f17c906862078398833b3cf40bc8ea8832b006c00e86b300b5023e1d2857d011d064e0118afc831b008c5ce417780462a020b3c023164903ce0118a2881cb008c5d640c980462b2a027c023126d010e0118bae80572d1c011c1a9033a03244ce8545049a064c01182410859008e22a825912e211540278043004608cc3fa87e70d6e094c4df849f139a00ac4b24043804613cc0608971008607ac26b802301ca26ac25589bc8193069c4e280f30192418c1a640c981e6008c470834d08f603244be40f3938a12f4473824d02ee03cc1ac816681e7151c011834d09aa42ac2f8819312960f1c0da80f282ef010c4f18043134e11ec021802306760d34276898b078e341409580cb21fe12d476641419cd60b62065c121023a2742031c49b1339013e4e38043899a013c1268042809f117466e804380860d3427690f90d3a1b42021c31b05ce010c0ce838d137d010e011834d009e010c1ad86ab08fa06741b380c100c6140c60990e30186094c3ee866d0bd616ac17c84e912e2264c0bb896480c70674118404f834e117412085030636010c1ad838d1826438c84d839b019619b40ce88df069204e415487430fce081419c850303fd010e12c83a10a51008e0d3804f0086008c230404f8086018c0d381410086418c011804f08ad05060218023033a069c29840cf9ef2033a021c141034206ac021899c8283063401184810086008c48d4043831a008c1c68141032a08f4021419586ea06360a08023074105de1b780788283008c22e40cb833a236a047c3a51cde14b4231407985c20ae2011c0cb004605dc0a0808f049a01e40c640238196068c19d8195004613b43618279078e17640e48d0502ee050434e827906e60d6426a86e90515068e0bb814106f50656065808f028206541bb854106760d641b9844d00c506560a080cb032a418c0314195811e05040ce83888283032c047838d028214fc2a0414182ee032c1c6808f033a05020bbc259019505064ea86ef13a5032e0bb80cb0282147a0bbc0cb08ee05060a08505036d050604780cb083a0652065c2510196023c03c81410dda2c040a086ed011e01e4144802304ae032c2828201093e)) (q (ReplayFast.packedGroup 6 0x3740dd80a30367095408140a381ba18c40dd80a320c606ca051c6b10c22029c13684eb004604ac0dd804f017e028c726810320d60bcc7628e4b03e639220d9c0df0366096a06ec0dd0c5a0b1e34c8e60844b12b416340dd81ba18c47304135826a3bbc1d88ee8826b0edc09a4223844a3ccc79283b31e5904d61de8ee481bb18dc7c484a3095a12a433181b3059e139c31890610bea3e14812825b01160374080850f007e068c1c840dd8392096c254812b095a3e1434e868f046200fc09a82b3222e00bc11180dc859f18c42fa902504b60b1e04587448567045c26c41cd839a257a144d06b1cc209220d9c66303650a0e2cb86830bfa07642c642758322066c46b4271816a449a0e0c1c10ca616ec01842578dce010a071d10900da280a051c0e30145050e0a180e4814f029c07282498376040a051c43301460d32053c1ab014e096407f82d8814f092405381aa828706ec02740a78376013c19f82550676093c83181bb03320dbc07e82fd058e258c05f831b014e0dac0a14249828e0a0a011c023032508363f3905706661aec5f9820c846b1a6432041678e8a061c25240dd82ce0372119c15902be3aca111c223044b13341de83b71e45088e1c281370272281210dc1591b6d08660c38a32842b37b47b3420788be09d40a540a381460ea405482de8147029c051831a839b081c0e6838b014626a20d4c6a903520192109c15f02b23af20ffcdbf02a637420f3c91d033623a20f1caff023a09c20efc1df1c72186471e41df8c26187c71f41cd88660e2a0e1c195035324e40d4819b0de223ba0d4c9210dc6248a0cac1a50332077a0c1c3911c8a08520bec48108ca185c30d902e82ef3f1c7e683b51bf5059e23181671dce055c792416787660ef411981571e59056e2cb859d03fd050e69481d3037e394207fc199078d03f60cc83a081db066419140d78b6e1b8c1f386b8816b078c01581bb01ca06a405a80c9802a05da05ac0c902ce03b437180b48193035c06480fd1406031407f87e505de1d7a07fc735045503f606481fb066a184421680430dc60acc69f40d781ae03f41ba80430dc6310a076c48322ce0dd43af87e5206e303c05acc13008502c67ea80b11fbe18847ed40b19faa02c430d8fd88163185c7ea40ab8156368c74f81e71d2102ae0558da103d2367a055c1f5015502be2d5841e80eb014c7af8d3b1bd5015e03a82dd044639ba01ec0cd05110056129821704ae092412980150bd630dc061847d0336270c05685f1138d0056256825304ae05f401e80ed04922bb405884fb002a12a410e805709463e1401f81f7186d015e12b8253020e0b0c02b80af010a03fc1c380b51c1503fe509819b12a103b601e8253018630da069caed016312b4761403d807a13f41298c36815f0644035c1871339015e4d881870336283a01ec24904ae182c00a825300ae00f47e5806b1fee041c069403d82c2056c0b28eeb1e5600f4707406b80ae092412b860b002a094c0358e0f02be05647758f2b0e023eb4057817d094e3a6c0f38f70815f0ebc1dc91231fd901ae02b824904ae182c00a8253095a05f40358fed076e1a7c7ff406b875e128c87540578492095c305825300ae041c03580af095a05f41de83b101623f6c1ea8fd0816305840ad80b121aa3bf41ea8ef081633cf41ea8f30815f3f5c0b0815b1df23cdc01ec10f007a4354253812880d7015c083824904ae182c00a825300d6128c256817d21d61a7c250406b80ae092412b860b04a612b40be83bd076202bc1ea90eb00d644d42498efd02a63cf2057c69f2021015e12482570c16094c02b80af016212b40be40b1877a0efc34f8e30815f084405783af077e0ec48918e1a815f0844212801504ae0924129817d094e02bc844807321020faa057c211015e057c0b28edf1f46043c094812b0386079c7b140af842237c470081611b72043c094812b038607946ef40578492095c305801504a602bc07f80b100ae112c0be405784220ebc07686931d16050c70081611b721a6425484a3021e04a40958cf1029e070c02b414382ca0ed47e840ff8492095c00a860b015e094c07f8e2708823ec40af8ef902860ebc1da91232011050e0be84a71d36079c02940ff8492095c305801504a6034e07f844b01a6050c0bec745019a26bc0cd8b3882871a7c076cf6b0285034e0bf8745010a37346d281790d3e38c405ac5930986255a057d089015e050c84080730d3e0842057c0af0e02110407f844b21e502be108872f059e02bc058ce2702ca3f5a057c0ff08960f42020c3d321d5005625684a9015e00540808041086a0e4a00ac0af002a092425480b507260e6424c40af889611141ec850d0ec6041c00a824904a612a40e2839107263d741928521001a422c0ca401589fa005408280ff088a112c3ef817f03061d8c18680ed06be08943f1849d0835005605783c509fa12a414a801504ae092412984ad0682125434f869d072239141c98521001a422c00d801d00b61acc5a5819b13be1bac4f140af852a0054254817d0ab202c405780d301da1f7a0bec4ad072102c600a82490a42154c058817d039a422c0208c708163156400a84fd042602c407681810946106a109c4a9052a12b41c9417b88ea10da092c1651b51012e76d8dad03ea3b0200ac4fd02da000c10d8213043215840258423092a) (ReplayFast.packedGroup 6 0x9640154201815239f2017c593005d07fe1e0802e80fb01f401741fd885200ba0f5c431005d07661df802e839b0ef401741b7877600ba0d9c3b9005d06c61db802e835b0ed401741a9876600ba0d3c3b1005d068e1ce802e833f0f0c0174185827208020c1c21303fd05fe1e5819e81a718d406941778d5606a20a1c13f07c9009601281ba822b125c08a406780ce02d2056c0ad016901ce7c4807280630ccc018414189b61384173413f871a128c0db4135816a069a093c3350d4a0e9c3af411b84ba00541304043808606aa087c1fd06720d5c18f40f1822e03c2081c5f107b903c6087814d06d2049a040c081005d024622b8454804f009c1f440118022006404840df81be269a045c08b005d039e213802e81bf047c5a8404b8256078c02540dd8196262a025c02f00961ea415d4073837601ca021c0dd0de2010c01540dd883a050a021c043083a11dc02740438086107402780b503761b8c06cc2b9030e0f1a066c19912c502e608e811f14a9029e770815f1c05028e332841b0171022e0bb91631bee0ee47e24085810a00ba044cf43016a09440d540098012225401fc3eb007e00ba039c04f049601ec362403d870e00ba01dce890076394a017c7db166e41cc3a2803d005e033415f84fd0a1e094c14a84e300f612bc12c8b7b13562dc457f913f16c500f63a284a900f600f415f839b13560664493892b121a19541eb87870e3e1c1c6a8828d163208dc7bb8b6f0672126c0e682ad127100f62518745135606641208259007900be0668776802f0e94296852b002d004e35886110026029c01780e7005e1ac43088013014e3e2417b404b898e012c77383c31dd1012e1e083bf1de9005e838801700320f7a017c04b01121ac43088013014e110c224802f1f12139c354812b011601cc251850b0146172406c8093070103660a6866506c613ba051c04b01121ac43088013014e022c039863f09463e240958449005e409473080931d8a0e040a682930476021a045c04b0d62184400980a70c7a17d2044c6b10c22004c25480a680e701cc35886110026029c7c4812b0d62184400980a709fa05b40258443089200bc27386a9094602241c0866510560c0483086c30b920ff2044c285059a05fa039c6b10c22004c053804b089200bc7c484a309520e6c0a6812b0126046c1bf8535027204dc17489fa80af435c8d7404b811200bc35886110026029c8128f89095a12a40498057057e01cc025808b020607aa045c12b0366073c09f808101e1012e31d86b10c22004c05380a30095022605185d501ba1902039c6b10c22004c05384a9095a028c03940578d62184400980a7095212b427380a300ae143c0d18073872239142ab8e6080af01cc00986b10c22029c251814d005e12b404984a9204a3e24273850f0256068c02b8299023612ec21481ea80e71ac43088013014e12a425684a3005e40947c485f5000a418c50c86990126015c01f85f3010d015e09580bf029a1c4c09f81cd1c8d00be35886110026029c7c484e7005e39ac19d82f6805f1ac43088013014e12a4256844f0946022c8128f8909ce00bc8308be70d86060c34c82511432015c0a6874501b242248758c7080af1ac43088013014e3e24095402f8d62184400980a7095212b422784a3011640947c480a3005e19042ea8e450d7a09443509159143231c4026c12b029a0b6c06c8744805f1ac43088013014e0c0c2cb86990d2639840d6864d09820092009c0130ba217240d880df09ce013401785970d321a7c0d686c304e60c0416a82d700e6081a017c01301be12a42ea84ad1c8a015c22784a3009a00bc1598088805f015c06f844f04a2004c25485d5095a391402684e70ba217240d8802f211204d4527803f0e8904d602b801301be113c12885d10b9206c4273802f211212a42ea84ad1c8a022406cc22302a604d411e408980ae089406f402f805e050202bc0130ba2172406f80d90baa175c25481b104da015c04482f304b5022625684a30a8e022202bc35d01b2037c25484e7002617442e481b10bae1754136863d049e128c256850f011239ac2608303056206b414181d900ae41c206cc0df09ce004c31c8597035a0ac4260850e809b004c2e485d70baa1dd400980df01160afc2eb825b0406004c13685d71432037c04585d5017e12a4095835f09fa139c2e885c90362028c2568e6b0126391402680d9059208ec0c240d9860a0d7c01780d90489080e06f808b002617542eb826d09520afc2e885c9036212b425180899c8a1a840958a19012602240e781b302ca36a40f98db4836702fc7258dad1db63b541e081cc8113024c08180bf00fe021c04a8d8f0be602240e6410385da0bac0cc897c81bf151c124401381be004c81281b281bf028c0dd844f009708d473040138146004c83180dd0c82110c08140138a8e004c83084e70205004e00980df0096198c07080a304de190418183010676040c12d828303b2112402b84a320e1012e730906b0205004e051826f0c82004c1b686bf060a0a6a009c01309ce151c0814013a2aa040c051906122aa09bc32084eb04da1124291839106020c0c10180bf0392096c347869d0256024c16a804d03ae004c86b812b039e012c13a82eb121509be2a382c70205037e33082b109721afa06ec5970b3a028c06f8be70cc20c1413740a38c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x25e45618aaf15a608bc5514027807a001c1268015004e2b8c526897b0952001403984a30a8e2b543278aa515b22ac426e81230855009e06c824d12e2019c01e824d000e00b401380c501d611140c389f281d70014331854709460cec2738439029a08c4735868f0e7e2afc0c28aa6804f00f400384ad049a00540808105018a139c19d80050bea01cc2a38e6b0d323b141c7802718e103160c389f8805b001c2568259002a0fcc2dc80e7015203140808105094612a41cc802d010a3892016c02d234203961d2803e818b019c0038259049a005406285e5005a139c254833b000a198403984a30a8e43a4346812b029a10f40838e6b0701031612680070bea39cc7408103210639f201ec03d0946001a01ec24d159200f40628007049a12f206cc24d002a290a062c0d9049a00540038a9d0e16126c072846b09aa293201ec0d900ce001c256824d002a0cdc2ad82f506f203140a68373061603343278669007a00bc4fb8ad5026e1b8c7a0403d86f2156c06c824d002a00f45268a3f0dc632b201ec007095a021406c802f018a1ac412c80150b6e00f408384450bca38ba066c0cd0d4100f6003843901b216dc199845b09b60cdc17a8373061612b412680150d761fac3c284cf08da11a408c803d054e01bc4b740d9800e096412680151492128c2548ad715a2039457f837901b1039619981bf05d6048432a828f07ad03665708ad7066e156c17a807b029a2ab41b9818506161a3c066c3c911c5031619b80150189032634c832c816b005405a8337018b0bd41b98699087502fe17a869920dd02d600a8259016a17c45418007049a034c7a58aff037e1a7c34982eb042902d6003824d01a6100c12c801517662a1c03380b503f612fc7a58b0102d60d3c19581bf017e044c25682f30a8e28d44e3809b176a3d842708cc7224a09ec01840bf8556074c7b68cb5069502d6003824d01a6100c2f8855b16563db40e98015000e1844256807305ea28d404d82e51f41026e5da85b7150d01fe25484ad20f100d601e811f010a00d202ece2307f6365a01acd911d263622009c2590076093c484801300fe096401d824f127a013c140835b046e306448c8093010a1a5c619401384b200ec12a824f0d4e026c05a816b06a6004c481892f12120fbc19981fb09be00d439587310e9a1fb434d805d11ce02a4107827f0ab6243a02ec259007602d40b5801304aa240c1278909013624bc1f7833303f600d439887ed096202fc26f872b206e1cd41a986a70e9a017436585eb0d36193c13286b1123204bc0e9890f04460cdc64b9159065a04f47278640817f0bcc17a8919025e243a02ec4f906a61b5c02c866d12320bcc02e4035806a239a009c03b04b2004c49d40b58136096401d8255049e02d405f801311f902fe02782bf127502d648486a7009e0d4448188f7125e0fbc19981fb0c5e137c47380c502d202a401a820f193e3b1c395827f0e6a243c115855b1231026e12c803b009e0ab414e407f84b200ec256804e80d3045c7bc83aa8077063c034803b055a06644a7406f8bfe017c075873e807701bc04d832f04f201a412a824f04b2092c1ac855501da0bac06681bf007610fc31b863d0126020405a807f1ba902d62ff85e9038e121c659407f9bbe37746f290b30d961a446f1403b890603346b9805301ea03bc03f80fd016a0bcc01d40b5816a0dc47bb40b580a603dc6ea409b84b2064c03d824a80ff07ec07a80ef0416455c11c406f80d2418c07f406980fe004c07f861104aa096405f8069086601fc24184b500de07f42de83950e661d6420084511ce618ec73881ff019101be255801300fe120c037806900f602d404d80ff03320b9c32a82fc816b095430884b4813731ec072407f80de09540348259017e03cc04d807f0866365425681fc813701a412a8259017e10cc03780f321be13f4317835902da093c31f882b1972026c03f8d9701b2362c05a81e90e02363206cc5ff038e03641488d8e81e70964317824f0fa903666c880f30c7e11246cb81ed035203646c640f39b2236541fb8d990c76365c01f81ed2112363206cd0891b25032604981fd1b2902d66c781f31b2d01be0cc818f129d01a60cc89b080bb0d540e840439a4206fc66440358662453a015c5831ef5002e115826904d6002a003c1bb01ca001c0a381aa804f42247b687e9007d001e00385b70191001e09a805d002a00d405a802709b6010c35c87e5206e001c1a18365229611dc145400780ba089c05a800700560f8c1a4834f00de0d9a015c05d002a00d409a8043004e00ac00384db0d72089c3088379085a189a02ec05d016a03ca02ec18b090600aa01ac3350666258a013c027093e0632013c027028e09c40d54027800e0de4241800705ea0cdc0a381ab016a010c0dd801507c60174334840f004e06f41508265006a0aa41458127064500d606c803506ca10641b74035881e06e403483330069017605a81bb06f60cf41c4837702820172013c02712c60f1c1b7832307d21cb48a54027804e061c15c4027804e01a20a3c259042d010e0a38207008608941618202844b010c12c9126840704fc12881f70e32105c1d18319007e1a5c14f4147828e080a111c3e10c76396c35081dd0c9e3e947dc81f30061084e08f820e840f010c12c802b0086001c128806f028f095c0a342038086) (ReplayFast.packedGroup 6 0x6dc02f861f1e7240cc806405fa00e40cc79a4059807605441cc8e451eba0bec042805880770e442ae8151073239142b08f5d02be00ec7178d971bb638cc1438e370d66008c0b989890a1a0c9201dc0230076113c02ec02f03c500ee0e781a500c600ec229405980ba38ba026c083055e0232025c1a91bf1010e71681ad201900ce2a7803e806300fc2548396805b38440d38e1e804f3fe480581ad1c55008600683968023184400082270235002e0008b3c8013388c71b86231c5d00060138259000e093400a84ad005a00043bb84a3087212a45418009052a01bc02180a1020202cc02c805f0e42002c57f82f520dd002e19581bf191a1ccc38289c31aa20862004c00700021ddc12c801509462a0c25484ad001203ec0088c9100160cdc17a8c5519a9002e3be80bd15fd002600380010eee12a425184ad04b2005400583991f3e41c4004803f017e012a005c00700021ddc00a84a9094612b41268109001617fc1c883931eba148400684b72116437c1be841a8017001c1268259095a00043bb84a3005a00540848f15044212a4013803f001601ec06a804a801717940488020800300040058067005a009c12c8007049a00540188107088a179422b80330486182c0698aed06b608dc1bc86e103920072019c0670806065c81a8e39007a0bcc0b28fde80630004033802d000e12b40138259049a005421c80310202010c2f284570066034c20181972046039c0b389b0807b28343718a0a8067001c25680310952093403384390202010c0a8802d0002005422b82590bca128c01380330c160a0411b8379009900ce20180328063001c25484390946019c01684ad04b2093400a80310bca016405980428063001c21c84a30002019c01684ad004e096412680150062017c22b8021007e050c7c28033832e05f403090228043034c34f8693080600840cb80f1042100c60338031008a1262018c4a90946019c2568393072e135429090e10aa6065c1d2817d00c2389c80e81b720110006033802d000e12b412c824d002a000422284d5043a128c21c860b095201bc0198043020202cc02c848f072e154c0be8061007a040c30a803080c318743128623205501662398a3520f20392021c4e5088a1cfc20f8559046100f60298ea502f23cdc0a6806105e6389c0f88fd68067001c22284a9095a093425b80f9086900060168007095a009c01e80330be20004212802f03c21b8c5c3803d0066000421280270be2001c256801504b200b4126860b005e078437181050bca2a144e285b90401000612c803d049a182c019802d002a1794005800105e61a7c03c400180ce001c251801504b212b4016800b007a00cc01385e5049a182c04d80010d26010c0a684a90be204ac02c8460808712a41aa8f7700860c0c03082d6800300540038027005a002c12c85e5007a00cc126860b013612a425185f100ce12b4058804301f61df4000806103e6067204dc3370ab60bd41b9830b019201e60be80598dc62ca2021c12b00860bcc0a68183030e1b8c4cb40438bca00840a4808505d637ec3118e04807b001c201824d046e13ec1ad86e106f212a409f82810016019c01684ad04b200540698aed0a2207241c8803d020e013201ec5e5003a144c00d849100b500ce12c802d002a179400384ad049a1044018860b0066408c0828e7d150e13c45c4403381ce2e22018c0270016001c256824d002a2cac05a8a870ab60bcc0178b0108f606fc7c5400b800e128c0058067002a279c003802d00ce002c01982ab095a009c0e9803101ce12a45128a2d0666136c06b8a1d09aa28ba019c5b7145900c600384ad005e00cc033802d006228b2019c02d000e12b412c824d002a17942398a35088a07747d74031805e019c013824d000e253c0188419145d00c627d828106b61b843498fb48017002c155802d000e12b40138259049a005453f8ba7079e0ccc2db81d309522e6c26d80d71752135427d840306b61b842f280d31f69002e00580070952061c4de400b827613dc003802704b2093400a800b0bd6116c305828106f219b4242878b0f1e1ce43a5805900f2294a005c4f70276001c201803d004e074c06280d9004e17bc2f682ab008607ec0b58349005a00545da809b160222cc05a86a509b60ccc0e0833705ea0dcc18580cd041a193c39b86bb193e00c43f2803300161d3206cc027000e100c27b813b007a031402181fb069200b400a822d0e6e2ed404d8b0109b60cdc17a8c55041903162f882bc80870054543403d88b6001c256802706920054133802f03a60b8415b87470e921ca43c681f9090a06fc076402d800e12b40138259049a0054254903f000a17d415f80730946151c305864f1d8a16c4016803d018a0364021816b01d613dc22d813b04ce0d240e982e1056e1d0c3a490570e761e34381848501db19c454340eb94fe34845d44043832e03ac1a3804313d103ae1a489f103f606fc02c82e11992333413e40d993fa2c0457d85f105c50316762811315ca298401781bf0d323e3201ec015000e40fc15f8027144a2c8c0b58ba115f217c46908347151100b60038547094601cc81f84a904b22bfc5938b9f17660b4c5d2402784b2001c126803d004e2b7c25184a9207e01cc2a38ad715a22b8457f82d31559009e01e8007049a005401384d5207e08dc25483791496)) (q (ReplayFast.packedGroup 6 0x3341c98391001e149429183db07e203d200ac01503be00442c7808301760334600800100a2114c202840b09a200641908db6802b00442c7808301760334600800100a218dc22984050816134400a806100330124088401587060454072401180a2007407e80110002033405d80151c5e3004891867300e20f840308019005e02fc05080b5002d006620a8f85003200340648128805f38f400080eb1c72077c3658939031e28f200ad12303fe00d2008c0fd003a004400a401d81360314880802f01ee3ed40d7805500fa007409e8e8d085e43440648efb1cf60e9478882211f0a39bc2b18f3b1d4e03b41f082b5021a025c04640f781ee00ba07ec0a119c103de2a98ce120ea003406483968137026c062ce0d014203da04dc19f005e026c17f8051018a008423a8ef702aa448c79a409b833e014424980fd018a026a07ece9300c103de05a8021a0e20e942908020818b02ec0668405018a03d424480b7a0e20e9400c88f4805f448c017408381063ff470681b71fd5020e07e81ff03523862017cf2902b23832004c085005a078c0178008805b020c6d9400b807600b403280b7001606a40db8e1080cb019470f819f201502de05a8001038a0f8405b8e1f203202040af861f12723bcc05f8e92816f07141f08e8d034206dc6068c0b1c86366c6f1861f0412040c0248dbd02a605cc6e78963016e0fe401140b78092033405d8405017e134424581e301ee0c4c05b4103838a0f840db8e430c3e1c841c98e41051202fc081402da02600ec71a81ad200205640af8f3f02f63bfa013c027005a07640d98fee82071acc5d84101836e06c46d940ffa02a067c71040c5818a033423780f481fb403c0d68e2e81cb03943f840fb82560e0207cc38301e903de26584c901ed039606880e51d2d03de238864481eb1344001c309000503ce4df8671132102464e486711325019e048818700cd03c60b08db2813b371c6e181cd1b9101c60b680d5030201c41108363013a1232076cfb51d4e08a4815408d875a1c8c0ea404f811a013a019c033009d01fe03f804e81d705fc02740e98286013a073c439009d03960da804e8133026402740d181a2013a071c2ad009d038611b804e81bf0a0402740db8526013a06cd0df009d0016002804e81af18bc02740d5a216013a069c403009d0336285804e8193127402740c589c6013a061c4fd009d02fe221804e817b143c02740bb8a1a013a05cc4e5009d02be027858509ca072c05780e0816b12a402740a18946013a032c1b1036e38aa02ec0a10965000e0548003007700040494003809e000c254812b01520c4405a803b00ca0dcc34f808117fa01745ef403b809e02d400184a9025602a4009808100762f7a05ac04f000612a409580a90002073c0428bde815312b40274003809e000c2628311062e128c25484ad20820a9c67880a9043a3a4c83880b9226a021405a40b980060c5c34f8699054102a602784a919e212b4054817700cb019435486ab032902a602786fd095a128c221815b1d2641c405a8165017202a4178907c817302d40ac83ff03ea00c205acbf517fa06a45f840b38176013a054ccff17da06b467d40438152010c497404f883a000402740b1834e371201ec139007a111a050c18f097d010e07380a9127100960128042809b17cc02640478e02011c83d408981120282056c1a91bae07a46f4408d8af216847b98693011902a60f581fd170902966d68ed7035a3b52021c0431ff502867fa9007035a389204dcf3502b23892046c0d1036a2bb2044c089034e06cc70640899fd6076470c40839b6a06c46d84079810601e40ec81cd1bf9020e7e38dfb03fe3f4a03ccdf7033e3f22035cf3303b23c9a01ac1591e7500ce25681db0e7e11cc20683ed074a00cc07040078d3e036a000c0070322001c000806a800f00d4003894e80df06b47964035800e00040cd8a1080633c9c79781ad1b91009601281a70366384a012ce2103b23fc200ad01b03b238ba008c1cd03fe3892005ce1f03fe3fba003c01100020054003819b001602a4533400b80620004008819b1679001e008819b000e00c40054007800e01bc22784fd0a1e134c25184ad006201e4254802500220224000801501060d7c3ef80fb01f2066c01a8b4281070c9c041808d03362972046c327033629bc0508a68810702342de809b0336020c05080df157207ec1074083956a020c5a740a19686047c1518cd902e9026e0cd8b16811b066c5a5408383f6084a018c295000d004600a8963000e13f410e80310022270a018c007089e13f428784d3004a00c40448001138e26741768345010625e44b785bd0dce0ca2041c9c513621b9c131406f811201ba018c007095a001c04482c303ee44240188079800e0c5488481f70586038c88e83cd0e32138c3258d13007d00c618a80c3027e08dc074803080df000408d403195da106c0184011802202b2033c44d12c616e422e406180c2057c0a98dca80c3086c75c405f939e047402ccb03023e2622029c0b912c500ee0d28062804700ec1c8855d02a239142b082fb0046073c04081fd1c5a38a4712820500a61acc0528433050e0d044c4402385f639140a883910a4200ec02c805f03c63d743208393001a0e642b0802304a21efc042801d00ea0fec0d884a30596364a02fc0e700be356c716405f82aa) (ReplayFast.packedGroup 6 0x19a00fc0bf1efa00bc025861f1d6d002e00c80cd0002001c34e86970d3e02a405080b50016007c02b83c5005a0bc41af8181059200c401c8ecf1dde07bc6d8403180c606940e7402d873600b40188039023e00f40d289a70ce2263201ec8f10ce2237a01cc03d035a06dc774403180623bbc6d881ff1dc900c60af8e1d08ce381a016c1e70332022200fc0070d2e1a7c054800b0002006401980030d3a028405a82f505e6037c1cd801f005a08cc01881531b61007e000814d01ae01b40a782c1003e043c0518039010a00f40e7819901e6037201ecdb5035236ba01cc0851c3a36c47038d9308ce05cc0444033800e02840b6805705e605348514019800e1a5c34f80a9014200640058001073600e40168033006100e600380a1016a04ac1788cf120f900ce003869f015200640ac8e171c0e04c400380a90002033405a803305ea0a5c02b8cf1015a00dc0234033816a04aa018cf2f1b8a07fc791402d88fe00c40db81a91b85006610f8018805702ec066841b029a0e5c1c9816d0a4a101407c40278006033400080b9224601c402b4007800e0004013891b0336239a013c199034a2672012c0010065008e0158dc4803b0154797819f1e59005600180bb019a045c1cb83930a4a101406340078152028405a8007004200940008033003a0054054802300d5009600380a101523382011c007000200cc00e8015014202a405a8023000a01cc34c807902ae057401282991b5e07346da4025825a41c2011c00700260004019801d01b2005405080a9016a0e6c0118447013e02040f582991c5a33c4017906901a5008e05480a1000e02d4026808e800f004c0008033003a036400a80a1015202d40038025007e1a64349800501be009c1cd8023005a01dc017402d805a3c940378dc6805b01840d981d91e45008e0458299004600f40b180608047057401c400780260004019801d01b2005405080a9016a3a3401186990d264434003800501be0a6413b839b005a00f401783550a2d00f675981b31b4d008e05480b51d1a0004019801d002a008c23c812b218a0cdc2e3403988fe055c6d840338152024a016c1e303d6073a00ec0a90076005405480a1016a039c009804f000204ac00e80b9017a030c0a685471eee0ce40348033014e107a00ac0a9016a000400980450076013c095805906060c0418383390676097c00a8cdd01b60e7c229802d03c600f411f86e30196116406e402d8152448c00180bb019a028401682d508360be40e38405014a04940b281e51b5500b605d80cd015202d434981150086101407a4015814201140a6811700b20ce41808303009e02a400081c7002a0b543498086802b016419c8045009e028408b81c70026000412f8069029a0cec1cd80b5025602a401d912305a20e7c0eb87c50296042c01686991d06202c008804b014a04940b28d9d002a36e46d88d891b7a36bc321856d0b4a068c04b80388097078c01e85b700a500b602280a1029a0b4405a804f025602a401d91230d4200b40254059808a02841b98f7706b20532025c0a9008605840af804b0129013e050807b0ab60532022c0a9016a0114000835706e6024c19b80fa808b0004054801308a602ec05a804f008a0de4069867d228e04ac88c8aed02660ce41c090b5019e1082022c0a901b2004c0008044809f036400980010152037c022c0930c16017410840438702448c05281651b6a36bc0d48db0807b016413c812100bd00d66e6815f1d7500be09b803c8047008c00d402d822e053416887210d41008e011829902aa058c0d98f18805737240d88dc68047006c027829902ae37240d88dc480130284004401b805a024477781b31de9002605a807d014e02d403e808302f6006c01a82f1005e00ac7bf8085001200b40218022803701f47bf802f0056020c01a8001016a014416482f10d3a05ec7468045071e0264008828907ea021400d8075015600b435980ef127e04844894035816a00bc03e8083011a00047468035008a0c3c1cb85250a42148c1c187c7058a0b440434035816a00bc015807d02f63dfc03f8043006901fe74a8023005a02440b28eda8087039c05c80e3083e045c03f403580fa3dfc00080b502f600bc0468e8d003a1fc43e380af010d00be05a807d010605ec746809d01360d8439080b900690076021801d005d027605a807d224605ec7bf809d014f01fc2098034813b1904004409b85e20a92048c02d0202067c776408d81c2020a032c065203e38d40d99012811302444e84083814202240738082811301f405a80b908360e4a041c08300fa02d420d8188810701f405a804507320e5c292838301660284041840901860532041c16d029901f60009093224600fa035c09d00d607fc0cf8f2480c302c46e1404b809637da02ac1b3036e3cca028c05501fe01440d98e3680ab408480681b71c5901460d880fe809f37ec6fc81b11bf900d608b80c3017900be0788dfa803b057c0b28ed8802b029c0b08dba802300740088015011202d47ae80b91d0601145f280bc803b0054008801d1c3238940d88e2e803b00740cf81b3201d007680d81b7200d006605d80cd1d2611d4202801901e90056042801d002a38bc0008e3d1c721a4c1f080d10d9624f40cc89c6803b00547178633009d005600880510b1e020c00a80bf1d26018405a800f8176))) (q (q (ReplayFast.packedGroup 3 0x1c020800f19e20054008800107361a7414480bf1f0a03a48918071004e0bcc0c1802f006a18540a24015816a028405480cd0176000c0058041001e41c405b8001080e03d46788032801f41c4006801702e205bc26b8cf10051002e00080a9012600640058015003e001c1e280b501521a740e282891d1a000401980cd0d3e0284016802b0592003c05f81c300b500b6000803701aa060c0e180bf19720e4a00fc0070152028405a82f30056036200ac00100ae004c05480b5038a001c34f869d05120004050839b002200cc00a805705ea0bcc34b80df0306007c1238f7d2106017430f80c0803f000402b801f0026) (ReplayFast.packedGroup 2 0x1acc516400d801a0124838800f8036054c0054005815200ec054800700061a7c01f800f00d6000405480a1000e1a7405a80e920e2088406a805705ea0bcc0028013025a0e6c0178182801f000c003869f007e02a489140098006001c34f80a90011002e00e80228007002c05480a120e202d405d80cd0006)) (q (ReplayFast.packedGroup 1 0x1bec004800e8003009400280a90006001c34e86970d3e028405a80b9017a030c0048001001a41e4144801100420e6c02880650016056409b847f1c3a) (ReplayFast.packedGroup 0 0x50006001c34f80a9014202d401280010596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26098 : (runProg 6 (evenMask 217) (s26098,get4 s26098 0) p26098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h78 h80 h84 h88 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26098 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u78 78),Z7757,(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),Z5247,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z6012,Z1947,Z1947⟩,⟨Z2828,Z6835,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z4522 u39 39) u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1321,(R (R Z5483 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2210 u44 44),Z6216,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3032 124),(R Z7030 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4804,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1484 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z6502,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,Z7285,Z3327,Z3327⟩⟩,⟨⟨(R Z773 u80 80),(R Z5118 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5790 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6700 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3707,Z7541,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4152 u78 78),(R Z7807 u128 128),(R u65 Z29 65)⟩,⟨(R u88 Z1137 88),Z5281,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨Z2852,(R Z6855 u128 128),Z2852,Z2852⟩⟩,⟨⟨Z247,Z4616,Z247,Z247⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨(R u108 Z2273 108),Z6272,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7106 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4857,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1500,Z5678,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7352 u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z792 16),(R Z5143 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1789,(R (R Z5822 u39 39) u103 103),Z1789,Z1789⟩,⟨(R Z2677 u84 84),Z6735,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3763,Z7583,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1190,Z5422,Z1190,Z1190⟩,⟨Z2069,Z6102,Z2069,Z2069⟩,⟨(R Z2887 u128 128),Z6881,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4694,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1389,Z5554,Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u128 128),Z7204,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z551,Z4896,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5724,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7387 u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z896 20),(R (R (R Z5167 u39 39) u78 78) u103 103),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1834,Z5852,Z1834,Z1834⟩,⟨Z2756,Z6768,Z2756,Z2756⟩,⟨Z3824,(R Z7626 u128 128),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4356,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R Z1252 u84 84) 88),(R (R Z5446 u39 39) u103 103),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨(R u109 Z2128 109),Z6154,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2973 124),Z6957,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4757 u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1415 20),Z5583,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2339 45),Z6418,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,Z7245,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z5093 u78 78),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,Z7517,Z3632,Z3632⟩⟩,⟨⟨(R Z986 u84 84),(R Z5189 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,Z5966,Z1860,Z1860⟩,⟨Z2782,Z6803,Z2782,Z2782⟩,⟨Z3866,Z7725,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4008,Z7772,(R u1 Z14 1)⟩,⟨Z1114,Z5254,Z1114,Z1114⟩,⟨Z1957,Z6020,Z1957,Z1957⟩,⟨(R Z2836 u103 103),Z6840,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z180,Z4538,Z180,Z180⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R u108 Z2217 108),Z6228,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3044,Z7084,Z3044,Z3044⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4818 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1488 93),Z5642,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2456 u44 44),Z6514,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z779 16),(R Z5125 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1733,(R (R Z5795 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2616 113),Z6714,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3718,(R Z7545 u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4160 u39 39) u78 78) u103 103),(R Z7814 u128 128),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z5287 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2043,Z6068,Z2043,Z2043⟩,⟨(R Z2864 u24 24),Z6860,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z267,(R (R Z4630 u39 39) u103 103),Z267,Z267⟩,⟨Z1359,(R (R Z5524 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6280,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7159,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4863,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1504 29),(R (R Z5685 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,Z7357,Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z5148 u78 78),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R Z1814 u103 103),(R (R Z5827 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z6750,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3773,Z7589,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4223 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1230 88),Z5427,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2073,Z6120,Z2073,Z2073⟩,⟨(R u113 Z2933 113),Z6903,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4714,Z314,Z314⟩,⟨Z1394,(R (R Z5560 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z6385,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7209,Z3211,Z3211⟩⟩,⟨⟨(R Z559 u76 76),(R Z5060 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6606,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3578,Z7490,Z3578,Z3578⟩⟩,⟨⟨(R Z931 u84 84),(R Z5172 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1847,Z5862,Z1847,Z1847⟩,⟨Z2762,Z6773,Z2762,Z2762⟩,⟨Z3830,Z7691,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4402,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1266 29),Z5458,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2157 u44 44),(R Z6168 u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2988 124),Z6966,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z357,(R Z4761 u78 78),Z357,Z357⟩,⟨(R u12 Z1425 12),Z5601,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z6430,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3272,Z7251,Z3272,Z3272⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5098 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R (R Z5762 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,Z7522,Z3639,Z3639⟩⟩,⟨⟨(R u20 Z993 20),Z5216,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u108 Z1864 108),Z5980,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2786,Z6809,Z2786,Z2786⟩,⟨Z3875,Z7735,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4018 u39 39) u103 103),Z7783,(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R (R Z5260 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1966,(R Z6028 u128 128),Z1966,Z1966⟩,⟨Z2840,Z6846,Z2840,Z2840⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4560 u39 39) u103 103),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1335,Z5498,Z1335,Z1335⟩,⟨(R u108 Z2223 108),Z6242,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3082 124),Z7089,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4831,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),Z5648,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z6524,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R (R Z5130 u39 39) u78 78) u103 103),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1759,Z5807,Z1759,Z1759⟩,⟨(R u20 Z2644 20),Z6721,(R u20 Z2644 20),(R u20 Z2644 20)⟩,⟨Z3733,Z7555,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4182 u78 78),(R Z7839 u128 128),(R u1 Z40 1)⟩,⟨(R Z1172 u24 24),Z5293,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2049,Z6080,Z2049,Z2049⟩,⟨(R u88 Z2870 88),Z6870,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z285,(R (R Z4642 u39 39) u103 103),Z285,Z285⟩,⟨Z1370,Z5531,Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z6292 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z7177,Z3158,Z3158⟩⟩,⟨⟨Z512,Z4871,Z512,Z512⟩,⟨(R u29 Z1508 29),Z5698,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),(R Z6568 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3531,Z7366,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5157 u39 39) u78 78) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,(R (R Z5833 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2734,Z6755,Z2734,Z2734⟩,⟨Z3795,Z7608,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1237 88),Z5434,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2078 u103 103),Z6134,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2952,Z6946,Z2952,Z2952⟩⟩,⟨⟨(R Z325 u39 39),Z4730,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1406,Z5568,Z1406,Z1406⟩,⟨(R u109 Z2328 109),(R Z6398 u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3233,Z7219,Z3233,Z3233⟩⟩,⟨⟨(R Z563 u76 76),(R Z5066 u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),Z5737,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z6614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3593,Z7495,Z3593,Z3593⟩⟩,⟨⟨Z936,(R Z5177 u78 78),Z936,Z936⟩,⟨(R u108 Z1852 108),Z5871,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2771,(R Z6778 u128 128),Z2771,Z2771⟩,⟨Z3847,Z7701,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4422,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5464,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2165 108),Z6194,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3018,Z7010,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z364 16),(R Z4767 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u124 Z1443 124),Z5618,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2385 45),Z6438,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3279,Z7261,Z3279,Z3279⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5107 u39 39) u78 78) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 Z1643 88),Z5770,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3647,Z7527,Z3647,Z3647⟩⟩,⟨⟨(R u20 Z1003 20),Z5221,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1920 u103 103),Z5992,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2796,Z6814,Z2796,Z2796⟩,⟨Z3880,(R Z7740 u128 128),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u78 78),(R Z7796 u128 128),(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),(R (R Z5269 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1971,Z6038,Z1971,Z1971⟩,⟨Z2845,Z6851,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4592 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z5505,Z1348,Z1348⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7093,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z459,(R (R Z4841 u39 39) u103 103),Z459,Z459⟩,⟨(R u93 Z1496 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2499 49),(R Z6532 u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3454,Z7344,Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z5137 u78 78),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1763,Z5816,Z1763,Z1763⟩,⟨Z2660,Z6726,Z2660,Z2660⟩,⟨Z3758,(R Z7560 u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4198,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1179 88),Z5306,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z2054 u39 39),Z6088,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2878,Z6874,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u78 78),Z4650,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1382,Z5541,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3182,Z7183,Z3182,Z3182⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4879 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),Z5713,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R Z7376 u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,Z5842,Z1825,Z1825⟩,⟨Z2750,Z6760,Z2750,Z2750⟩,⟨Z3814,Z7621,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4336,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1247 88),Z5439,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2082,Z6146,Z2082,Z2082⟩,⟨(R Z2968 u60 60),Z6951,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z340,(R Z4753 u78 78),Z340,Z340⟩,⟨Z1410,Z5576,Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),Z7240,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5071 u78 78),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1582 93),Z5746,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z6624,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z7512,Z3613,Z3613⟩⟩,⟨⟨Z980,(R Z5183 u78 78),Z980,Z980⟩,⟨Z1856,Z5958,Z1856,Z1856⟩,⟨Z2777,Z6798,Z2777,Z2777⟩,⟨Z3854,Z7718,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z139,Z4466,Z139,Z139⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,⟨Z2182,Z6204,Z2182,Z2182⟩,⟨(R u124 Z3026 124),(R Z7015 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4779,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1473 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z6494,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z7268,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z729 16),(R Z5113 u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5781,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6684,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3677,Z7534,Z3677,Z3677⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5233,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨Z2817,Z6830,Z2817,Z2817⟩,⟨Z3884,Z7746,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,Z7761,(R u1 Z6 1)⟩,⟨(R u93 Z1088 93),Z5248,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1950,Z6014,Z1950,Z1950⟩,⟨Z2831,Z6836,Z2831,Z2831⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z4523 u39 39) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1322,(R (R Z5484 u39 39) u103 103),Z1322,Z1322⟩,⟨(R Z2211 u44 44),Z6217,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3034 124),Z7039,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z392,(R (R Z4805 u39 39) u103 103),Z392,Z392⟩,⟨(R u93 Z1485 93),Z5636,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z6504,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3335,(R Z7286 u128 128),Z3335,Z3335⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5119 u39 39) u78 78) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5791 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3708,Z7542,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4156 u78 78),Z7808,(R u65 Z30 65)⟩,⟨Z1140,Z5283,Z1140,Z1140⟩,⟨Z1976,Z6058,Z1976,Z1976⟩,⟨Z2854,Z6857,Z2854,Z2854⟩⟩,⟨⟨Z261,(R (R Z4623 u39 39) u103 103),Z261,Z261⟩,⟨Z1356,Z5519,Z1356,Z1356⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6274,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3105,Z7147,Z3105,Z3105⟩⟩,⟨⟨Z478,Z4858,Z478,Z478⟩,⟨(R u29 Z1501 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z7353,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z793 16),(R Z5144 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1791 u39 39),(R (R Z5823 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2681,Z6742,Z2681,Z2681⟩,⟨Z3765,Z7584,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4212,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z5423 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2070,Z6106,Z2070,Z2070⟩,⟨(R u49 Z2895 49),(R Z6883 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4696,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1390,Z5557,Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u128 128),Z7205,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z555,Z4903,Z555,Z555⟩,⟨(R Z1552 u78 78),(R (R Z5725 u39 39) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2524 49),Z6592,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,Z7390,Z3574,Z3574⟩⟩,⟨⟨Z926,(R (R (R Z5168 u39 39) u78 78) u103 103),Z926,Z926⟩,⟨Z1837,Z5856,Z1837,Z1837⟩,⟨Z2757,Z6769,Z2757,Z2757⟩,⟨Z3826,(R Z7629 u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1253 u84 84) 88),Z5449,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2133,Z6156,Z2133,Z2133⟩,⟨(R u124 Z2983 124),(R Z6958 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨(R u12 Z1416 12),Z5586,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2356 109),Z6420,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3266,(R Z7247 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z5094 u39 39) u78 78) u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1593 93),Z5757,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z6658,Z2575,Z2575⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩,⟨⟨Z988,(R Z5192 u78 78),Z988,Z988⟩,⟨(R u108 Z1861 108),Z5968,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2783,Z6804,Z2783,Z2783⟩,⟨Z3868,(R Z7726 u128 128),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,Z7774,(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),Z5256,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1961,Z6022,Z1961,Z1961⟩,⟨(R Z2837 u103 103),Z6842,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4546,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1329,Z5489,Z1329,Z1329⟩,⟨(R u108 Z2219 108),(R Z6232 u128 128),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3045,Z7085,Z3045,Z3045⟩⟩,⟨⟨Z406,Z4827,Z406,Z406⟩,⟨(R u93 Z1489 93),Z5643,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2466 108),Z6516,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3373,Z7310,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z780 16),(R Z5126 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1734,Z5800,Z1734,Z1734⟩,⟨(R u113 Z2617 113),Z6717,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3721,Z7552,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z35,(R Z4170 u78 78),Z7833,Z35⟩,⟨(R Z1169 u24 24),(R (R Z5288 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R Z2865 u24 24),Z6861,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z269,(R (R Z4631 u39 39) u103 103),Z269,Z269⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6284,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7165,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4866,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1505 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z7358,Z3527,Z3527⟩⟩,⟨⟨(R u16 Z797 16),(R (R (R Z5149 u39 39) u78 78) u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1815,(R (R Z5828 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z6751,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3774,Z7592,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4224 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1231 88),Z5429,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2074,Z6128,Z2074,Z2074⟩,⟨(R u113 Z2934 113),Z6906,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z317,Z4716,Z317,Z317⟩,⟨Z1395,(R (R Z5561 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z6386,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3216,Z7211,Z3216,Z3216⟩⟩,⟨⟨(R Z560 u76 76),(R Z5061 u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6608,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3579,Z7491,Z3579,Z3579⟩⟩,⟨⟨(R Z932 u84 84),(R Z5173 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u108 Z1849 108),Z5864,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2764,Z6774,Z2764,Z2764⟩,⟨Z3842,Z7693,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4406,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),Z5459,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2158 u44 44),Z6170,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2997,Z6987,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z358 16),(R Z4763 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5603,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2361 109),Z6432,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3273,Z7253,Z3273,Z3273⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5101 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u16 Z1625 16),(R (R Z5763 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2579 49),(R Z6670 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3642,Z7523,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z997 20),Z5217,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1867,Z5986,Z1867,Z1867⟩,⟨Z2787,Z6810,Z2787,Z2787⟩,⟨Z3876,Z7736,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,Z7785,(R u65 Z22 65)⟩,⟨(R u88 Z1122 88),Z5261,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨Z2841,(R Z6847 u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4576,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1336,Z5499,Z1336,Z1336⟩,⟨(R u108 Z2224 108),Z6244,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7090,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),Z5649,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z6526,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,Z7315,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z5131 u78 78),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1760,Z5809,Z1760,Z1760⟩,⟨(R u20 Z2647 20),Z6722,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3735,(R Z7556 u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4183 u78 78),Z7844,(R u1 Z41 1)⟩,⟨(R Z1173 u24 24),Z5294,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨Z2872,Z6871,Z2872,Z2872⟩⟩,⟨⟨Z286,(R (R Z4645 u39 39) u103 103),Z286,Z286⟩,⟨Z1375,(R (R Z5534 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u45 Z2305 45),Z6350,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3169,Z7179,Z3169,Z3169⟩⟩,⟨⟨(R u12 Z513 12),Z4874,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1509 29),Z5701,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3533,Z7371,Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R Z5834 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2742,Z6756,Z2742,Z2742⟩,⟨Z3799,(R Z7611 u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4246,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1241 88),(R (R Z5435 u39 39) u103 103),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R Z2079 u103 103),Z6136,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2963,Z6948,Z2963,Z2963⟩⟩,⟨⟨Z328,Z4731,Z328,Z328⟩,⟨Z1407,Z5570,Z1407,Z1407⟩,⟨Z2329,(R Z6400 u128 128),Z2329,Z2329⟩,⟨Z3234,Z7223,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5067 u78 78),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1569 29),Z5738,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),Z6616,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3594,Z7496,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z941 20),(R Z5179 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u108 Z1853 108),Z5922,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2773,Z6793,Z2773,Z2773⟩,⟨Z3848,Z7706,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4438 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5472,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2176 108),Z6196,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3020 u60 60),Z7011,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z366,Z4772,Z366,Z366⟩,⟨(R u124 Z1446 124),Z5620,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2386 45),Z6440,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3280,Z7263,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z682 16),(R Z5109 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5775,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2589 49),Z6678,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3649,(R Z7530 u128 128),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z1004 20),Z5226,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨Z2809,Z6815,Z2809,Z2809⟩,⟨Z3881,Z7742,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4124 u78 78),Z7803,(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),Z5271,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1972,Z6040,Z1972,Z1972⟩,⟨Z2846,Z6852,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z232 65),Z4606,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z5508,Z1349,Z1349⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R u124 Z3093 124),(R Z7094 u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z466,(R (R Z4851 u39 39) u103 103),Z466,Z466⟩,⟨(R u93 Z1497 93),Z5666,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2500 49),Z6536,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3455,Z7345,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R Z5139 u78 78),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1765,(R (R Z5817 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u124 Z2662 124),Z6729,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3759,(R Z7563 u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4203,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1180 88),Z5308,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2055 u39 39),Z6094,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u88 Z2879 88),Z6876,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z295 u78 78),Z4668,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R (R Z5543 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7184,Z3183,Z3183⟩⟩,⟨⟨Z531,(R (R Z4881 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1530 93),Z5715,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z6582,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,Z5845,Z1828,Z1828⟩,⟨Z2752,Z6761,Z2752,Z2752⟩,⟨Z3818,(R Z7622 u128 128),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4338 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R Z1248 u84 84) 88),Z5441,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2969 u60 60),Z6953,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z347,(R Z4754 u78 78),Z347,Z347⟩,⟨Z1411,Z5577,Z1411,Z1411⟩,⟨(R u45 Z2335 45),Z6412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3259 u128 128),Z7242,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z5072 u78 78),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1583 93),Z5748,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R Z6626 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z7513,Z3615,Z3615⟩⟩,⟨⟨(R Z983 u84 84),(R Z5185 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1857,Z5960,Z1857,Z1857⟩,⟨Z2778,Z6800,Z2778,Z2778⟩,⟨Z3855,Z7719,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z141,Z4486,Z141,Z141⟩,⟨Z1311,Z5476,Z1311,Z1311⟩,⟨Z2187,Z6210,Z2187,Z2187⟩,⟨(R u124 Z3029 124),Z7022,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4780,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1474 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z7278,Z3320,Z3320⟩⟩,⟨⟨Z767,(R Z5114 u78 78),Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5784,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6688 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3689,Z7535,Z3689,Z3689⟩⟩,⟨⟨(R u29 Z1044 29),Z5235,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨Z2818,Z6831,Z2818,Z2818⟩,⟨Z3885,(R Z7747 u128 128),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3992,Z7770,(R u1 Z10 1)⟩,⟨Z1091,(R (R Z5250 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1951,Z6016,Z1951,Z1951⟩,⟨(R Z2834 u103 103),(R Z6838 u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4524 u39 39) u103 103),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1323,(R (R Z5486 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2212 u44 44),Z6220,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3035 124),Z7054,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u88 Z395 88),Z4814,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1486 93),Z5637,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,Z6510,Z2435,Z2435⟩,⟨Z3337,(R Z7289 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z776,(R Z5122 u78 78),Z776,Z776⟩,⟨Z1712,(R (R Z5792 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z6708 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,Z7543,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4158 u39 39) u78 78) u103 103),Z7810,(R u65 Z31 65)⟩,⟨Z1146,(R (R Z5285 u39 39) u103 103),Z1146,Z1146⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨Z2857,Z6858,Z2857,Z2857⟩⟩,⟨⟨Z262,(R (R Z4625 u39 39) u103 103),Z262,Z262⟩,⟨Z1357,Z5520,Z1357,Z1357⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6276,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7148,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,Z4859,Z495,Z495⟩,⟨(R u29 Z1502 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7354,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z5146 u78 78),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R Z1812 u103 103),(R (R Z5824 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),Z6744,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,Z7586,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4220,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨Z2071,Z6114,Z2071,Z2071⟩,⟨(R u113 Z2927 113),Z6887,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4702,Z300,Z300⟩,⟨Z1391,Z5558,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u128 128),Z7206,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z556,(R Z5058 u78 78),Z556,Z556⟩,⟨(R u29 Z1555 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6596,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,(R Z7391 u128 128),Z3575,Z3575⟩⟩,⟨⟨Z928,(R (R (R Z5170 u39 39) u78 78) u103 103),Z928,Z928⟩,⟨Z1845,Z5858,Z1845,Z1845⟩,⟨Z2758,Z6770,Z2758,Z2758⟩,⟨Z3827,Z7688,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4364,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5452,Z1254,Z1254⟩,⟨Z2136,Z6160,Z2136,Z2136⟩,⟨(R u124 Z2984 124),Z6961,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z354,(R Z4759 u78 78),Z354,Z354⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5590 u39 39) u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2357 109),Z6426,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3267,Z7248,Z3267,Z3267⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z5095 u78 78),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1594 93),Z5759,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,Z7520,Z3635,Z3635⟩⟩,⟨⟨(R u20 Z991 20),Z5213,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u108 Z1862 108),Z5974,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2784,(R Z6805 u128 128),Z2784,Z2784⟩,⟨Z3873,(R Z7729 u128 128),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R Z7775 u128 128),(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),Z5257,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1962,Z6024,Z1962,Z1962⟩,⟨(R Z2838 u103 103),Z6843,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z189 u76 76),Z4550,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1330,Z5494,Z1330,Z1330⟩,⟨(R u108 Z2220 108),Z6238,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3051,Z7086,Z3051,Z3051⟩⟩,⟨⟨(R u1 Z408 1),Z4828,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2472 108),Z6518,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3375,Z7311,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z781 16),(R Z5127 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1735,Z5805,Z1735,Z1735⟩,⟨Z2626,Z6718,Z2626,Z2626⟩,⟨Z3722,Z7553,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4174 u78 78),Z7835,(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),(R (R Z5290 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2045,Z6072,Z2045,Z2045⟩,⟨Z2867,(R Z6862 u128 128),Z2867,Z2867⟩⟩,⟨⟨Z270,(R (R Z4632 u39 39) u103 103),Z270,Z270⟩,⟨Z1368,Z5528,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6286,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7166 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z509 u76 76),Z4867,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1506 29),Z5693,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z7362,Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5830 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6753,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3793,Z7593,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z87,Z4234,Z87,Z87⟩,⟨(R u88 Z1235 88),Z5430,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2075,Z6130,Z2075,Z2075⟩,⟨Z2942,Z6911,Z2942,Z2942⟩⟩,⟨⟨(R Z322 u39 39),Z4718,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1402,(R (R Z5564 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z6387,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3228,(R Z7214 u128 128),Z3228,Z3228⟩⟩,⟨⟨(R Z561 u76 76),(R Z5062 u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩,⟨⟨(R Z933 u84 84),(R Z5174 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,Z5865,Z1850,Z1850⟩,⟨Z2768,Z6775,Z2768,Z2768⟩,⟨Z3843,Z7697,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4414,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5462,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),Z6177,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2999,Z6995,Z2999,Z2999⟩⟩,⟨⟨Z360,(R Z4764 u78 78),Z360,Z360⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5606,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3274,Z7257,Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5104 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1628 u24 24),(R (R Z5764 u39 39) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2586 49),(R Z6672 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3644,Z7525,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z998 20),Z5218,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1905 109),Z5988,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2791,Z6812,Z2791,Z2791⟩,⟨Z3877,Z7737,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R Z7786 u128 128),(R u65 Z23 65)⟩,⟨(R u88 Z1124 88),Z5263,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨Z2842,Z6848,Z2842,Z2842⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4589 u39 39) u103 103),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1344,Z5501,Z1344,Z1344⟩,⟨(R u108 Z2225 108),Z6252,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3087 124),Z7091,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4837,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1494 93),Z5654,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),Z6528,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3427,Z7316,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z786 16),(R Z5133 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1761,Z5812,Z1761,Z1761⟩,⟨(R Z2649 u60 60),Z6723,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3739,Z7557,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4186 u78 78),(R Z7845 u128 128),(R u1 Z42 1)⟩,⟨(R u88 Z1175 88),Z5298,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2052 u39 39),Z6084,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u88 Z2873 88),Z6872,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z289,(R (R Z4646 u39 39) u103 103),Z289,Z289⟩,⟨Z1380,Z5536,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6351,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,Z7180,Z3176,Z3176⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4877 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1510 29),Z5703,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),Z6572,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,Z7372,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R (R Z5837 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2748,Z6758,Z2748,Z2748⟩,⟨Z3811,Z7618,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4250,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1242 88),Z5436,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2080 u103 103),Z6138,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2965,Z6949,Z2965,Z2965⟩⟩,⟨⟨Z331,Z4732,Z331,Z331⟩,⟨Z1408,Z5571,Z1408,Z1408⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3235,Z7238,Z3235,Z3235⟩⟩,⟨⟨(R u12 Z567 12),(R Z5068 u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1580 93),Z5743,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z6620,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3595,Z7498,Z3595,Z3595⟩⟩,⟨⟨Z962,(R Z5181 u78 78),Z962,Z962⟩,⟨Z1854,Z5954,Z1854,Z1854⟩,⟨Z2774,Z6795,Z2774,Z2774⟩,⟨Z3850,Z7707,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4446,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2177 108),Z6200,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3021 u60 60),Z7012,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z368 16),Z4773,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u124 Z1452 124),Z5621,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2394 45),Z6444,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3284,Z7266,Z3284,Z3284⟩⟩,⟨⟨Z696,(R Z5110 u78 78),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5777,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3651,Z7531,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z5227 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1930,Z5996,Z1930,Z1930⟩,⟨(R Z2810 u39 39),(R Z6817 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3882,Z7743,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u78 78),Z7804,(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),(R (R Z5277 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨Z2848,Z6853,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z233 65),Z4608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R (R Z5513 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u108 Z2269 108),Z6264,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7096,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4852,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1498 93),Z5670,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),Z6538,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3456,Z7349,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R (R Z5140 u39 39) u78 78) u103 103),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1774,(R (R Z5818 u39 39) u103 103),Z1774,Z1774⟩,⟨(R u124 Z2665 124),Z6731,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3760,Z7580,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4206,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1181 88),Z5309,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2056,(R Z6098 u128 128),Z2056,Z2056⟩,⟨(R u88 Z2882 88),(R Z6877 u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z296,Z4670,Z296,Z296⟩,⟨Z1386,(R (R Z5551 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z6368,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3202,(R Z7187 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z538,(R (R Z4882 u39 39) u103 103),Z538,Z538⟩,⟨(R u93 Z1531 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3566,Z7384,Z3566,Z3566⟩⟩,⟨⟨Z883,(R (R (R Z5165 u39 39) u78 78) u103 103),Z883,Z883⟩,⟨Z1830,Z5846,Z1830,Z1830⟩,⟨Z2754,Z6762,Z2754,Z2754⟩,⟨Z3821,Z7623,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5443,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u109 Z2116 109),Z6150,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2970 u60 60),Z6954,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4755 u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1412,Z5580,Z1412,Z1412⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3260 u128 128),Z7243,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z5091 u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1590 93),Z5749,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z6628 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,Z7514,Z3619,Z3619⟩⟩,⟨⟨(R Z984 u84 84),(R Z5186 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u108 Z1858 108),Z5962,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2780,Z6801,Z2780,Z2780⟩,⟨Z3856,(R Z7722 u128 128),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4494,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1316,Z5480,Z1316,Z1316⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨(R u124 Z3030 124),Z7027,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z386,Z4782,Z386,Z386⟩,⟨(R u29 Z1477 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,Z7279,Z3325,Z3325⟩⟩,⟨⟨(R Z771 u80 80),(R Z5116 u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5785,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,(R Z7538 u128 128),Z3690,Z3690⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1941,Z6008,Z1941,Z1941⟩,⟨Z2820,Z6833,Z2820,Z2820⟩,⟨Z3886,Z7754,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3994,Z7771,(R u1 Z12 1)⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1953,Z6018,Z1953,Z1953⟩,⟨Z2835,Z6839,Z2835,Z2835⟩⟩,⟨⟨Z174,Z4534,Z174,Z174⟩,⟨Z1327,(R (R Z5487 u39 39) u103 103),Z1327,Z1327⟩,⟨(R Z2213 u44 44),Z6224,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3041,Z7082,Z3041,Z3041⟩⟩,⟨⟨(R u88 Z398 88),Z4817,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1487 93),Z5641,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u16 Z2455 16),Z6512,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z5123 u78 78),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1723,(R (R Z5794 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R Z6712 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3715,Z7544,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4159 u39 39) u78 78) u103 103),(R Z7811 u128 128),(R u65 Z32 65)⟩,⟨Z1148,(R (R Z5286 u39 39) u103 103),Z1148,Z1148⟩,⟨Z2042,Z6064,Z2042,Z2042⟩,⟨(R Z2862 u24 24),Z6859,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z263,(R (R Z4627 u39 39) u103 103),Z263,Z263⟩,⟨Z1358,Z5523,Z1358,Z1358⟩,⟨(R u108 Z2279 108),Z6278,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7158,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4861,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1503 29),(R (R Z5683 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,Z7356,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z5147 u78 78),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R Z1813 u103 103),(R (R Z5826 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),Z6748,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3771,(R Z7587 u128 128),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4222 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1229 88),Z5426,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2072,Z6118,Z2072,Z2072⟩,⟨(R u113 Z2928 113),Z6901,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z308,Z4706,Z308,Z308⟩,⟨Z1393,(R (R Z5559 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2321 109),Z6383,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z7207,Z3209,Z3209⟩⟩,⟨⟨Z557,(R Z5059 u78 78),Z557,Z557⟩,⟨(R u29 Z1557 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z6600 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3577,(R Z7394 u128 128),Z3577,Z3577⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5171 u39 39) u78 78) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u108 Z1846 108),Z5859,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2760,Z6771,Z2760,Z2760⟩,⟨Z3829,Z7689,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4390 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z6166 u128 128),Z2156,Z2156⟩,⟨(R u124 Z2985 124),Z6963,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4760 u39 39) u78 78) u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u20 Z1424 20),Z5593,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2358 109),Z6428,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3268,Z7249,Z3268,Z3268⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z5097 u78 78),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u93 Z1595 93),Z5760,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3637,(R Z7521 u128 128),Z3637,Z3637⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5214 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨Z2785,Z6807,Z2785,Z2785⟩,⟨Z3874,Z7733,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4016,Z7782,(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),Z5259,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1963,(R Z6026 u128 128),Z1963,Z1963⟩,⟨(R Z2839 u103 103),Z6844,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z190 u84 84),Z4556,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1333,Z5497,Z1333,Z1333⟩,⟨(R u108 Z2222 108),Z6240,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7087,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4830 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),Z5646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6520,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3382,Z7312,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R Z5129 u78 78),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1736,Z5806,Z1736,Z1736⟩,⟨Z2628,Z6720,Z2628,Z2628⟩,⟨Z3724,Z7554,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4176 u78 78),(R Z7836 u128 128),(R u1 Z39 1)⟩,⟨(R Z1171 u24 24),(R (R Z5291 u39 39) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨Z2869,Z6869,Z2869,Z2869⟩⟩,⟨⟨Z276,(R (R Z4634 u39 39) u103 103),Z276,Z276⟩,⟨Z1369,Z5530,Z1369,Z1369⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6288,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7174,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4868 u39 39) u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z5697,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6564,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3530,Z7364,Z3530,Z3530⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5153 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R (R Z5831 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2731,Z6754,Z2731,Z2731⟩,⟨Z3794,Z7606,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,Z4238,Z88,Z88⟩,⟨(R u88 Z1236 88),Z5432,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2076,Z6132,Z2076,Z2076⟩,⟨Z2946,Z6918,Z2946,Z2946⟩⟩,⟨⟨(R Z323 u39 39),Z4720,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1403,(R (R Z5565 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z6394,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3229,Z7218,Z3229,Z3229⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5065 u39 39) u78 78) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z5732,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z6612,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,Z7493,Z3591,Z3591⟩⟩,⟨⟨Z934,(R Z5176 u78 78),Z934,Z934⟩,⟨Z1851,Z5868,Z1851,Z1851⟩,⟨Z2769,Z6777,Z2769,Z2769⟩,⟨Z3845,Z7699,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4418,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5463,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),Z6184,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3011,Z6996,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z362 16),(R Z4766 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1440,Z5610,Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6436,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3278,Z7259,Z3278,Z3278⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5106 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1637 88),(R (R Z5767 u39 39) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2587 49),Z6674,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3645,Z7526,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z999 20),Z5220,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1917 109),Z5990,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2794,Z6813,Z2794,Z2794⟩,⟨Z3879,Z7739,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4044,Z7789,(R u65 Z24 65)⟩,⟨(R u88 Z1125 88),Z5264,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨Z2843,Z6850,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4590 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z5502,Z1347,Z1347⟩,⟨Z2231,Z6254,Z2231,Z2231⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7092,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z455,Z4838,Z455,Z455⟩,⟨(R u93 Z1495 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),(R Z6530 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3434,Z7327,Z3434,Z3434⟩⟩,⟨⟨(R u16 Z787 16),(R Z5136 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1762,Z5813,Z1762,Z1762⟩,⟨(R u124 Z2659 124),Z6725,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3756,Z7559,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1177 88),Z5305,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2053 u39 39),Z6086,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2876 88),(R Z6873 u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z292,(R (R Z4647 u39 39) u103 103),Z292,Z292⟩,⟨Z1381,Z5537,Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3181,Z7182,Z3181,Z3181⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4878 u39 39) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),Z6578,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3538,Z7373,Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z5841,Z1824,Z1824⟩,⟨Z2749,Z6759,Z2749,Z2749⟩,⟨Z3813,Z7620,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4334,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1243 88),Z5438,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2081 u103 103),Z6140,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2967 u60 60),Z6950,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z334,(R Z4751 u78 78),Z334,Z334⟩,⟨Z1409,Z5573,Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z6408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z7239,Z3237,Z3237⟩⟩,⟨⟨(R u12 Z568 12),(R Z5069 u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z6622,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3596,(R Z7500 u128 128),Z3596,Z3596⟩⟩,⟨⟨Z979,(R Z5182 u78 78),Z979,Z979⟩,⟨(R u108 Z1855 108),Z5956,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2775,Z6797,Z2775,Z2775⟩,⟨Z3852,Z7708,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4450,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5474,Z1304,Z1304⟩,⟨(R u108 Z2178 108),Z6202,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3023 u60 60),Z7014,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4776 u39 39) u103 103),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5623,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2395 45),(R Z6448 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨Z724,(R Z5111 u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5779,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6682,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7533,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z1009 20),Z5228,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨Z2815,Z6829,Z2815,Z2815⟩,⟨Z3883,Z7744,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u78 78),Z7806,(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),Z5280,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1974,Z6050,Z1974,Z1974⟩,⟨Z2851,Z6854,Z2851,Z2851⟩⟩,⟨⟨Z244,Z4614,Z244,Z244⟩,⟨Z1354,Z5515,Z1354,Z1354⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6270,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7101,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u12 Z472 12),Z4854,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1499 93),Z5675,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6540,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z7351,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z791 16),(R Z5141 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1788 u39 39),(R (R Z5819 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2671 124),Z6734,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3762,Z7582,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4207,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1184 88),Z5419,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2068,(R Z6100 u128 128),Z2068,Z2068⟩,⟨(R u88 Z2885 88),(R Z6880 u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z297 u78 78),Z4680,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z6372,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3205 u128 128),Z7202,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z550,Z4887,Z550,Z550⟩,⟨(R u93 Z1533 93),Z5720,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6586,Z2522,Z2522⟩,⟨Z3570,Z7386,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z5166 u39 39) u78 78) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1831,Z5849,Z1831,Z1831⟩,⟨Z2755,(R Z6763 u128 128),Z2755,Z2755⟩,⟨Z3823,Z7625,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4354,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5445,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R u109 Z2121 109),Z6152,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2972 u60 60),Z6955,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4756 u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1413,Z5582,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6416,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3261 u128 128),Z7244,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5092 u78 78),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1591 93),Z5752,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩,⟨⟨(R Z985 u84 84),(R Z5188 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u108 Z1859 108),Z5964,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2781,Z6802,Z2781,Z2781⟩,⟨Z3861,Z7723,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4510,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1317,(R (R Z5482 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2209,Z6214,Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z7029,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u88 Z389 88),Z4803,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u29 Z1483 29),(R (R Z5628 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z6500,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3326,Z7281,Z3326,Z3326⟩⟩,⟨⟨(R Z772 u80 80),(R Z5117 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5788,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z6696,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3691,Z7540,Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1077 93),Z5242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨Z2822,Z6834,Z2822,Z2822⟩,⟨Z3958,Z7755,Z3958,Z3958⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26098 ok26098)
