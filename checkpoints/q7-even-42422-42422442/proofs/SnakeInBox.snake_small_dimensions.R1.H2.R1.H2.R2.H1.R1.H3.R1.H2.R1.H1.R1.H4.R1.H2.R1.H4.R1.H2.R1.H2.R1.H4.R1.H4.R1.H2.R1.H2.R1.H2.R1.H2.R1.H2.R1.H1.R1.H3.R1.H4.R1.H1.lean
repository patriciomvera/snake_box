import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s29925 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 999903581552427150) (lf 8855148803294062952464) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 7379508373079091216430) (lf 12953575599) (lf 12953575599)) (lf 15503777959)) (node (node (lf 79791760605869319544422404) (lf 963877532842246168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468516) (lf 7084306412609045069848) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527523827993837576) (lf 118756383326216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16175177961)) (node (node (lf 11745239183) (lf 783718705078321192) (lf 11745239183) (lf 11745239183)) (node (lf 29140480991253) (lf 7895981168451274506268) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443400389) (lf 118758396592166) (lf 16443400389) (lf 16443400389)) (lf 3293443)) (node (node (lf 47832447049751) (lf 1008906378532118582) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639465) (lf 8855256897381701435422) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 135255500439656) (lf 6376054815) (lf 6376054815)) (lf 3408183))) (node (node (node (lf 1597587) (lf 734173610343907344) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 6715398548333900709904) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (lf 1080992018976014504)) (node (node (lf 6198790635083801870468) (lf 878300893853155356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 7895990173451506008088) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513037) (lf 127552744914956) (lf 15906513037) (lf 15906513037)) (lf 2007283)) (node (node (lf 1225023080250851336) (lf 819749701120606252) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 7084369465202851627036) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 127555697705016) (lf 65426780905495) (lf 65426780905495)) (lf 3408145)) (node (node (lf 6715326495144419672198) (lf 1080971125838446656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992488) (lf 7379481348182792060968) (lf 864792845495992488) (lf 864792845495992488)) (lf 15101272273) (lf 3522881))) (node (node (node (lf 11074183301) (lf 963849490866135056) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7896071233846752313360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (lf 16175177901)) (node (node (lf 86321394720907) (lf 1008913529384468508) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 8265006119719660945432) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 134149948997646) (lf 1712209) (lf 1712209)) (lf 1112522164304265398)) (node (node (lf 945853788350218387) (lf 864786796906020910) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 6420223629252828135454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 129756868477016) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 119307280507029) (lf 5756068777307456864272) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 8855337967672552390696) (lf 1564843) (lf 1564843)) (lf 1990819) (lf 3359067))) (node (node (node (lf 13355786375) (lf 774708756306296856) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 7379400274593406222360) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 8855401035659521736776) (lf 57729796874311) (lf 57729796874311)) (lf 16040943791)) (node (node (lf 6346382602072256233604) (lf 864777994370547742) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 8264852999531353325596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206673) (lf 108861718052886) (lf 15101206673) (lf 15101206673)) (lf 16376496316)) (node (node (lf 10537345173) (lf 963869282075697204) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 6641611579735509680158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 101166210285606) (lf 15101272217) (lf 15101272217)) (lf 3457321)) (node (node (lf 1279072875734867980) (lf 6641530507245635469328) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548469) (lf 7084369473998944649260) (lf 1548469) (lf 1548469)) (lf 15369543845) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 7379454313390888255504) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 7084369475098456277038) (lf 12819226783) (lf 12819226783)) (lf 62129453998121)) (node (node (lf 92919001325703) (lf 1080953530968047640) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 8855193843688383250456) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 7969876220142187741192) (lf 128106595147913) (lf 128106595147913)) (lf 1085498367919587536)) (node (node (lf 96217938911367) (lf 878301994170105896) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564237461) (lf 1622086) (lf 14564237461) (lf 14564237461)) (lf 3482023)) (node (node (lf 100615582834835) (lf 900825489529700416) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 8855301933377975222302) (lf 4362543129) (lf 4362543129)) (node (lf 15101321375) (lf 9076870042139403075640) (lf 15101321375) (lf 15101321375)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 878294295977984016) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 8264925050528321617936) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 8855256909476329340980) (lf 1630403) (lf 1630403)) (lf 16040943787)) (node (node (lf 7379454317793767399556) (lf 864780749122306076) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068532865973856059428) (lf 7084360455804573614104) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15839395980) (lf 118756651761676) (lf 15839395980) (lf 15839395980)) (lf 16443547829)) (node (node (lf 936828446616682632) (lf 878307491996762156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002839869819446395028) (lf 8855256896282189807644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 114362363281476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178773)) (node (node (lf 7896026205551489900678) (lf 1008916274136809539) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845361676440) (lf 7896017203845363302440) (lf 864792845361676440) (lf 864792845361676440)) (lf 1925349) (lf 3293509))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 8265042144118633463824) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503794375) (lf 8265042165009354391606) (lf 15503794375) (lf 15503794375)) (lf 1941677)) (node (node (lf 10537246859) (lf 756694358199435294) (lf 10537246859) (lf 10537246859)) (node (lf 61026049810447) (lf 8855337958876459368472) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192721) (lf 118757188632596) (lf 62128917192721) (lf 62128917192721)) (lf 7986815065)) (node (node (lf 15944596496389) (lf 963865983540813870) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669491) (lf 7379454321087469649950) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 135255903092846) (lf 5973401673) (lf 5973401673)) (lf 3440927)) (node (node (lf 101715094446217) (lf 6420151563962208682000) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 6641611587432091074604) (lf 4362575925) (lf 4362575925)) (lf 7047258149) (lf 3539291))) (node (node (node (lf 11208417415) (lf 878297595049787416) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 6198817661073102192664) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 91268592222216) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281)) (node (node (lf 25840603750411) (lf 963859941058854942) (lf 25840603750411) (lf 25840603750411)) (node (lf 7717953587) (lf 6641584557038233780252) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353681) (lf 135249997512726) (lf 132506252353681) (lf 132506252353681)) (lf 210014103650366)) (node (node (lf 99516339626117) (lf 1080962877555081268) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813337) (lf 7895990176750040891422) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 114361557975096) (lf 778333) (lf 778333)) (lf 3440941)) (node (node (lf 12617752724) (lf 7895909104260166680592) (lf 12617752724) (lf 12617752724)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (lf 7449927751) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 6420241635954756255760) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789404841)) (node (node (lf 110510650499205) (lf 878288799225069596) (lf 110510650499205) (lf 110510650499205)) (node (lf 7181017131) (lf 7379472332187444281368) (lf 7181017131) (lf 7181017131)) (node (lf 119311039013001) (lf 9076734907762302648328) (lf 119311039013001) (lf 119311039013001)) (lf 16443662547)) (node (node (lf 6420178585566483398790) (lf 963862690173468712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593222676) (lf 8264925057125391384604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118761350267028) (lf 1933420) (lf 118761350267028) (lf 118761350267028)) (lf 3178761)) (node (node (lf 118208171548823) (lf 963875884313002048) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 8265105202209998159902) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 8560226106682844512324) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 4630814725) (lf 878297594512916496) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 7896017190651223769104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 8855301945472603127860) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175177963)) (node (node (lf 9597722763) (lf 900805692213452828) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856010252) (lf 8855247886883911794712) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845511) (lf 101164599672846) (lf 16040845511) (lf 16040845511)) (lf 974903)) (node (node (lf 114358941221000) (lf 1008900885470511148) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772698647) (lf 8855301932278463594524) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 114362497499206) (lf 122610110881943) (lf 122610110881943)) (lf 3277079)) (node (node (lf 48929945346069) (lf 1008923970718318659) (lf 48929945346069) (lf 48929945346069)) (node (lf 516147) (lf 7896026211044618059816) (lf 516147) (lf 516147)) (lf 1925351) (lf 3293511))) (node (node (node (lf 1543626759) (lf 1080971122617221136) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 8855446040869469945872) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 8855446061760190873654) (lf 15503777927) (lf 15503777927)) (lf 7584210991)) (node (node (lf 9731940485) (lf 878296495940796446) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852366) (lf 6198817663272125448220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712273) (lf 101165002326036) (lf 1712273) (lf 1712273)) (lf 1693418338862825560)) (node (node (lf 86321931657363) (lf 1008913530592428078) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 6420241643651337650206) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 127554355527716) (lf 6510288921) (lf 6510288921)) (lf 3309861)) (node (node (lf 972861642219094152) (lf 7379382255796850196496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (lf 6778560549) (lf 3440993))) (node (node (node (lf 1122313) (lf 819738699561877528) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 6715326495137909162008) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 108860778528776) (lf 57730333745221) (lf 57730333745221)) (lf 1657386792662171752)) (node (node (lf 87420906365067) (lf 1008893184392585246) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 7895963154052764991516) (lf 16308936883) (lf 16308936883)) (node (lf 1990867) (lf 101166076067876) (lf 1990867) (lf 1990867)) (lf 1843393)) (node (node (lf 6641530511650192507012) (lf 864791188510081078) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543159) (lf 7084360459103108497438) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 130854232637496) (lf 1827027) (lf 1827027)) (lf 3408175)) (node (node (lf 1288081172555022350) (lf 6346391609265000529936) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 532543) (lf 7896107278036934131756) (lf 532543) (lf 532543)) (lf 16040927463) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 878285499884830736) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 7895981161854204739600) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 8265042160611307880494) (lf 12953575609) (lf 12953575609)) (lf 1080992019110461608)) (node (node (lf 92919001391241) (lf 878296495806578716) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745452171) (lf 6641611576436974796824) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 91268860657676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2007157)) (node (node (lf 44531361898505) (lf 1080956280485314600) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447573) (lf 7379508363183486566428) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 107764488110136) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 118208171532435) (lf 1008911876090257472) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703145) (lf 7379472340983537303592) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348688) (lf 8560262142076933308496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 7896026197850478526480) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495621) (lf 8265105214304626065460) (lf 13490495621) (lf 13490495621)) (lf 16175177957)) (node (node (lf 1155085) (lf 963856087936163868) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8264961083723387158552) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059750949006) (lf 101164599672846) (lf 122059750949006) (lf 122059750949006)) (lf 135805928259766)) (node (node (lf 12013707411) (lf 810743601377476654) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 8265105201110486532124) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 118761215164496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375389)) (node (node (lf 10330573028832560988168) (lf 1080981571400237142) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 8265006128515753967656) (lf 1564861) (lf 1564861)) (lf 1990891) (lf 3408215))) (node (node (node (lf 4765048839) (lf 734173610880778264) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 6420169582758764707864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 8265105220901695832128) (lf 48933166964805) (lf 48933166964805)) (lf 132507192090799)) (node (node (lf 95118293049477) (lf 819744752982736926) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 6715326497336932417564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 8781478922788425629716) (lf 15101206673) (lf 15101206673)) (lf 1693417238545760312)) (node (node (lf 10537312403) (lf 864790095440904244) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 7379472335485979164702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 9076626836764408348708) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 972878684850651272) (lf 5829873768000938803216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 7379508371979579588652) (lf 12953559197) (lf 12953559197)) (lf 15638241445) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 878307490654584856) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378424328) (lf 8264852997332330070040) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933703852041) (lf 135249057988616) (lf 48933703852041) (lf 48933703852041)) (lf 132507192107241)) (node (node (lf 96216999387271) (lf 1080950779504255006) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 135250937036836) (lf 16309182611) (lf 16309182611)) (lf 3195139)) (node (node (lf 47830836387863) (lf 963870386754863158) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542185) (lf 8855247890182446678046) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338135) (lf 127557308317776) (lf 6510338135) (lf 6510338135)) (lf 3375413)) (node (node (lf 104464276177038) (lf 7084261372214724771856) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 8855401020266358947884) (lf 4228243487) (lf 4228243487)) (lf 16577847527) (lf 3408249))))) (node (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 303139) (lf 6346436645261274316816) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (lf 1908841)) (node (node (lf 84122371432583) (lf 1008895936929988632) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 7379454317788934766616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 127552476479496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507057856721)) (node (node (lf 96217938911371) (lf 878297596123529256) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 8264916049926136627228) (lf 64324987412517) (lf 64324987412517)) (node (lf 14161584277) (lf 135251071254566) (lf 14161584277) (lf 14161584277)) (lf 3326211)) (node (node (lf 84022336846697872777953286) (lf 1008913531129298998) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825639449) (lf 7379562407478526738462) (lf 3825639449) (lf 3825639449)) (node (lf 778271) (lf 135255903092846) (lf 778271) (lf 778271)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 711647910458277904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 7084333429808762830864) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 7084369478396991160372) (lf 614467) (lf 614467)) (lf 7449976939)) (node (node (lf 7379382255801213173892) (lf 819744752848519196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 8264925054926368129048) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906414733) (lf 129751768203276) (lf 15906414733) (lf 15906414733)) (lf 16443662517)) (node (node (lf 1225023080250834952) (lf 878301994438541356) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 7379517370382741323804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 130854232637496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457297)) (node (node (lf 7895918115861830975622) (lf 963880277192015939) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 7895990182247599030312) (lf 864792845495992472) (lf 864792845495992472)) (lf 123709958062288) (lf 3547567))) (node (node (node (lf 13221666949) (lf 963849490866397200) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 8265006115321614434320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 8265006136212335362102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175177901)) (node (node (lf 95117487743115) (lf 1080953531236483100) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 8855301930079440338968) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192777) (lf 135249460641806) (lf 62128917192777) (lf 62128917192777)) (lf 7986913385)) (node (node (lf 1220629) (lf 864786790463569966) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 6641584558137745408030) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 130856380121176) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 101715094462601) (lf 5829855753602429288464) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 8265105207707556298792) (lf 1466539) (lf 1466539)) (lf 8929278100447367282850) (lf 3391835))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 7895909108658213191704) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 8855446079352376918102) (lf 44535120453641) (lf 44535120453641)) (lf 16040911023)) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8855148809891132719132) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 135249997512726) (lf 16174948497) (lf 16174948497)) (lf 210014640652382)) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 6715398556030482104350) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 127554489745446) (lf 14564270233) (lf 14564270233)) (lf 3309867)) (node (node (lf 10478164998020038557708) (lf 6715317483540607893520) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12684992669) (lf 7379517379178834346028) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 7895963147455695224848) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (lf 7047028777)) (node (node (lf 110511187370119) (lf 1080971123154092056) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 6420241640352802766872) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 8560172030501967134728) (lf 128107668906181) (lf 128107668906181)) (lf 7986913395)) (node (node (lf 10671480967) (lf 864783498371137576) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449493) (lf 1704016) (lf 16443449493) (lf 16443449493)) (lf 3514795)) (node (node (lf 118207768879251) (lf 900825483422752832) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 7674737355146901635140) (lf 1827031) (lf 1827031)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 774708755769425936) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 6715425569931664982032) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 7379562419573154644020) (lf 1728707) (lf 1728707)) (lf 130857723322538)) (node (node (lf 1006739467) (lf 864776894858919964) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 7379508360984463310872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15839297676) (lf 82472901722126) (lf 15839297676) (lf 15839297676)) (lf 2007221)) (node (node (lf 936828446616682632) (lf 900827139401121836) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 118760409858116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162391)) (node (node (lf 7896026205551422750854) (lf 1008916280780783688) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 8264952085320225423400) (lf 516157) (lf 516157)) (lf 1990885) (lf 3342661))) (node (node (node (lf 1543577607) (lf 1008885487811190800) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 8855337954478412857360) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 8855337975369133785142) (lf 127008023060679) (lf 127008023060679)) (lf 1957999)) (node (node (lf 11610988683) (lf 756691603313459230) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 135249863294996) (lf 1712329) (lf 1712329)) (lf 7986815033)) (node (node (lf 29139004497941) (lf 963877534318641198) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 7895963155152276619294) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 91270471270436) (lf 5973401625) (lf 5973401625)) (lf 3473695)) (node (node (lf 119307280490633) (lf 6641512492847125954576) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 6715398563727063498796) (lf 4362575917) (lf 4362575917)) (lf 7315693637) (lf 3318163))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 1114120) (lf 48933703852101) (lf 48933703852101)) (lf 62129856946257)) (node (node (lf 25840603750407) (lf 963857187447791646) (lf 25840603750407) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 6715371533333206204444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9076626829067826954262) (lf 1728595) (lf 1728595)) (lf 1720439936224313406)) (node (node (lf 10537312389) (lf 1080971125033140276) (lf 10537312389) (lf 10537312389)) (node (lf 3825655861) (lf 8264925058224903012382) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 118759604551736) (lf 761939) (lf 761939)) (lf 3457325)) (node (node (lf 12617752716) (lf 8264843985735028801552) (lf 12617752716) (lf 12617752716)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 8265006131814288850990) (lf 175926223028284) (lf 175926223028284)) (lf 132506789388457)) (node (node (lf 92919001325701) (lf 756694358065217564) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 7895981166252251250712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 8560262102494514708488) (lf 128107132035209) (lf 128107132035209)) (lf 16443662515)) (node (node (lf 1187857) (lf 963877533915988008) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 8855220867485170778140) (lf 101716973740197) (lf 101716973740197)) (node (lf 134154915823764) (lf 1949806) (lf 134154915823764) (lf 134154915823764)) (lf 3211529)) (node (node (lf 100615582834823) (lf 963875879145463872) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719529) (lf 8855401012569777553438) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555800657) (lf 9076734940747651481668) (lf 53332555800657) (lf 53332555800657)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 810737552788455440) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 8264952072126085890064) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 7896107282434980642868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057873069)) (node (node (lf 11476770955) (lf 900827138327379996) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 7084369463003828371480) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966907023) (lf 114358739402766) (lf 14966907023) (lf 14966907023)) (lf 7986667575)) (node (node (lf 1543675923) (lf 1008900880973979692) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 7896107269240841109532) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 118760544075846) (lf 118211661586583) (lf 118211661586583)) (lf 3375385)) (node (node (lf 48932092846103) (lf 1008923977362178134) (lf 48932092846103) (lf 48932092846103)) (node (lf 516139) (lf 8264961092519480180776) (lf 516139) (lf 516139)) (lf 1990887) (lf 3342663))) (node (node (node (lf 2617368583) (lf 734172511369134104) (lf 2617368583) (lf 2617368583)) (node (lf 127005338427527) (lf 5829873772398985314328) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486466154191170060422) (lf 7896107289032050409536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449960495)) (node (node (lf 95118293082253) (lf 783715955963707422) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 6346391615862070296604) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206729) (lf 127553281785876) (lf 15101206729) (lf 15101206729)) (lf 1693418338862825528)) (node (node (lf 99516071190675) (lf 1080959579020197934) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 6641602572536254922782) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 130852890460196) (lf 5973286937) (lf 5973286937)) (lf 3326245)) (node (node (lf 972878684850667668) (lf 7895891089861657165840) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 8264925065921484406828) (lf 4094009373) (lf 4094009373)) (lf 15906709733) (lf 3473761))) (node (node (node (lf 13745036271623) (lf 878301993096364056) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920724715757726105608) (lf 7084261376612771282968) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166948361) (lf 114358336749576) (lf 48933166948361) (lf 48933166948361)) (lf 1657386792662171728)) (node (node (lf 96216999387275) (lf 1008913529518686238) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 8264898035527627112476) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 114360215797796) (lf 1728659) (lf 1728659)) (lf 16175079617)) (node (node (lf 1237015) (lf 878307492667850806) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 7379508364282998194206) (lf 31339772715033) (lf 31339772715033)) (node (lf 1818834) (lf 135252279214136) (lf 1818834) (lf 1818834)) (lf 3457327)) (node (node (lf 1288081174635470870) (lf 6420178585559972954128) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309039) (lf 8265042159511796252716) (lf 4228309039) (lf 4228309039)) (lf 16577798375) (lf 3195253)))) (node (node (node (node (lf 1335435) (lf 734172510832263184) (lf 1335435) (lf 1335435)) (node (lf 55528357404677) (lf 8264916043329066860560) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953559225) (lf 8855337970971087274030) (lf 12953559225) (lf 12953559225)) (lf 8855486620552901755048)) (node (node (lf 110511187435657) (lf 783715955829489692) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 6715398552731947221016) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 1146892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7852679221)) (node (node (lf 44531361882121) (lf 783720904101576748) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 7896017197248293535772) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 108863999754296) (lf 65426915254343) (lf 65426915254343)) (lf 3244303)) (node (node (lf 100615985488007) (lf 1008913531800387648) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 7895981175048344272936) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457315920) (lf 9076770976141740277840) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 864770297789153296) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546759) (lf 8264961079325340647440) (lf 30239321546759) (lf 30239321546759)) (node (lf 13490495621) (lf 8855401024664405458996) (lf 13490495621) (lf 13490495621)) (lf 16175177957)) (node (node (lf 24740957888523) (lf 963877533110681628) (lf 24740957888523) (lf 24740957888523)) (node (lf 846771849111306380) (lf 8855256894083166552088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855843971214) (lf 114358739402766) (lf 130855843971214) (lf 130855843971214)) (lf 135805928128694)) (node (node (lf 14161191059) (lf 878300895061114926) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 8855401011470265925660) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 127557308317776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391773)) (node (node (lf 10330573028832560971784) (lf 1080987066810892384) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 8855301938875533361192) (lf 1548467) (lf 1548467)) (lf 1925315) (lf 3424599))) (node (node (node (lf 9597689991) (lf 711652308504789016) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 6641530511643681980440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 8855401031261475225664) (lf 57729259987013) (lf 57729259987013)) (lf 16175194343)) (node (node (lf 10537246853) (lf 819741998096760862) (lf 10537246853) (lf 10537246853)) (node (lf 1071952929991475342) (lf 7084261378811794538524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16174948497) (lf 9076626827968315326484) (lf 16174948497) (lf 16174948497)) (lf 2007277)) (node (node (lf 12147925139) (lf 864790088998453300) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 7895981169550786134046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 8560262117887677497380) (lf 123709622509769) (lf 123709622509769)) (lf 3326247)) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 1581245) (lf 7896017206044386557996) (lf 1581245) (lf 1581245)) (lf 15906676901) (lf 3195235))) (node (node (node (lf 40134926082057) (lf 900803493190197272) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 8855148807692109463576) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 90169080578056) (lf 57729796874249) (lf 57729796874249)) (lf 16175194349)) (node (node (lf 9731956871) (lf 1080971123556745246) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 6715389547731715719196) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564352197) (lf 1359910) (lf 14564352197) (lf 14564352197)) (lf 3219847)) (node (node (lf 47832447000599) (lf 963870381587324982) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 7084369466302363254814) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 127557845188696) (lf 794719) (lf 794719)) (lf 3391797)) (node (node (lf 122056462221454) (lf 7379409277394614468624) (lf 122056462221454) (lf 122056462221454)) (node (lf 516143) (lf 8855446056262632734764) (lf 516143) (lf 516143)) (lf 16040911047) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 319523) (lf 6420223621556246741008) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (lf 7584161865)) (node (node (lf 92918464454791) (lf 1008889885857701912) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 7895963151853741735960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147973) (lf 135249057988616) (lf 128106595147973) (lf 128106595147973)) (lf 16175177937)) (node (node (lf 10671480971) (lf 810740302842593320) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 8855211860285916020764) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400341) (lf 1507384) (lf 16443400341) (lf 16443400341)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 1080963977066709046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953443865) (lf 7896071241543333707806) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 8560262128882793775160) (lf 15101321431) (lf 15101321431)) (lf 3506487))) (node (node (node (lf 1089541) (lf 878288798419763216) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 7379481334988652527632) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 7379517383576880857140) (lf 680003) (lf 680003)) (lf 16040960235)) (node (node (lf 7379454313395251101828) (lf 819740898585133084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 8855220865286147522584) (lf 59926403915789) (lf 59926403915789)) (node (lf 15839396036) (lf 90169349013516) (lf 15839396036) (lf 15839396036)) (lf 16443662517)) (node (node (lf 79724190736521) (lf 864785697394393132) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 7896026204447548293148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 135252279214136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490065)) (node (node (lf 7896026205551489900690) (lf 963880284506996808) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 833265998702641304) (lf 8264925063722461151272) (lf 833265998702641304) (lf 833265998702641304)) (lf 106994141370981130044981282) (lf 3178821))) (node (node (node (lf 13221798021) (lf 963877532305375248) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8855301925681393827856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855301946572114755638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941733)) (node (node (lf 9731940491) (lf 1080949679992627228) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 7896107267041817853976) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 1212436) (lf 53331750363153) (lf 53331750363153)) (lf 7986913369)) (node (node (lf 15944596496403) (lf 900827139535339566) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 6715371534432717832222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288983) (lf 135255500439656) (lf 6510288983) (lf 6510288983)) (lf 3359007)) (node (node (lf 119307280507017) (lf 6198790635077291409424) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466222563498) (lf 8855401018067335692328) (lf 104466222563498) (lf 104466222563498)) (lf 7852597349) (lf 3440987))) (node (node (node (lf 11208351879) (lf 783715955561054232) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 8264843990133075312664) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 76974940848136) (lf 57730333745223) (lf 57730333745223)) (lf 1080995317913796782)) (node (node (lf 17043571204103) (lf 900806791725080606) (lf 17043571204103) (lf 17043571204103)) (node (lf 3691421747) (lf 6346436651858344083484) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 91269531746326) (lf 123709085524113) (lf 123709085524113)) (lf 210014640652350)) (node (node (lf 10268876933) (lf 1008905279020490804) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558581) (lf 7084333437505344225310) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622395033) (lf 135251071254566) (lf 123709622395033) (lf 123709622395033)) (lf 3375405)) (node (node (lf 103914386137229) (lf 7084252365015470014480) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548461) (lf 7896026213243641315372) (lf 1548461) (lf 1548461)) (lf 7047274535) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 8264961095818015064110) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 108807456308923179341512744)) (node (node (lf 84122371432581) (lf 734173611149213724) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 6641602569237720039448) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 7969930263337716285448) (lf 128106595131529) (lf 128106595131529)) (lf 7986896947)) (node (node (lf 11745222791) (lf 900812295390167080) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 7379481341585722294300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443285653) (lf 1769560) (lf 16443285653) (lf 16443285653)) (lf 3547567)) (node (node (lf 87421443301511) (lf 900827140743299136) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 8265042151815214858270) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 8560181070686570725444) (lf 14967038111) (lf 14967038111)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 878296495001272336) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 7084360451406527102992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (lf 1941613)) (node (node (lf 2885804043) (lf 878307490923020316) (lf 2885804043) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 7896017195049270280216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129756332327052) (lf 90169483231246) (lf 129756332327052) (lf 129756332327052)) (lf 2023543)) (node (node (lf 114358941237388) (lf 963864889196724268) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424645268) (lf 7896071240443822080028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 127556503011396) (lf 119311441748119) (lf 119311441748119)) (lf 3211543)) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 8855247895680004816936) (lf 499763) (lf 499763)) (lf 1876163) (lf 3162439))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 8265105194513416765456) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503909063) (lf 8265105215404137693238) (lf 15503909063) (lf 15503909063)) (lf 7584211051)) (node (node (lf 86321394720901) (lf 878294296917508126) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 8855401009271242670104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1843409) (lf 90169885884436) (lf 1843409) (lf 1843409)) (lf 7986683961)) (node (node (lf 29139004465157) (lf 1008901984982138926) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 8264898036627138740254) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 101166076067876) (lf 6510288969) (lf 6510288969)) (lf 3490079)) (node (node (lf 119309428007049) (lf 6715299469142098378768) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575901) (lf 7084333445201925619756) (lf 4362575901) (lf 4362575901)) (lf 7852564549) (lf 3375457))) (node (node (node (lf 13356032135) (lf 878300893584719896) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 6420178589958019465240) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 101164197019656) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913489)) (node (node (lf 9961448974183116652550) (lf 963877533244899358) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 7084306414808068325404) (lf 12282405043) (lf 12282405043)) (node (lf 7718232147) (lf 91270471270436) (lf 7718232147) (lf 7718232147)) (lf 1974497)) (node (node (lf 12147990677) (lf 864791188308672547) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558569) (lf 8855220868584682405918) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 127555697705016) (lf 761931) (lf 761931)) (lf 3506477)) (node (node (lf 103364630315148) (lf 8855139796094808195088) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (lf 7986798631) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 7084324422609508073488) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028280) (lf 8855301942174068244526) (lf 175926223028280) (lf 175926223028280)) (lf 132506789159081)) (node (node (lf 110511187370117) (lf 878294296783290396) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745468587) (lf 8264916047727113371672) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 81373255860236) (lf 128107668906121) (lf 128107668906121)) (lf 16577880275)) (node (node (lf 9346855575561) (lf 1008898686447255592) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 6715425576528734748700) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154513055892) (lf 1998964) (lf 134154513055892) (lf 134154513055892)) (lf 3326217)) (node (node (lf 118209782161559) (lf 963877535526600768) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 8855446048566051340318) (lf 106115288719513) (lf 106115288719513)) (node (lf 12986944728738600517712) (lf 8560262135479863541828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 878300893047848976) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 8855247882485865283600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259480481796) (lf 8265042163909842763828) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1941739)) (node (node (lf 11476787339) (lf 963856087935901724) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 7379517368183718068248) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 134149948997646) (lf 16040845455) (lf 16040845455)) (lf 7986667575)) (node (node (lf 3422740499) (lf 1008913530458210348) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 8265042150715703230492) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 127556637229126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537)) (node (node (lf 48932092846101) (lf 1080981565829988387) (lf 48932092846101) (lf 48932092846101)) (node (lf 417835) (lf 8855256902879259574312) (lf 417835) (lf 417835)) (lf 1892547) (lf 3457353))) (node (node (node (lf 4764852231) (lf 702645109250031640) (lf 4764852231) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 6198808653873847435288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (lf 7449927727)) (node (node (lf 10537279629) (lf 810734798842003486) (lf 10537279629) (lf 10537279629)) (node (lf 131404458746023) (lf 6420178592157042720796) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948553) (lf 129752305074196) (lf 16174948553) (lf 16174948553)) (lf 1693418338862694456)) (node (node (lf 10268876947) (lf 1080971124630487086) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 6715389548831227346974) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 8560118002699601379364) (lf 15101272279) (lf 15101272279)) (lf 3162407)) (node (node (lf 7969822186296669536392) (lf 8264825971336519286800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 6715425585324827770924) (lf 12953559221) (lf 12953559221)) (lf 16443580645) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 864780748853870616) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440740) (lf 7379409281792660979736) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259970569) (lf 118756383326216) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662138960)) (node (node (lf 9731956875) (lf 1080950779503992862) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 8855193845887406506012) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 118758262374436) (lf 16309215443) (lf 16309215443)) (lf 16107962560)) (node (node (lf 17044108140551) (lf 900819991971561526) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655849) (lf 7896017198347805163550) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 118760409858116) (lf 6510321693) (lf 6510321693)) (lf 3277107)) (node (node (lf 1288081174635470862) (lf 6641539514444890226704) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228309023) (lf 8855337969871575646252) (lf 4228309023) (lf 4228309023)) (lf 15638257863) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 702640711203520528) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 8855211853688846254096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 8265105211006091182126) (lf 106115624304824) (lf 106115624304824)) (lf 1049465172316979368)) (node (node (lf 110512261177481) (lf 878297595318222876) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633859947400709554314) (lf 7084333434206809341976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443753096) (lf 101164465455116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852564533)) (node (node (lf 1224988445433233416) (lf 878297596391964716) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 114361557975096) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 118208171532423) (lf 1080969474624847936) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 8264916056523206393896) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401323098192) (lf 9076897076931306881104) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473729))) (node (node (node (lf 11074117765) (lf 878307490117713936) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 8855256889685120040976) (lf 56628540153895) (lf 56628540153895)) (node (lf 1876165) (lf 8855446060660679245876) (lf 1876165) (lf 1876165)) (lf 132507057823917)) (node (node (lf 24740957921293) (lf 1008895937198424092) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674276) (lf 7379562404179991855128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783577230) (lf 118756785979406) (lf 130856783577230) (lf 130856783577230)) (lf 1112522164304265398)) (node (node (lf 12013723795) (lf 819750793317302307) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 8855446047466539712540) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 130855843250256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440925)) (node (node (lf 84122774184073) (lf 1080987063388209219) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 7896107275837910876200) (lf 1548459) (lf 1548459)) (lf 1925283) (lf 3490135))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 6715317487938654404632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8855446067257749012544) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031)) (node (node (lf 11610988677) (lf 878301993499017246) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260750) (lf 7379409283991684235292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948553) (lf 1228822) (lf 16174948553) (lf 16174948553)) (lf 2007229)) (node (node (lf 86321931657349) (lf 878307492533633076) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 8264916051025648255006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 9076770951952484466724) (lf 123709622509721) (lf 123709622509721)) (lf 3375401)) (node (node (lf 1279055281468375052) (lf 6346382602065745772560) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (lf 16443547845) (lf 3260771))) (node (node (node (lf 79791760533807327459983364) (lf 900827138058944536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 6346436649659320827928) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745161) (lf 91268592222216) (lf 57730333745161) (lf 57730333745161)) (lf 16175194345)) (node (node (lf 96217938927759) (lf 774711505823563816) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 7084324429206577840156) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449555) (lf 101166210285606) (lf 16443449555) (lf 16443449555)) (lf 3227907)) (node (node (lf 30238650327059) (lf 963877534855512118) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 7896026205547059920926) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 135254426697816) (lf 6510338079) (lf 6510338079)) (lf 3424565)) (node (node (lf 122058542669974) (lf 7895918111459421437968) (lf 122058542669974) (lf 122058542669974)) (node (lf 516127) (lf 6715425586424339398702) (lf 516127) (lf 516127)) (lf 16040911015) (lf 3449251))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 6641584550441164013584) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 8855247898978539700270) (lf 12819292319) (lf 12819292319)) (lf 7584161833)) (node (node (lf 110510650499207) (lf 1008913529116033048) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044936279962468488) (lf 8264898033328603856920) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906183) (lf 7674728314962298044424) (lf 128107668906183) (lf 128107668906183)) (lf 16175145169)) (node (node (lf 11745222795) (lf 819747502097350696) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 6641611578635998052380) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443449541) (lf 1605700) (lf 16443449541) (lf 16443449541)) (lf 3449251)) (node (node (lf 87421443301523) (lf 1080971125167358006) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543145) (lf 8265006123018195828766) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 9076770962947600744504) (lf 1843423) (lf 1843423)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 756694357259911184) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 7895990169053459496976) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (lf 15906726059)) (node (node (lf 7379454317793767399558) (lf 878301993364799516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068316684945203691532) (lf 6715425574329711493144) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13960249484) (lf 101164465455116) (lf 13960249484) (lf 13960249484)) (lf 2007269)) (node (node (lf 79724123619464) (lf 864785690951942188) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 8264961085922410414108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 108864805060676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522833)) (node (node (lf 7896026202252887867526) (lf 1008916278633300040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495894168) (lf 7084360464600666636328) (lf 864792845495894168) (lf 864792845495894168)) (lf 1892581) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 1008885487810928656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 7896107262643771342864) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430052551) (lf 7896107283534492270646) (lf 14430052551) (lf 14430052551)) (lf 15906676909)) (node (node (lf 95118293049483) (lf 1080971123422527516) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 8265042148516679974936) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843385361) (lf 101165002326036) (lf 62127843385361) (lf 62127843385361)) (lf 7986913337)) (node (node (lf 29139004465171) (lf 963865988708352046) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 7084306415907579953182) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 135255768875116) (lf 53332287348761) (lf 53332287348761)) (lf 3408159)) (node (node (lf 119309428007063) (lf 6346364587667236257808) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 8855446054063609479208) (lf 1548349) (lf 1548349)) (lf 7047258181) (lf 3490139))) (node (node (node (lf 13355835527) (lf 783709902542848024) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 8855139800492854706200) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 90169080578056) (lf 48933166964745) (lf 48933166964745)) (lf 1974385)) (node (node (lf 25840603766799) (lf 900827138461597726) (lf 25840603766799) (lf 25840603766799)) (node (lf 3557187603) (lf 6420223628153316507676) (lf 3557187603) (lf 3557187603)) (node (lf 132505178546321) (lf 101165136543766) (lf 132505178546321) (lf 132505178546321)) (lf 210014640521278)) (node (node (lf 12147957909) (lf 1008913530995081268) (lf 12147957909) (lf 12147957909)) (node (lf 31339772813353) (lf 7379481342685233922078) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 9076734924254977064998) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3391789)) (node (node (lf 10537304204) (lf 7379400270195359711248) (lf 10537304204) (lf 10537304204)) (node (lf 1548445) (lf 8264961094718503436332) (lf 1548445) (lf 1548445)) (lf 7986864231) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 8855193839290336739344) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 7379562416274619760686) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 132506789404873)) (node (node (lf 92918464454789) (lf 711654507528044572) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251147) (lf 7084324427007554584600) (lf 3020251147) (lf 3020251147)) (node (lf 128107668971721) (lf 8560226073697495678984) (lf 128107668971721) (lf 128107668971721)) (lf 16577896691)) (node (node (lf 11745353871) (lf 900827139132686376) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134154915823812) (lf 1900648) (lf 134154915823812) (lf 134154915823812)) (lf 3383707)) (node (node (lf 100615985504407) (lf 963875879145439267) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974313) (lf 8855337962174994251806) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826975) (lf 7969930296323065118788) (lf 1826975) (lf 1826975)) (lf 3473723))) (node (node (node (lf 4630683653) (lf 783715955024183312) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 7379508356586416799760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459221259681833026) (lf 8265006135112823734324) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1639371844329750628)) (node (node (lf 9814001136676590682123) (lf 900809546141335580) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 90673421238057828838834188) (lf 8264952076524132401176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845521) (lf 1163278) (lf 16040845521) (lf 16040845521)) (lf 974935)) (node (node (lf 114358941237384) (lf 963877534184423468) (lf 114358941237384) (lf 114358941237384)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 135253084520516) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 31337759301653) (lf 1008923975214694486) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 7379517376979811090472) (lf 499755) (lf 499755)) (lf 1876131) (lf 3211591))) (node (node (node (lf 4764803079) (lf 1080953530431176720) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 8855401004873196158992) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 8855401025763917086774) (lf 14430036103) (lf 14430036103)) (lf 7584211047)) (node (node (lf 95117487743109) (lf 774708756708950046) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594852390) (lf 8855446045267516456984) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1974481) (lf 7969741118750436147220) (lf 1974481) (lf 1974481)) (lf 7047159865)) (node (node (lf 10182836929063844724740) (lf 1008901980485607470) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 8855193846986918133790) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287234073) (lf 118758262374436) (lf 53332287234073) (lf 53332287234073)) (lf 3522847)) (node (node (lf 828746454143238280) (lf 7084234350616960499728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 7379481350381815316524) (lf 4094074925) (lf 4094074925)) (lf 7852564517) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 6641539518842936737816) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 13577312605488510992464)) (node (node (lf 9961448981879765196806) (lf 1008895937332641822) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12148170899) (lf 7379454319987958022172) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 1343524) (lf 1761491) (lf 1761491)) (lf 1974465)) (node (node (lf 12147925125) (lf 864791194952532022) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558553) (lf 6715425577628246376478) (lf 35737953558553) (lf 35737953558553)) (node (lf 1558297154291384394) (lf 129754720993336) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3359023)) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8855301941074556616748) (lf 4362592287) (lf 4362592287)) (lf 6912794663) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 734170311808974864) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 7379472327789397770256) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223011896) (lf 7896107279136445759534) (lf 175926223011896) (lf 175926223011896)) (lf 1080992019110461640)) (node (node (lf 110512261111941) (lf 774708756574732316) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 8855211858086892765208) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 90169349013516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1108019665060905138)) (node (node (lf 44531361898509) (lf 1008913530189774888) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 7084360458003596869660) (lf 134702322573477) (lf 134702322573477)) (node (lf 134154915709076) (lf 2015350) (lf 134154915709076) (lf 134154915709076)) (lf 3358987)) (node (node (lf 100615985488019) (lf 1008911880586788928) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107875993) (lf 6641602578033813061672) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457348696) (lf 9076734941847163109446) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425))) (node (node (node (lf 11074084997) (lf 819744752043212816) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 7084369458605781860368) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 8855337974269622157364) (lf 1646789) (lf 1646789)) (lf 15906726061)) (node (node (lf 93468018966667) (lf 963859940924637212) (lf 93468018966667) (lf 93468018966667)) (node (lf 130304812884133) (lf 7896026202248525037592) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783577286) (lf 91268994875406) (lf 130856783577286) (lf 130856783577286)) (lf 135805928259798)) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 8855337961075482624028) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 135253218738246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490073)) (node (node (lf 10330573028832560988180) (lf 1080981565829988419) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414164371881738282) (lf 7896071247040891846696) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1892515) (lf 3359063))) (node (node (node (lf 2617434119) (lf 878287699444989976) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 6346382606463792283672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 8855337980866691924032) (lf 44535120453701) (lf 44535120453701)) (lf 16175194347)) (node (node (lf 11611021453) (lf 878300893987373086) (lf 11611021453) (lf 11611021453)) (node (lf 855780147877691534) (lf 6641539521041959993372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027399313) (lf 130851816718356) (lf 14027399313) (lf 14027399313)) (lf 1693418338057388088)) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7084324430306089467934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 8781478931584518651940) (lf 14564384969) (lf 14564384969)) (lf 3227943)) (node (node (lf 972878684850667656) (lf 8855121781696298680336) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (lf 15638241477) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 864774695835664408) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440712) (lf 7895918115857467949080) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333810761) (lf 127552476479496) (lf 57730333810761) (lf 57730333810761)) (lf 1657386792527921232)) (node (node (lf 87420906365063) (lf 1080953531370700830) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 127554355527716) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 30238650343447) (lf 900827140072210486) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 8264952079822667284510) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 118761215164496) (lf 1826911) (lf 1826911)) (lf 3309875)) (node (node (lf 10551960982613777367054) (lf 6715326490739862650896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 516151) (lf 8265105209906579554348) (lf 516151) (lf 516151)) (lf 15638257831) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 878287698908119056) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 6641611572038928285712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (lf 1080992019110232232)) (node (node (lf 110512261243017) (lf 810737553593761820) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 7379481339386699038744) (lf 1417261) (lf 1417261)) (node (lf 14027366541) (lf 107761535320076) (lf 14027366541) (lf 14027366541)) (lf 1675403390463279156)) (node (node (lf 1225023080250851340) (lf 810742501865848876) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025301) (lf 8855247889082935050268) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 118759604551736) (lf 65426915254295) (lf 65426915254295)) (lf 3375377)) (node (node (lf 118209782210711) (lf 1080969471201927232) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288604825) (lf 8855211866882985787432) (lf 106115288604825) (lf 106115288604825)) (lf 15101321425) (lf 3506497))) (node (node (node (lf 13221601413) (lf 900827137522073616) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 7379562399781945344016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613957) (lf 7379562420672666271798) (lf 1613957) (lf 1613957)) (lf 1974509)) (node (node (lf 24740957888517) (lf 1008892084880957468) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062944631225090188) (lf 7896071238244798824472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783495310) (lf 127552879132686) (lf 130856783495310) (lf 130856783495310)) (lf 135805122822326)) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 6346436652957855711262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 127557845188696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693)) (node (node (lf 101715094462613) (lf 1080987068958376032) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 8265042157312772997160) (lf 1564851) (lf 1564851)) (lf 1990851) (lf 3539287))) (node (node (node (lf 11208302727) (lf 756694357796782104) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 7084252369413516525592) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 8265105225299742343240) (lf 48933703852103) (lf 48933703852103)) (lf 16175194287)) (node (node (lf 11611119757) (lf 864780749256523806) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 101165136543766) (lf 14027399313) (lf 14027399313)) (lf 1941693)) (node (node (lf 99516339658901) (lf 963869287243235380) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 8855211861385427648542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 9076843009546522525732) (lf 15101272265) (lf 15101272265)) (lf 3424553)) (node (node (lf 1279072875734867988) (lf 6420169578360718196752) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12685058205) (lf 8855247897879028072492) (lf 12685058205) (lf 12685058205)) (lf 16443547813) (lf 3342691))) (node (node (node (lf 79791760605864921497911300) (lf 963853888912908312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 6641584554839210524696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135164195684672269221896) (lf 101164197019656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175194321)) (node (node (lf 10671497359) (lf 878296496611885096) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864371) (lf 7379472334386467536924) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564352149) (lf 114360350015526) (lf 14564352149) (lf 14564352149)) (lf 3260675)) (node (node (lf 47830836371475) (lf 1008906383028650038) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638497305) (lf 8264961087021922041886) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 130857453863016) (lf 778327) (lf 778327)) (lf 3359031)) (node (node (lf 122058542669966) (lf 8264852992934283558928) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (lf 16577781927) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p29925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5438a47018f961c023d8c7cb0f611c763e5871c8f231fbc3da47618fde1d82391c7ef0e451df63fe877c8ebf1ff43af4777900e1dda38bc8070e2d1e36405878c815f202c057477f90161dfa37fc7e70dfd1bde40186f68b4b1f7c2d2478f8fba16922b7c7c90add1e363e0856e8f171f1c2b747778f8615ba1dbc791076d1dd63c683b68ec71e3c1db47178f160eda175c77705d51bfe3ba82ea85271d8c14940af8e2e02ba003c6ff000d1bf637e80068def1bdc00347018e02001a381c703000d015602a8ea09d1b15547464e99839a3a62741c20b1d05398602c8e609bf310046fc429d841e0a7212cc20d04b1095e1068256846b082c11a4233841608ca117c20b045d08c6105823084ab083412a44538852114a17bc21105ed08b6105822c9c4701b47114eb787860f041ac4eb5804616d412c42c3830e008a15fc2bf077a0b0a759c65f0d113ac60b8801901c137762028ddc8eb71e543ad4347868e0f12757c5f90d6d38ee2bd8e3a9d5b163c25b4eab8e761032298c5310d6d090e10282428feb081475082cb0fe9110e2f184428f8b041c0114433883e171c21947bb8a4615bc3dd87fd0f893aa609981b1030913fe27f8572896712cc2b9471990061c623c4c80b0f120eda74fc5f51d3d1a3e34786b68397072c753c035014538561068e14900b17543d7c5f30c311e9e3d3880500b21eba752c3ff06ae0eec20e402f805e04cc21981850f4a1cae401872a86330c6418a83c49d4739bc35f4e9f8bae3a7a750c5e908851f6e40287db0b49096e106825a890b17d424285d70c391ebe3d78e609d3f121430b4dfd85360f123fac7b104821f2c3ac453d8bf237f4298c5b90cc914b6298852d0ae514ee29d85710a790d7e2ac8e3886bb0d741df835e8eaf1d5c38dc7f50e353a76005800903413a6e00481a28e631f9c3984e9984fa12540534e9789b2392a196c22702de0ca619683bb06513a562bd83fd1d271b9c748cdbd03e53a3e2c584470a693a362c285a29c2b01b470a41a982c2144a0d2c1a900260692745c20b007a08b2744c3ef0afa38fa743c13702e13a162af85a28ed71fbc3b54e838bc208d2281c5030ae53a0605880e09cff0ee473ec58903fd39ee0828022869f0d3c1a483c49cf310141ab4e77826e068a73ac5a90cc9372e6e582d09ce705b419346bf8162044235dc58b0ae516ce35d85b30d7d378e6f185729ce305640f44e278802389a737c58f03f939b640a8793876e1e8c3c94e6b8682203c3c1c7fd0f0538962048e248fe7100433246cf8f5e20143f946c98d921b3a734cdb7073e05c2733c4010839399627886969cc700542e14e618bde110e21084429cbf0bb41e24e5d841a17f42e14e5b8b0e12e272cc4fb0ae51eb63d688030e21395e27885728917122c30b4e558be21862729c377071230fa3fdc3ed081d1c1e38387fa8863107c2184e5190061eb2727ccef1a1e099467d421d8406087227ec4fd0ae519be264866e9c9b08342fe85c3002e096a725c5870b451a4634885729bab101c6ea4e3f9c7e165a724c437094d391e1fa817703e5391635386a10b85390e35786e29c83166471fc4131c7b1f543eb879e8df7149c13dce110e9102a610580370bbe0c7413d8232814f02a400480a68df3001c37d86f89c7716646bec6e91af736ec3e647358ffa1cd2367cd7b1ada1b346c046c98d9235ac3658d7c8d931b3c3648d729c7313bc29c4e378a0215ca71ac2ed06b138ce27785728f531f2c3d4475382720f12382c7050ea538ae26684a68e1b1d3c2cc870d0fb11d1671587449c63192c16e425d841a0972717c10f05b938b61f184169c57202c3e64e2982d60564011416582aa05940114e27852a0b72712c58f021e07fa711c20d0c020972710c4cb094d387e31682a89c3b13bc28a4e1b82c2145a70cc63f0c922fea70bc8050f4d3856300825a8f6f202c3db4e138e4a1f3a3b3c8070ecd1ef63eb87bc9c231c1c3dd47858f7a1f5c3c24e0f87b207aa706c7a90f961d42705c3d71bd935fe3038d7e9c130f9c0f54e078c0e08546a84e058c0e01d46414e038fd219ca404c80910161de2700c29505b137fe2f986169a931ac46a446218b4e1ae230fc61f0b4e18826fec5f90d711fa6404880b0fd137ee03a8c6a8fdb05bc21f85168e131c243f64df987ae10726fbc39f083937d61cd8db49be70d841e182e09be3036c0f54def841e08441e24ded852a0b026f5c19503a137a61f286490dc1379e3848723023d1cee3cc8725900e1cea385c70b0e4937961d18d049bc704fc0fe477b900e1dea6f0c42b0ae5377e1898dda9bbb0bb46edc29507ba0f120afc3df02be07a2387c70f0f6e149a6ecc2e50681375e1cb81d69bab063c0fe475590061d526e9cdb1082937460738cae9b9f1e5c2074dcd902a103c3d0c70d0f41372e37488110ee71fbc3b9476f90161dba6e4c1370045371e27785129b8b0fbc2098dc383ea37063cb8dbf90161d126dec8130e9b1f5c3a64dbb901620226dcc41d07760d626dbc3991b6b0f5420e4db3882636c6404880b0f2d36be1d982ac9b5b037c6d5c3e303d536a61f68da7879a104c05e879f03c21d0638587409b4b02f40f0811f0e431cec40387209b470f9c20bc16103d1105620b83ab082936862ba83cd03bd16762be83ef03e5166e2ce85690b35367e1b783eb0829) (ReplayFast.packedGroup 6 0xfc43578f470dcd40560c7840706ad404e26684a8868b0d1425e50118e1a07d2807c4cf09510d1635f8067096d0ae601e82b904690d0e1a283b1068504de02e8137037a069a806c39f04fd17a602c85e89cc7005c731500b8c4a19ec3325009899612e2802c03d20093fe62e98ff8a00f010428b41d3832a074a802c5db057208c2801c58303e940066e084109fff1dac3ce4ffd8b063cdc6de8e469ff710a425b4ff98d0218627fbc427094d3fd62fb86189e0f160c7834e5d8ab2114a3d4c6251cb91a0e2e98683091e185a3a8c039006a144210ec21d0f521d427f9c57d1f851f963f287a98f5210d27f8c429097d3fbe1f784108bc3180403685e08c77091c1cb82868c6318c431d85c29fdb1e0c3cd4feb8aea3c0a0cece0900763e320ccc199033a008a7f4c4dd0c7e3f9e21b84a49fcb15ec2ba87769fc713bc2ab85109fc30a6416e46a38d461aa42e14fdf8af63bcc6bd85969fbb01d40914fdb880e16340cf81fc9fb3101c0c781f89faf16340c881fa9fab16340c881fc9fa7101c0cd81f89fa315d47db4fcf87ce18fc26786e11f9b38dc2524fcb8aea3edc70985969f9315d47db8e130b311d163a2859a9f8f166c08f8fc58e4e1f627e1c1f505631d142cb42ab85620ebc1554fc18ab23e527dfcdbb1b7e0ff47ba81f50c96038c25f4fbd8b1612fa7ddc4ef0b16111c2ab8e8f0a6e1ab40b98e949f73133c25e4fb787a602f40f04fb588061bd27d9c24705b53ec607d844f09753ebe126835c9ee70e2c7b94085810a04ba7d6c799081d3eae1e58f529f5303547ce4fa7813204c27d2c4d1094d3e8e2ef82349f430e5c126827e85bf162c22784be85b70b7c1e082da9f3f02e47cec16103cd3e6e31f84a49f33091c1ae4f9786fa0dc46124f9582c214427c9c2471f233adc16c4f8f81aa38227c6c3e703d13e2e6d886e69f1303540f34f878c9608dc20082d89f0b084c1544f83880237da7c0c44f09713dfe26685a29efb0f6420b4f7b80ca095270ace1509753de626c8e8c9eef19447bac3fd0b061ba27b9c6070db10c461e7821507020c427b8c5db04613dbe2008df49edb1ac41728e6d0dcd3dae124824f07493da636a8efd0dcd3d9e7468c609c63038c718477d879e0b941b3821506161df41584f658bb608ba3bac7830ee93d8e1da830c9ec319443724f5f848e0b627aec0b905593d6e1178f598bbe176c3704f5781aa383a7aac62d1ea70a34156477d8efa1da27a8c3b1061d3d3e22884ba8c7b093c73c46338c7a18cc2e14f2b8afe3caa7a6c6af1e970fc43734e1787fe385a7a4c10105ad3d1e3de85269e8b0e4c20e47ff8f2a1ffa7a1cdbb1de715ec77940cf89c2168a061c0cf01853d0632886e88187030c0114f3f81ea02da79ec22104fd3cee17683269e731ab40b9835c9e6f160c77947858f0a0d026d5cdab03d200ec063815100453cd611b833e83ef0fd42c081810d6607dc1a087830e913cce2fe82569e631ac43738efd0da53cbe1318d629e5b1e844004f2b8d5e1b9a794c6070ced3c9e1108f231e4b1b6c15e4f2384420c92790c4ef0a6d3c7e0698e089e3b08e419f4f1b85ca1ac411c833f0f06203c7794f198d62311a2aec55d1c953c5e0b383269e2b158474b4f138ca2380a788c0d705813c3e35883409c07380c3744f0d8b123752785c773059d3bb62048eec9e1315142cd4f0787fa1b9c782cdbd03e93c0e0a581de9e0305b40f44eff8daa3bf6383880e9df71e2c4094ef988020b7277bc6b50dcd3bd60bd83409de70fdc778c6b10dcd3bbe2b8850e9ddb03f473e4eeb81fa0b723dec7bd10253ba62ef822e9dcf0ffc1c68db49dcb01041164ee380f6324a770c1730d5a0d6a76fc24705ad1eb62ec822e888b1c8c3a54081809a119c2f780810f5a111273bc1bd1ced3b3e01b82309b93018c6e4471380561c4a75fc5d11d7d1a4e34982f68bc317840228ece864301042ef832104653b761ff8df49db70a741e246298c520a7276cc5d50c2d3b5e176835a8f9704dc0fe471381021f2c3894ed58bbe08ca0c5c1671b8d05060c581409da717641184ed1880236da35dc4ef0d7538362798140886338342184ecf84b609641198ddd04613b362c68e389d9717841184ec980ba070c0504ec7806e08b2762c58b09793b0e030848901493b0601c848d01493afe01884309d7b164437a4e17872a107215ac2b50c4e385a3b1c76b0ec53aee2cb87770f9d3ae614d85c29d4315c425e4e43888212ea70bc0b3053937ce2a88545159919e62f885d30cf218626d2c7251b4135761de81ea901715442a289d282b7056c0a046fd8dfa03b2403c5f30c39200e1ec81e88ffb100c0fc47f5880e07e2347c5f30d1d09a61348d4c8dfb1c6c37e47ef8b1207ea3f3c5451ab91f7e39880068fbb10146f947d787860d823eac58f03f51f2e70b84308eaf15142a88ac48b8f171c30642418bf6114a077c2410eae03ba3e4c57109711f1e060802284d335441348d4a8f87163c0ff47c18c02114a3dac5f508a500be0d8802e8f470f4c6d245318bf214c22f4c5e90fe9122e2bf8e42843f175c24542038406087a217c41f085d10d620f8434848b0814122444588421112120c205048108fe102823e8f0f1e8c3c3474f8f461d3a3a1c7a30e851c9e3d187268f171f5c3c547958fae1f5239bc7d70e6d1c0e3ca87028e2b)) (q (ReplayFast.packedGroup 6 0x2ae4702c6b11a2d35fe1ee91008457453c1c6822b174a2ecc3778c7d978e1ac43288d170a7a344a3f8c3f31ec108ae8a7838d07361bbc11582579e66095a115d14f22b60e341cd83dd210e08ac70286db062600d488387f084af08dc12b825520ee17dc03a8d7f18f908ae8a7915b071a0e6c8438e05045600cc15f508798d6452c03a8aa29c0b453c1c6839b02263b240508e6f00c531f65518e0518410c4e1ee8313210d31ee63d826518f9456e20c914f9bf2453a3f8c3dd04561fc26bfcacf0ca235fa8a7c3dd224a453c3778ee718d13a4e35681731d25453e197914f0dde44da8acc6ad06bd455e73d87d4a2ab1abc7835153889212ea8a8cb6b1ffa2a8a319c6330c56170a8a7c3751a0945361fe85831d223dd28a2c6af1899449e1fe9126a21f2d345438ffd1765433603b85530371421e15983c480c7018c887914d00b632bc86680e7210e2dfa031c05d00c64512887cc0d1546443c5b5514da2962a1c5d9910f169945168a2914b219a32ba8a5d0871bf62ae28a4c1fd00c607fa8a3ccfb195e0b2c6895145974a37ec5514ea39d4607e28a1c0330141450673d81f8a27b111c89e513f8066028a89ec58b096d44ee302867498d331a46065139981a30745b58ced8b020ff477b81811d2131a6628913116fd099e634826d04ce33b2634cc6904c2319a89bcba5178e2ecc5a683f3224544d61fd8f2aa2671dfc39c513187f2448a897c05d034d44b61bb8ac0a2571e0c1a147f180660aea393c7270fe144a635686eaa24f0a5416b8e0101c6192c6de9002a24b100c20e45fd85ba0b5c2fe805f04b532066548c81022a32f2891c651210236f66de8f74a2430b8c195511f8afe3d0274ece9d1d9138be14a84091c5d44760bb8340a23705cc0fe511980ee445e2a981baa22b160c723511381be12a2888c7c90a6d443e0bb8cdca21b3e2c59c510b9fb62b2a884c17b0d6a0d0a87ec14321f9441e1e1832aa20b435437a4e2f8cbe38ba881c3cd07962c0a880c2bd063a37a287fce7b03fd433e32590cea1fb02e40ee50fb8a1a129287cceab03b93d863588f60858f0b1c37250f7877e40ea87ac6ad0c961baa879c0e7023d3d3e33180230f8a3d3a878c29b0c553eae7ff8faaa1df0e44876c2ed207543ae1c38d04a1d302f464d50e78c5a1b6c15482130649439632286e0a1c70f8486850e18c0e343a86fc3e117a602f40ee81430d561b84194862d209943763559070a1b70b8c81d50d98d5637a286bc247202943561f090d38c7e434635586e0a19f038c7dc50cd974a039c5a650cb888e12ea770d00b1dc207ca862c58f0cbe4312864c2130651431e1c38414a18b043c7dc50c384224252718cf751c62400a860c1910f8142fe2c58fb8a103160c8405027a04e0b3a161c18d058542f60a18071039d379e6f3874a9cf7042c73d50bb84420a020d4c55909de06a2163c3b5058e0cfa85cc3f903e91f1608687c4a13f042484f50b78ed61cfa85ac16706453f8e21b8fe282d3055c0b48022a1670e241b88ab8a1631cec20950af831e1f02856cdc1082542ae1f7838920024092834c61520d139ce1ef8e72a1530e1c1c48a86a14f059c19450a585160f12851c3c3077a3ae2850cacb030229e284fc1030045427655c8c4d02f22dfa84dc2f10d2d42661928327008208c284bc931126a170a39bc7370f3d26ee4dd89bf0b8542561778022a1274014195509182ce41c2847c03d0655422e16c908b05b93ae66f78eb9078942361f783eb16fd3b4e01e8ed2a117019412d50898e761052843c23919f5421664d8d0b022e32ba841c11b1935420607381f4a0ff028424d40559ca2015283ec019034d41ee34a85c2a0f307ac2508d0aa0ef31ac67d825580be09526efc29507ba377c15d5075876a0b3a839c173068102d605a829ca0e310dc2b18516a0df132c836c0b9095141ae0b681ec9c37158c21b8e1aa0d3091c04f8286a0cf170c21b906589e2143a831c09f09393e562b18f94a0c30fbc0fa505f8996392282ec3e301be0b0282dc0e303fd41663d08412a0af101c1e2505589ba3f9a780c3df1e01414e0c0858103e5414606f81eca09f0a6476f4385870a1052826c2130555412e32b865b0b85412614a82bca08f111c29d503d8cb219742e1503787f63c4a798c3f71e613d061fd8f409f4302247d04fc189de3f02818c0f901093c0e1e88f029e470f7479147578a9a1d5a175c20905d51bfe10486fe8527081c149500b8b0640f277bc3f71ded3b2e2c390368bf317e48054e7780ba39da3e0c58f20610ae62ed82b8808b0114765406d80da1f02741c0451d05410e1fe8dbf1b76410a822c4031fa9410e2c1903d03e61ab40b985389ec73d8c15350418aea0f442a885971c263faa81fc1e903d602c4714503d87fa1b9a81dc3e102ce1aac1935039848e39e277bc57f1ded3e2e2bf83f10d5e3e2c8145037899a12f281ac3cb081940ce2c18dbf1b7607cc19a86e6a06310240878200a05f15ec2cb4dab87c636aa816c57d0a8a0604293859d0ad60ac2815c5790aea165a814c38908291fd60cf87f48df71bec0f950279b761b9419c8788a04b16040bc81f2a04703fc09450218afa166471d87cd0c9636fc71380e303e9407e6f4864909560afc2ee80450d5608ca80ec58f203703fc0ff50198b2e35ec3734edf880a3b7a80bc56b0ad2) (ReplayFast.packedGroup 6 0x1a6e34d869d0b4946f631f9160a37730bc1c48aaea3730dc461351b79b763d028dac3b903fd1d8e07187f485fb0c1417e8763054d469e1e791a6a0b715dc82d512587b644928d9c301054d46c612387dc9f231014123839323621d34409900b1eea1ab43258f90a3630e4c1fe8583200607cc0718173235f3b7c1e19038a35b197c7d95173880a45ca86fd0df0e7946ae1be84109d6300ec75851a985e640e28d3c7390e7e1e243b5918c9b73091c2018db8a34b00dc7d151a386b2467e11b82cea31b0ed417d82a69d4b063c7524e6b87ee1ad47358ef68e07051c0a6870286ab0d5416b45d9852a37b415e803d0bb208ca8c2cdbf200545ce6df8dbb1dc20f0c71851458d7630e2887c1950b160d7a883c3eb082138c61fe8e30a1d30b94406880f0ef61e0c383830f068206c436a5053806a05c2802c3f520a53a763568f4a9bb71c940ef431f8016004c050431ba26230f2160c2c1057a0c5601e8ed48053435401482df9dce1bd212bc42b084e143a031c6ab232500a60318e250051055e358914480cb046463540298052441202fd1730f2d00a68cf8065005238248c683991936441c6ed90e9017a443c74e8a648053018c3778401233e0f8417c918d073200a47c6819d1bde0c7c0ab831b062a1b841e28d1519de0a642e782df20f2128425184c71a0e00c475f87ab0e0a080c031811300be31ac08c8075195e221c3e2405fa286016c02f8e150cf2393a014c065231a0e6403186ef0802467c1f082f9022646448c086ab0dc24014322825718d633bc6f783c305e24614014907705b2181c7fa8d0ea343126424e84490c31467e8828f6f00c546761e582a8a337163c6f051999b763d2a8cbc6b11dfd18de1ce8636a32b016c24d519387c242643704dbd864e010419242df937e31445ca8dbd004633b43258c630f8a0b7a8c8c01d001e03828bec58307fa07ca819c3fd2065400e1fe9002a16742cc8c845df8bbe00dc191512d80ee31d2874d17d18d6044c593918121d13a76089817700ea337474e8c6aa16742cc8965191a166310a8c7c4111b8244528c6c06323170f5473351898cbe3ee28c3c299019202da8a8c0b922a146165678075178d460e2239008a223162c888517b82f605dc5c85151828607b2847c64b01c60b6a70ace1505b5095e12b803b211d200621b85108f0f1e1c40051379b9a1ba26b7c299016d19c63848670994f35bc6a682a5194d3c167ba83fd0b063c122efc3230bbe08c2883ca9516ba435e7fe8be69b7b31445678b951b7a4452843c6b50dd541de33086630b8538862778557086e143a63ecdbb18fa36d63258f7498fb0fd46df8dbb20060cec071878905160b72634c19b032e008a218c43100d20b5a31bc2ed21ad0cee1fb858320160cec0f944318c6e0b7212bce8101c2004414c86371fc1018e6da8063071a4412014c0290dc2345425184a10b9e341c685846f0862080a12ac63f201d018e8828db502260e6c1cc84190dde095403880a700c641dc12b8e6f1d9200e4710425798d244dc11c915084ab31ac12a825718fa2eca12bc257210d09568838aa280c736d420c83990736044c12a914322f6018a8c0d14300660044070517f9a2e1b14686517d957201d45d9517b9cde01748a14fab9f5645d277ac6b31de945e627784a30a2945de3de852289ef13dc2b950ff8b1e378487f51758796104a739c6ab1ce545a63a490df8e6a06da864c17b1e8d3b862c183fd1b7e36ec77045df8646177c19341a780d6069a2eec4cf097a195c2ee505785da415a1dbc3b7210136d67808db4876f1d341db5099864a176c84c4f1781ce3c1a222c445023936d68828db516220f843778b3d226244945704db59b6a44126efc63f0dc136d61f086ab1e2e36d41e980bd051a43248b48dde9b6b1bbc78b806517f644c46da8b5c9e2f01945e986ab07c202f486f880d1e2e100c8ba82ed181a0fdc79586bb1839437e0328bd307a61c943b390dea2eb42946ef4f1796d60ff435d8c1d1e2e3cac551913990261d348124f1787c21aac78b9138a2e736ec80551718c5a1b8285bd0b7055945be11b8358a04f0fec3b790269e2f0bb478b516d817218b4807516b901a1fc2864c3d30e721d940ee90c9054d377e1e98325064e084c0a18ddea2d30b8c1fd8788858f0fcc6dd877f058e1e228b3c28d054d459613f82890bee09728b1c6bb17ed377e6ef81dca193050c86451618952457e252803f1d0145762c68200a2b71afc0048e80a29f0fec8a5c65105a1441e03a8ba4a203131c09150d18c0a19da854c58f1f713d862c6819f040136d62018db49e5f163c6ea47c381c61f0a793c6511a9139366dd87f09beb1d044094ddfa16e0a9a6b1c4031be909be1378d629bb72d7405e8ae08bbb133c25e865b0b8618c42ee84a49aa30e24443406580ca320e64186410de91bee2c086fa9a973e3418f86e099070f748684c7b831a1f52138c2711aa23cbc641427198f609ac1388d4a8c7b3b248a1805f06c118de331825b05ad17fe0c9863c862f0f0c18b82bc845742a45dc838b158101961ee8065073210741cc83dd077e0f047934065a29e0e6c1c6822b00ca38948874065a29e08ac20082951afe18dc32386ef071a376c18982f100ca39547268e4e80cb453c1158401052a377c1c6839b02260b64713908b00ca17fc8a18c6b00ea))) (q (q (ReplayFast.packedGroup 6 0x13c428785630ae6270496ec58f20f744e44ec44b18aea130440d881f0bf612c473289ed0986279c21b84a50c8a18d472b85c29ccb18fc32b84a51c8a10f46ef904b077641ec732462b8c6a18aa96dd2af1e114b6632286a70dc14b5e1fe8f2aa3570f248d552d58c0e3482969c215070209d2736c28d1cda3d02968c5790a8a165a967c3d103bd14a63578528a5434a8425d51a987f64062752c3951d4936e61c98db8a1bb059c86e5069872e41a27f5c397235135be1e88fea820f041c6b750f18cc243c2810c3fd20413d8e1e78f629f7f160c7df4f6d87ee3db2017c41f005d40b6359902c9d570f3475552cd8d02438a965c0ff025d35f62bd8d7d0b2d3226644846d192549be2a8926ea5930f4c0f052c78e4a4a926facdf51b413ad61068eb49d573aac0f0414182a60502962cdbb22694b0e7a187cca5833bcc5be527381ce49ca95fc3ef204942e631f86888a6f039c85c44538b1614da035c06b08a54af6008800901c14a8676284528c674a844e88547148d0a5e2e182970c654aee2bd83f125730f3472052b78af63d2a95ac57b07e20f2c72052b38af60fc472052b18b364abe71e8414a547082c95152a18a9e4a82835c3df20d5056e279815a84d731ac687826b19f51a9617886a49b1f11d46c752ad8c82438a955c16903d14aa62bd8598a54f10ac2df85b50d7214fa952c3cd03c14a8e10782bca543150c4e9529f93ca277494ec3cb25370fc420952998a9a22ca94bcdc122e94a563588b24a5271c1c36b431787ba0c5a948c3e10d461b8280cc57b20314a3e77e86d8a51b0ff47f9414189e60502941c20b25054a2e2a68c52a5130344011415b85de056a943c5db1d9d050617781408d4b1a9473252858e4a0782941c20d04fd4a066588d1d022e3272032ccaf00ca342a158c57d056207ca93fc3ef1b8528de5f08a371f962c8293ec5510a9a2a0a93dc3c3077a0caa841cd0b210631aa93cc26119dd49de1ef90959bde42541e250bb873a42ea889c643099e444a93ac0d503d549ce1fc8ff2a4e31514505526f8a8a2a4a7e1c57d07de3f0a936c7950b3549ae38392698aa21b5a933c5791c7d11fe2a78077098a11fa932c5450a9a2ef2931c5790a451ffe3ff859aa0fb004483e4e319b7636fc14a84051c613f5e07f8fd6a4c303fc7ec525f89a212a28f3d1e709791cee39d9174a4bb0fc46e68f2aa36f46dc7a9525b813204ba92cc4072039495e1fc9024a4ab33c43d68d208ce319c44085253851a0b3a78dc3671e3549465d28771176541b6268906ca49f3a2c256524d84a2198c16d51b7a36e1d9273ace550be239d2925d11d05ca485c3c052498a9605e48b49024a48f1e0c19f524587ee4852921c6350bf6199280dc58f0806406a3b8c6510b060b941fb9217051a20343a387710dd607cc19e82cea08713bc8214f49848e3d2290cc2e5242d42867458ee503d94276850909ca39f0fd490c42f787260e6417b4e63a3fe398c2e1517b9d0608d42ed84a4a14345ec850415d81b205740f651bba39e46ea920cc9b18d60454657523f838607f291ec037014148ee00c8013022141ee6f0907b0ae5398e731801d022148e6108801f002a068c1b05237850209fc04f8616a46b0e74113809304fd043608682daa0eb08545dc4f1d84720dd483a8f1ca43b057490e51a9831246a2919cdcd1ded48c677e86d6a45f163c88d51a7830239aa17ec36707f63c6a0f1d1a705fa078a828c3e320a148b61e88f34a457100c737508787ee421a840c3fb210148a65e3821517f53d967b28e8b1d0612aa913c6270169489610a8ceea4473a2c6785221845e33ba90fc58b2085487606d81e6a4370f241e58bdc8bdb067c3e045eb8bd617b43724c7b9cf631ec0115215a42a445290cc7490f06447290ac7490f06485290bc28d079e1c5a90ac6b12239484e321905ca23b0b941b4911ca423038c25d513987fa44e4795520f86d20c3a8e6c0e323993a4e202824707fa160c81c8e9306b148363b3871724170c0c154516f8e8e1d2c38b877305c645bc16652098b1e481e6f792059be2378c87f4fed85ca0fac8838fed067d480e1f283c4a403091c1cb9014844b089414051ff8036005408851fd86d20d028fdc60300e20a0a8fcc365220d47de1f28649058237a28facc27079a441c79bcdb11e6d46e68fa91b9185d47d61be836b1885463e1fe918ea3e70bd41ac51f1848e101489351ef85ca0c32248c491050d47b612384051c0144de1f89136a3d736fc6dd8e30a3d3192c37151e79cae41da8f2c3c923a5478e26786f4a0c7158c83151e1879a104a8efc3ff1e89421e2bf9086a3bb0b9416351d7880e0f946f791d6a3b70dec7558f02a347082c1068280876b0ed417191a2a3af163c2b98de11bd21924279850123ae12aa8ecc4cf1f99475e06e80cb18d245026fbc4031bed47560bd8e6a858f1ac41635185a30a1e5a8e9c3f1235547463cb8dbb1e553cd63588f34a39736fc6dd90031eea038c8e551a58502469414351cf86fa0e0c56051cd82e61ab432587dca397192c1704f3587ee0dac172858320163c1c7b6880f01c60a2c3c18f3505ad471e31691c6a393052c66251c78d321b828e2c40123870f6c20e51c188023d1234ac3930b1e1a542b94f6188020f6c7a24695821e10041238db91ec20b6c34a86630d6d46fe145823705ad) (ReplayFast.packedGroup 6 0xe042d6800f046616ec2da85bf0dde26ec30c86071b0237e46aa8215126936063038d190042003c1ca817119a5332e2d689b3122e16ec2da85bf13061ae435886ef137618643038d8093673d844c1840103b634642da8021001e16fc35c86b1238639a466548878cca14be35c8f268a5b0be48648d2f084e10ac0b388870d56143c296901b11e514b621585731ffa44e44c189b305da0e341ff852d0a5e0d6a68ccd19110e050c97b91d283db03540f652f782863e328e8c3f123a1474e460814b1a5e259a876c3d525ed35161f083269a5f109c21586ab0a2934668e98d4513364be46978d190ac626aa68cd3010852109c68c837d06e2259c8768982a60316d42d6809b013226ac48b861d0c160e1c6904d2fa5f2158c0e685b50b5a10a421389ab0ab234bc1cb89170c3a182c6968d351a6f117463b4d2f930616d421485bf084e26cc35e86b318f234bc22e8d36a3a743246a2899b1bc2346e2c791d307de23ca68ccc6d1a32117468d51d38b1626cc8e8c3c923a2474a97fc2e506d6469a6a2c6ef0b7e16b42da85bb13764be42b185591356185c4d986b70c0a1abc6a252fd89a2129297dc4270c92035c25552f9828636320ecc09b03b14bde176838d064d4bd6176838d07fe0d5a979ce130b354bc61fd8d7ca5d705cc356853aa237446c2934f9b884e3e6a974cf751049362e47d80e712a935d62a68553110d117e6ba92f308be4bc497492eb1b154ba66ba92f308ca4bc422a85b50b5a109c9748d2ca5e7109c97884291a4d4bc66ba845908e211ac21492eb1a693636213842b0a21362e214842725e2363423b8d8aa5e3119422f8d909aeb109c9788d7525e611542da85ad25d14bce69f92f108b6109c69552f1885234ca6bacd7708ae35d263acd2b1a66117463a52ef881207fa976c55f1c9713347254ffb8b0e3fea975c4550b6a16b430b86871a154ba63438616a5cf10a421392e71a4e118469652e788ae11b469a4ff18b6a16b430b46098c1201e433a81210c96038c7f852e58aee1662971c20704121c5a970c5871bc14b7621392a189be129a914c7cf205d441e1f88410a19321340148966a15f027430c507b8aa221f275fc6990a290d2e4738e4712ed0d1e1a583468c1b189431382dc8b9317243064ce187b240fa3d3c60b0c0a2d3a28dc51b19c2147c69b451b8a3a146c671475b88ae1e9c75f468b898212ea102c2050d160cf42d282458eb60912833ce53156a0dc455e50638d6225da6a3c6691a8d3b8e3578c0a9ca31abc4be435587860d526e3c6511c7536761f7857d1c81366e1b89106862b0c7418a4d97a16236826c9d229187935e62be85991af6402a6b3ca0300ee29f2648c5510b351c560bb83f505611a562aa8dc68b9b0b948ea44b189a6392a243d185082910be1eb8e1680ff1c243e9404f80fe1644027863f0de9013e2ba807f13ca438c4f083c9009e12c426592e080ff1aec03f421f8a9a166a03fc57513d21abc2a2804f0ad2164426784cb13da279c302807f043e3d04779900b13be278c4ec8695215e276c05389c10ace3b8a10fc575009e133c4f684cb13ce1814357854507b612c42b4880f0e0e1b4436b869906c61b8431690371cce277a03fc575009e133c4f684cb0d5e15141ed92d90962187c30b85f31cca15d42b48f411de6402c4ef89e31b722762027c4b10aea4b744f2804f13ba37a432486ef094a27b421b850713ce15343028d990d761a3c4f486af1b35013e2ba92dd13ca12c42b585690b224b8c35d804f13d21514316863f13da1aec1ed903713be01fc4ed86071af101fe4f4807f086e418c35789c12382278c8648ef680ff279c3028d991f06159a027c57525c618fc96e89e509621aec4f4854520ce013c27d821f1d3e15cc2f8858f00fd013e2ba89e9053e4b8c31f92dd13ca0f6c96c84a7257a013c30b87b50be23ab403fc4bb0d5e4a82027c57509624b744f292e30c7e27a42a2906707b64b6422a8495090e1b6c357907b1b2e364c6488d9d0b9a10bc015804f0f4a1eac72887151cc201fc6b3825f1fe941ee2ba85f320f5419e31a863f07b64b6440d881f0db61abc6cd85f320ce185a971c57525ba27941ed84b1094a1b8421b85070dde1aec4f389ed13d2153435786051b361a3c6cc52e193ce15348b052dd8aea0fc425892dd13ba37a432486ab094a278421b83c906fa279c207854d25bf49b43cf52dd8aea12c48ba879f0f2a3c2496e529f842a33ca308c6110d1145862cd8e3d23a542e67ba8e659af6166a258d0b9096213042ba881b103e41ec4f384c313da18fc252843d253e27648b08e650b161abc4f44e659cca12da94fc58f1cca3ab28b0c81b103e3c1c80580e3102a12ec3d0904b0d42377c6f483db253d41ee40d881f086e129432286351c8a170c27885150a1e13fc2ab85630b1e27a483d89c0a17312c42608575217218fc32489ed0986279c8b092dd8d7627a28b0c6af22c217c425d8ead2543038c78389d8a2c3392421b849b092e00cc2b18e8113824b7425c50b9896213042ba84a5086e279c26189ed0cb612dc25d8ead0b16038c4ec915513d112c62608575096245842fa844913ce130c85c89eca2c312c42ba84c11036207c96f89e7098627b431f900f094a10f48b08de90d420a5a8b0d161257a4a8296fc81b103e10dc22384a513d2191431a85c31c8a)) (q (ReplayFast.packedGroup 6 0x38c1a58575117644e4448434b86964b24946889086971c9491440558aa209c2015d2e104e21bbc7fb80b91ae224ac0158055107e26b46f08577069621f40e5858d1aa634e21a5cff71ae224ac02a8f7d2091072e473834b25c23244138405581724b8413884271eae22cc2ba83d303c21ce439f83db094a1dac974862d1ea625146f0805511ce41ec20083db1c2e31f44bb4055a5c209c407e858d1cce04bc3fe81c31aa500ae3778d7112563fdc05c92e104e215041ed8ff125d2412441f89ad03964b8413884af0852109c6398d291a6234f469d802b08661e9402a8fc686971f4c1a5872321e625121a5c4af0f9a1f4c6df872306963f7408f890f01c63eca974c0b925c209c47ab88b30aea0f4c0f087250f9e4b8481782709ae31bbc7f88d70a5cf049425d41cb802e072a96ec3d91c2d4a9e2bd8fca8397072c0f450d18b12101c0fe50c99ac209946b650b981fa1fd2440c3951bf121ce214842b10e622042c6819f0a7d42be9798d6e994b085465244af895e109c857867b094942be26784aea0ff03f49774e3b817204b23f5c427118119ce1f791748c130fb4209451b8b6a16b42148017001e109c30444b5a5c209c2257c7eb0b6a16ec33284af1c7619cc47d851b0a82192c21484b50972161c85c82708fd716d42dd8665095e38ec33988fb07fa146c2a0864b085212d425c858704e21fac46385751af91fae2dd85b5095e10a425a84b90b0e09c4339858b1372109c25386651c7623ec1fe864b085603544d68f7510261d3486844b5896a3782339d2e120fe16d42dd8665095e38ec28d85410c9609c426481130af6432485c8427094e02e4252862d215e19cc46887eb0ece380c1d983ab055919ce21384a50c5a19ca83fc5b50b761994257851b0c9638ec2a0907f254e20947ba858310261e5496e856104e14b76213842b0b36165c4d68f95009d4a9e71d8429084e040425c84a70b16161c06a82710a824b741fe8f751afa204c2ba87950ac6166c26188b2a0ff38ec2a08429084e41fc08084b9094e162c2c380d5254e09c2942d2850f9d4a9e96e83fd254e35f42ba8856a5bb2244476848b1af640aa953c3fd227235f42ba88baa0ff209440c8de10b1644e44224e5191f6222c89c89b8919b1ac472847b387fa35f2122c2450f65182630c907e895f133425744fd884e10ac27f84fd0a2912be37a85b50b76199426884af0a36192c26084cb1c4a09c42a0859b0f9a1f4c6dd87230e124ba49538dbb1c4a09c4214857b0dd20fdc7df88fb11ba18247b088cca54f10a47df88e6a3a710a47df88d09cd310a42138e68a15f109c06f84a69c7710a42c7810f097119be21584271f29146e32585bb0b6a199471d90af1c4a4b841388429084e132c24c8497094a129c301862d01aa37847c685770b1639dc33792e90dc63dd435688fb11da146c2648d388cdf204438491d311f619bc41251d390261d34213842b07fa19c44dc90d1a04a3e5444550af9c4a4b84138845f085210ac473857b07fa3dd440988150e9a1e840f9817308a636b44d2892b204a45d443e8f7d131938ee2dd85b50cca3894970827108be192c21390af11ce22cc1fe8f750aea38ec40684c1135a1c9425392fb01724b2449550af8b6a16b421484270996126424b90af2193109c82490978c921292824c4271e4f46442534ebf87b21072734ce690931362e6c588509cd316d42d68429084e125c04f86189b3b0fbc8f04d81a57e37047f74d539aa621f26b8d2e70852109c6948d3108b634ea6a9c547134935462ba83cd1b3926b66a88851098a26b26a8c4c9098620fa68dce3d082134662608f9a99af085444c8d6f10c524ee44e8d6f127526fe2ba87a28b2b16547098d6e9367052c0db49ab8aa21514440499b880e063c76b4983885216340c88fdb254d24d60ca853a84e3378449a90c904e21bbc68d899a92cf077c3928799220d254610a8d4c926b09c448bc4e31f3523ce0b38d2e91830354253463781aa41aa138c63704e23e3c46046378c6e14b44cd4637a19218dc49a82f9001e16b411a85b50b7e33bc10a891711e63d8435c8e05130523ce4df85bb0b6a2544332884d8ca2344a31bc2711b5a2302296c40b0de909c64df8d190b7616d42d685bf084e09c44cd83cd0a5a18dc864884d06fa10543cc872503ba02e405e84ab0c92425a31bc27113360f344d58d9b082a104c4c1838706fa0fb41f7891712ce254431b88f2935709c44cd83cd1a32109c3cc879d0e4a1c240ee80b90956129c96e862d098226aa296c9bf04e2266c1e681db1a32008400784271aa210543cc879d0e4a1c240ee852d017205c425584a705f218b426090c909be26ae86889aa8a5b09c44cd83cd1a32109c21581dd0172145436d84aa84e316fc2d685b50b761bbc4dd8cd706c626cc4a8852d12ce0f440ed8d1904e2354c6b8839313060b941878e4d0ef135c62df85ad0b6a16ec4dd8d19122e18643038cd284e316b42da8021002e003c0b881c9073e245c11982590c3209c26a9c42708563afa66bc6ef0b7e16b42da85bb1376354c4d989510a5a076c332865112ce3464010800f19ae35c40b8836b085e260a6a9c9b312a214b44b383d10b7616d42d6800f0b7e10ac49a82350dde26ec33283fb0ca235c46a982fb1cda15dc2b94ccb8c8241224d9cccb0a5a26cc0ed8967122e) (ReplayFast.packedGroup 6 0x95c2c5884484af47443f5883480431f346df858b0b1e19ba007c5751032005c0ed800f10621f3c3928fb7004221e44288da111a20bda010c591002e35bc434892919062572007c5410042003c6c682570d5605c243ec0170aa221e2418c575095e10a44184819802e165441e881910e71544434c38910a315d48178e3d062920c62cb859b0aee130425b48298992166a412cda50f9d1fae0b68d2e8e8b0f243a247a59b7e36ec2ce92eb1e9519be00b887911c619bc4ca45bb8b1e16ea3a2c37b08211a0e2048eea8b7712bc21480ff097d16b62c6907e8b2b12d448b84fd8b22005c37a4315879a441a17bc2f7002e0e241c1895c85ef005c43c837d10d900ae0719146803b162c4a54017802e4bec0154017a336005c41286ef10a200ac9708271084e00740278649094a13041fe90211b8e20c215ec3fd204a096e2a3874484b31f342cd41a38756078200bc017003b36b40154017a336005c377802b07ae4b8413884270fd619246f484ab052a37e417b83150579005e8cd92e104e2096400b8d751356154443e8fbb10b9005e9708271233615ec12c86ef002e40647ef83fd10ba23ec44888dd1dce13242ca88d6802f16d42dd825b0b7e16b400e8e630d5a096437784af0852008400b84fd0d0612fc2c588cd034614d61ff87a489fb222c42e913110d1007612c801d0d6220a200ec25904b600743568403085210ac3418863119a163427e853490c70e3471a401d880600ac1eb85b50042005c007801d04ba3d1475a4683a5c209c434184c919221f343e78dbb0e4a24ec416c57b1e8120a635686af10e51b1e2a890ae8d074b8413886ef1116231c4b583478af6410212dc4af0056126c14a840107ae16d400b841d05ee0d1c12d42f7880200ac1eb841d052a00842df82f70789096601584af04b220b424d42598d0616d400b86c704b2218c356904510522332431c5b5002e1b1c12c84af0b7616b42df8e63228e16d437785ad0c32255487089028d8f1a0c377802b07ae4b8413884af0b7616d42d684290b7e0e7c6fb8e630fd61b1c3578fbd12951b1e97082710dde16d42dd85bf0b5a398c3638d8b107f1324365c3fb1b8d1b1e97082710dde1ab42da84290d8e23ec1fc86b10d5e3fcc4c389b90a8224d2363c4c9197632e436386cb0d9a330465f8cbd091e3b62341c683105b00ac1eb84af0b6a20b420082951f062204845482d805616d400b842f04b91a0e68b86830b6a16fc82286b68d0712bc015849b1a2e16d42dd85bf0b5a398c25784291f7a1ada24dc4011c010d2e661826f9aca0b2c6c141cb895e10a40e540d381a60aea118c5511fbd072e26d84ba80571bbc0e5834b105a207c24d834b25c209c401584c10462072c431883f0f9e1c943e68dbb105a231c2bd8f41113a09bc450800f0b5a08d440f8899232216d400b855107063f7c45386830142225403a8cd718cd1a0e1c98247194e35ac341828084df20fc3e98709039620b4463802b0982438c316826e905b4b84138802b098208c40e5834b10c615d441f87cf0e4a35bc4598835105a0f4c0ef88d1828634ba459d2e104e200ac260823103960d2c4318575107e1f3c39287cd1b7e3edc459858b0b1e24bc33788d09213050c0ef48b3a5c209c42ba802b098220fc3e787251f6e1f3445984af0852474c08784be90c712bc214886310ae20642ba8fb70f461c9407187cf25ca12fa41fc02b09824b8495482708f4b0e3476b46c18b1614fa337c3fd2049072e01584cb0056383c05c8f571bc215dc118866f08be20fc0e5887c8cdf00ac70784a107b207a428586e0839713042c781ca89374b841388575022608c401584c1084e464442b88c7192212ac3e9862d0e1209be33b86050cdd09a613490c904c209ba118c7a5001e16b424d82310056411420184c125c209c42da85bf0b1e375436080170042003c00e8e251d6a23344848cf91a0609841318d25247e31e2484c91312124b0c7844829872a063c1ae47a58dde0d2c01584c125c209c47be87a5080220a48e148ff8d6235e2414d2e104e216d42d6849b0c32003c118834b005613042578017072a096c16d8e4f01c623fc41489bf1129126e7be849a913b20c448e8fb71139248e2a28fca921f0fec73647a592461fac3d2882507f220c224dc49b121e0d2c970827108060fa401584c10dde248e3f587a51062371c428490f873e470a1dbc3fd076d1e963d288b38af616643e687cf1b761c947e889371e8224723f5c575009e1e9644e88c722622242337c4cb1165126e1ed8f8286971344015c429084e00ac1a5849b0136146e2b184988937109c793802b0cde0d2a219c429084e185404f849a869700ac97082710696218c219882d0dde412449b8de1099215dc28d8c910f9a36ec1ec92e104e23d04779891d2382248a219d2e104e20d2c7ab88990aea218c01584af085244f475684bb125e2344071854725190d2e1a586ef095e10a4756802b227a39421a5d2e104e212bc21484271fee02e41a584332092215c2ba83d325921cfc252876b0c5a3d4c4348101097510ce1a58ff7017200ac97082710fd6206426484af085244f425d89ab01c63f1a1a5c02b25c209c425784291a1613241a587eb227a3ab4422913910490d2e7fb802b209202e42578429084e0d2c973849886974b8413884af0852150489e8ead0976)))) (q (q (q (ReplayFast.packedGroup 6 0x33142e8802e93730834105927919f526b620282e0935723f405e889284e3214c05e886081b30b948fe40c7880a0a5416e83e3078a0bcc17a8271018e036401142238126088c13f418b8d56062a4d2c6b1147526861d592848f530b743d482d6932b00a4524498d8b16460a4c3c18106d61acc1fa8dd8930740040f9497d8c92417229bc3ef215a14da315c29b0c5525de2a18973898a166a3eac0ff0fa9251620480fd03f124ae0c8892b0de921f62628c908323064455d89450962312c2a98d0c832324ac622815f18520f244c2837d12e62e047c6819d02a24974627819110f925ce4958c4506fa0f244a28fef23a21e5c62785852085259e88884bb02e6192c8a6494b814631b24a2c92b188a15546278f0123a230a2495cf7d12ce25145c08abb12e631444a58c4f125625762a3817907fa0ac24a5c94517022aec4b98c5112ba2aec4b98c5107b207a40a18c910aa21f4439a8f0118520e0c4bb81bb0aae252a4bbc5511a1925ce55d8945170244e4627896b9d1a168472549679eae28f24aec3fd0afa13042628c4b12ba07d481280e3189e162c22384b892bb15f46df874d0f9a204c7ba864b227a313c49589558a8e165a4a5c0771895251e116929e928b100c1ec89850b1e481249dc547205524de1f883891e5624d66d88314925f15d481748578afa14da280d2d90b1e15cc27884bd0972215c46885010dc1215e25e84b911a212921a2c4cb1c9210dc2b984f109e6170c011885708920d1480485f1232924ae2ba8b29189e0f9c89c8b811253100c9044453888e114a48ec3f10e8909c614a82d71bda09c415d45218a42120a48bc62d21c5244e1e689668e6f06ec39b8410920736fc2ce48fb87de45a40f948f387e2406215bc2b3056e0f1219ac33506623592199cce9066633923adccf51a563404699875b1a71022e04a808b0045003e058803b001d23b60ff83b903d5239e355917921c5238e8448fb691bb16241f381e903d6067473e81fd0162003a46bc14b06f642240ee48d18c4a17ec2e14721823a1c840f048cd8b0622ea463c43901b6129a45dc3fd1b7e36ec80186e91167038c3258eca832706240c9842a801f003c6e448ad801e4aaa14bc00f052d229e00792909143003c861489d801e425244cc00f24ed05a60078168912b003c8f34891801e31a2445c00f18f50b0e00782c290fb003c8ab4879801e41da2eec00f0bb921b6007904a90d3003c8a047c5801e1f1242ec00f1cf5215e0078f4e90a3003c84f4845801e3ae241ec00f214520d6007903e8f53003c3d44831801e36aa40fc00f20790666007819882cb003c0b24631801e18c2351c00f0d451fae0078e288187003c06147c7801e39122e1c00f0b85008e00780228f4b09fc30e446788ce31c422c8c6e88cf11cc2338d268d8321944a08f8b128d1a2e0078ce08cdf0dbc8c745db806a01740de80a28b7f169c35b413b8276378c1dc81e88b770fbc1e685750b6b42c40f0451b86f63602281c4ef0aaa143a25ac503094d12be2648e4088bf0f0c1de832288670854155442b801e03149444429801e03343e3442785ee2a041be8a7e85ef0e0c1c48ba684e3003c2ed87a88397002c74d401d86f2105200bc3ad0821003e97082712336005c0078429084e15ec17b801d0396150422f88e70f4a1ce47e092991b1a050c6d041cb885612bc78380e3039510ae00e82f7001e1ab4215855908be418a215c01d001e10a42158432895f007417b919b001e239c2ac845e8867065436040558792458200ed19b002e003c00e88ed23a223cc46b401d803a3c1c071805503964b842a2827083974b8413880170af63d2c4098795095e10a4345859a80ab4b8413880170af63d2c409879505ee0fc44d2854d2032166c21984c5108900762da85bf0d6e0bdc00b92e104e212bc21488cd0d5e26942a68055108a13142cd87cd1f7e36fc2ce9003210205cc071801d2362244c1c392ae80ab1abc9708271002e0bdc4d2854d08663f0c0718055039626e202ac2f70d5e269497082710a9a005c2bd84330b2e1f643d087cd1b76233419786731e8201544974433a5c209c400785751f5222ea17bc4af0852146c26a84bb01c610cc8aa8433095e146c26a913d002e0fc4970827105ee12d42cac545203110ce21484af0a36135425d80e3227a003c2198017233623b44898387090d146e00784cb0ac639a225ad2e104e215d48cd800f084e10ac7ca889085ef466c35788ec80ab252c718897c80430f346cd40178042003c00b809b0852109c26b851a802f0084257801704e213647fd4017802e003c4c6845f0ab226543578055115a15d42a0802120320ff42dd88e284af0bb47704021804201566d1800e80434b841388017115a20f400785750af600842cc87cd1b7601544718983132a3bdc797897280ab005c456857b0aea00842cc87cd1b7636fc257842907fa400c07184bf0b163cac4ca4021802e13042648f9b1341003e25a800f004201542a8885680ab00842a0805502da363202ac0210b2226ac17b8de10aee163402a825689fb1e5c7f7425784ae00842a0842910da21741e48fef0f4a1e5a12bc87d004313f433782570042378212bc00f04ae165442b83890fd6231c40cc4c925611fae957866f9a32166a2cac7eb05ee4abc2cd84c10b22005c7cd86f484af003c2ca881f1bc2) (ReplayFast.packedGroup 6 0x2034375864b0695233e2e0849307fe16dc35c82630f4a100400a801b0806044407386b119851e962498401123624e41ff8401127e16dc2d7820d0b82082c35c86b119f20854480839f0dde48da131c58304de124c20083ff07d2098c48d8939127e0f3c17288610f4a240410a8367061a1de46dd8ef1127d21861ff8401127e24e417283e910ca05dc1b488610f023c3a430c3ff080224fc1b482e5079e1dec187814302963e3444d426389260ffc467826310c221bc89c86bb12f1218600f83ff002a100c0d085c10b6e1ae41f4886110d624c6358817719c521861729217242a2182131c8cf0b06124c1ff893104c6255a3d2c0990f4924c62e0849307fe16dc48fc6b91c09233e10684930b0620341f4874703ea0fa4374864b0055098e24983ff07d2106428e88cf120e1bbc1c08262919f0b9490b8f1b11f909be249840107fe100c1f485b70b5e083410586f104de247c4678921123624c42bd86b11de63c6c40788fd0f0644743778419246e2182137c69909260ee437085c109260ffc2db86b90c5a100c1ff84010de226ac1f485bd0b6e1bbc20c87f30af609bc4c28957127e3d041e7828d241a2032137c6b11de620443b98a7f041a24e44b4828d04de452a53fc6b106d635ca4d5c8ef12fe25344d5896293730a341e78f6c93570f3c496c58311f70a347b648af89be3f9a44cc5b70b5e1862422c0fd05ad1e96106820b20191b06107821107ae0f1230dc64907ca4a8a2f4c4030925167e1eb86432545119e2338c7484c716dc2d7820d041609a46a68d610c36098c04d8c7e8a3b026494145038b0205e447d44898e2e3eb21acc3d123b50a163288d2283cb07941b4836510e90796435836f12b104562ba8962805f079401781150a06101c202811323fe0ee414292832346115412f85bd0b6e08342444285822616dc2d7820d04160d643d2828486b3003400a801b0146105c1ac44898c2a12243328cfb195e344c2f48d088a070454089800d003609841acc0e119350986107821107ce0f120f2c1e50226003400d8115005e0e4c1cb8c9b01c200547c683e71bde101c20291ff06b2028c130850500ca15cc2cf91e284c3044c006801b01c20f9c37084a304c10d6608991ff001a006c070843704c2132c133c4370db61292130c3e70b7a16dc1068ddf196a1bd4332802b0a061b020f2c113001a006c08a802f0726326c07085bd0b6e1a641f38ddf1bde101c20286f523fe199476541c58b0614da02bc91f10c2052c44b402f822a044c01788fd038a0d8c02b41c591fa0714682800d0036038447e820d002a082c1338359228624940af8379123d00be08a8c9b005e3414089800d00360384130802f0b6e16bc10780150b8208441058359121633bc457892d0a3a1014422889903ca24141828cc4925b003410780150036101c0c7889910be0dec482451d9202044c28e48af8226083410883571cf2101c480851da3fe3744464435987fe3afa130c02f039326e468241c5841a082c64b8c9904c23272017c1151936044c006801b01c20f9c089832f005e07142db85af0b82084448084051089071608a8113001a083c108801b193603840e283ff07b20f120e2c113001a006c08a8c9b01c20a341b1820f04220cbc017890b07960fb481a87971b7e1e240e283c5080e420446441c5841633bc0f283df198a0c0448241158172072408a8e09135504564968113115e07bc8ff8359017a071405c800d002a29fc6589281022a039c636889b099614740514a7f925a044c45781ef23fe02e40068015072e490484284cb014522be1ac80bd017229fc7ed8359017a07140e480b91c1222bc6824a7f9c122232496c359017a07140e480b90b6e08342e084051c4a24b47b08a7f111a3e7435d86b7247129fe53f82111d260e5c43a8ba78d7644e44c84a7f87960fbc2068797080a29fa496c0b9041a083c4d588c91c1e0ff4485903523961e5a457c9ab116e0e4c1c788a923a2227a27ed27f08290d660e281c911fa0d641c78393123e24941e488af125a389446784fd14ff083410791ca925b07140e488fd06b20e4c492838f123e0f2448d83ed081a1e5c6df8a7f1fb647444964a7f9236420446748af880e1014467891b01ce121a1accd05038b16dc2d785c104220d8c0e28359080a470c492837d123e0f844224359838a0d8c1068211115e233c7ed840706b216dc2e086b6915f071448d80e7022607bc8ff8cae89270f6c6f743b7a3fe374217dcd1104e30a9467741c5838a0d8c17d80bd1bde0f841f383db113e09c41bd88a885f7072405c8113041a003400a820b0772101c20291ff05f609fc8d190850926028a17dc0b903d626aa0e2c0bd06c6083410890151f3e22340e282fb1cf20d7444d86ad1e2d0bee05e820d04224054446820b02e6065445b8581216a02f41ea88a907de4a5c0f941c583923e7c4d580bd06c6083410890150416227c53f809f115e0bec0de8195038a22dc2a48cf5060a332217dc3cf111a0d8c089820d0422082c73c91ff1136039c1468cad05f60eda53fc1c91f3e26ac1b192828a3b083410881e703d606f41dc8356839326e402b40a587fe0f646f740a1831e1adc1b0405782260cbc682802f841a33ec1058cef041a393c12f800d002a098c6358ec91d3202940508ec31d82337468684550392342468380570a3a)) (q (ReplayFast.packedGroup 6 0x3a344c840538b6e16bc106820b01321594131402b841a33ec3f980a50056014c1b180ef0662124c4804331841a101408082db0c96205c4838331229903be1b184931191014e015820d19f61fcc1f480a5022210543cb8dbb1036234c08085eb195e014c077481b882a1e5c6dd8dbf1a0a00ac3f980a5103613644108d0b12a624048018f7501c619b4097827d1a1d2086106885e903714bc37a402b858a1fcc05285bd0b6e0834332802b1a26194447b8919090e205e1b184928fe7082c106825f1132393a297c3db037a192495144938b6e16bc8d19283013a185a052c111014a206c2498839079a213c1f8852f08261e5c6df8dbb0fe6205c410900320163ddc071882f135a1ac441b481782221024203882f0fe220da297c111109e124c41c83f1014a206c1e684130f2e36ec3f9852f109a20ba297c20d041e472c29747f38b7a16dc32586651eea14be712882089270444249884f0b7a16dc2e0840107fe1fcc417852f106d0296088884f110e02943788848814b04442f4882104c2160c200882f014a20dc41688130e9a368c7238816910f044441c884f110e208413083e711de105c40b48ef87123ff441b8405105e230e6e98f76910f0444130884f0b7a16dc2e08409080e20bc443883684df352c20b83a2822309bc088889b9f1a0f9c31f8ddf099e43ea0c8c58f1f9d044608881910de922361e683ef0afa354420981171b8522262be885709921c32360c575257509be0c8811104de1bd22cfc3e5199509be089800d003609bc12a43b7801a006c137c61b01c10446088859f03790446088826108020edc052826f127d0ede2f4811104c2044c20091ff1ba216f42db84010cca213447b4111822206f420086c0822317a40c885bd0b6e16bc2e08111129a23bc89889ba822317a40c881130b7a16dc24983e907fe199444483b7022223dc44684c118f90ede2f4849307fe222408983b69113234c44d8953127e15d426488fe90df15ec81b4859879a365a0e0c96311de25fc97f89ae834315d46d441918dda230c0e08261133a31ec2028409034206444448ffd11ed0686204801f002a10140d085c10b6e1ae443783e9082a1e5c6dd8859174e32ac64189750d6223624bac4150f3a1e443cb8dbb1b7e3dd424391150c96038c4ba8fbd098e18142a98077090711042414cab91d244e47fe89789907156c8234ba7880a17042db89aa90b321645d3900a98f7267446181c104c231ec655840710de32cc46185c1038216dc13084070d721a641f4841519061b6c3cb879b127e36ec38386b10dca351c3694cb3995607046418952995716f42db8665022647fc7654c7b838231ec1f386e10c9200ba63dc1c111862674780886f081637924cecda30381230e0e083e7082e1bc437681c104c216f42db85c11186101c204896f0d7219944ce8d48918721d41f4811311be3ff463d840512dd21161c4837d10d50aee6d89028838332ac37686f11896070445488c310a640a480986490f2e00bc6dd88448383312c3788cab041e082c65982bb003e00340b8802f0746070464e8cc7017a015a659c3e10422082c8098e4b1c561b6c284832a908b228c42287f11c4a226a658c3cd11ad22de454889f23a222da656c6b1114526764ce8651128126b6106820f13590aee1f282ba86971ac41a54cab8226003400d80e1192b19246f48e4b099a141c2524c83858a16f42db86ed0cca344c13084071906194435881909907170413085b7080e26aa63ec5751b8d31ee4a08839133a448c46f4111802a006c088820d11a623dc41088ef099232cc67f82cb1a7931e642b80e71bcd0e9e07384fc838f071c1d346718ce23dd263ac543205531a67a1879690df0e241b8886e989715847254c458286376a474cf2b11d12e9e358886e94ff1e5c6df8dbb10bd26ae35c8d16930b3bbc2d1496984e2326a4abc4c325bd1cde208879b0e0e083410585510e6e47ec36c493990ea2e9c46f49318afa391a467d0430f2d21862a586b30da91e961e687a490bf400c8478f74908b214c4468ffd114520ce2ba925d0d7622da3d2c57d0aea104475587970f3e02e46df879503ea166407184c10255140e2a585028d9308341078409108910662bd86e8867b0a343289026866b02f40ee43338ad24662191c8a30d6622da131c617050507966668c95054a33520e4c4111e5a1b5a0e0c1e512ae25bc1bd886e837b170424983ff0b6e1ae40e482630802100c00a801f037a0e641cd81a103821ac41068d6519d208e4469817710c90706464893110bd06f62e0849307fe16dc35c81c904c6100c1dc820d0422082c191841903824a0c0de86c9066a0ccc6734335867a0cd46b046c99ae60cd467441bd802a007c0de81a0838316dc2d7820d0d6235cc19a837719d2217c0e086c90dde186220cc6b106ea35ca0e4c26309260ffc1dc82110416072448383990d560c920e4c4190391098e249826308060ffc46c826f8b6e170448f426384de124c20087a504c6218448d42638f4a098c00f849307fe005420181a10802006c08883e90b6e170435c8939041a20cc0738cb719860cf46554833906620ac40b86b124951e9613187a50926100400a801b080604441ff88cf1273374441b48cf8b82124c1ff85b70d72160c13187a50802005400d840302220fa410688cf106620ac35882e5242e) (ReplayFast.packedGroup 6 0xa0428e92370416044430d83b7105625a447e8681194507061b1839d0546070445e889f07920c8a0e0c39d072e0ce435d81c086730f341518363064731a420842a3872e0d8c45188d912fe044441b80990f49028601780d30b6e16bc10685c10416028491b839705460ce435e8d170d620c8c4bf8979079a15d42a29266867300ac7ea42a38b6e17044b785e911262642050c02f0d9216dc2e080a10d72345c65685b70b82028435c8d170c360a8c358892085470f34106820b11fa18fc6778cfb1a22104c15187970f321e243928339259215d44bf48fd841618fc17d46c99152265c2ba86c891271af4413c6b31a2d1b262f489910a8a02847ef896e8bd316dc2e08fdb123e25ba0fbc61b037a044441c851d072e25bc1ce895905ca082c106809905060d8c077812f0aba038c4c881f711be014e3768052805f186c01783f1037a0fdc4b7402f837a00bc0b04211837a00bc41c88a9001a007c2498397071e21d44ac8171239105861f8883907fa0fec46f86c91281034e0698111104d034e2f48161041e082c108889301a6242c50386c912020fb447e828d22ea1e5c3c4820d19f616dc2e08261080e241c19c89aa842317a448581610d9224041f68a070c3623f414691750f2e1e646dd87890e4a08442ba891509c23a3479589108423082c30d8cef11fa08440f081df05f6050c18086df0db60cac48248c9829633422f4c5e902c30584297890a82c323242c18111104e281c1f7820d08261e5c6df8dbb2006217c80586e901c62404356864b0ca2246437684db122a3a840b08e891e5615042a689111d1e2432503c20f04160f2c1e688fd01a6224a050c5b7041a170410884071faa0282501ce471b82367a4ddc28d229d26be06a858f01fe23b24d6c4d101aa12a24cec133005a02aa4bac11904e5258e2c784bc92a736ec6df858312a607ca10fc4c5043d15963578d168963159425849539e72402a49fc4ef0aaa14e247fc409240523de0229006821b092408646fd8d5e3cac2a59230806f0a1c01b82808157014405586fc91df1aec03648dd8ae2392487e880091830f9c37048ad872a16ca18ec31d1da9123e2d0848f0acd218e6b78e131275212644887c0884f0f3471f41b1879a1e5c3cc8dbf0e4a16740d881de8407192c12d41618816080c6d6840b040603940b086ab084e3ea450391d10d76282a213c6ab084e0ea47c789c50aa23e342858d1e8a5315fc294469787921a5a0c5c5590315146e1e4851a907b15ec7a64355877e0d522e6c3690b9920be13088dc90430ffc43141f18b0607c23f1c3c110791eae4958b288e0b0f3c90641e387a6078a31ec36b21d10fce019863c876b0fcc78e43b187620ed234bc3651fd9127e1f68faa886b0f7c456429790da0a5a1a2c3771de90c861d6918c83530fd488e416184060f9c1f780e5068a05843398a0306423ea43a2884882c303943cf8795086a127c7d481a902c249c4838859b0986282224fc0e50d76271454280d51e1213042618e49150510d63cf87950f2e36fc1f780e5204a1aec64884c109862ef421b88c114150d1610183e71bbe03945cf8a0f07963ea454490ab0d762f12190ca03172e05b40f642038aea0c843cb8dbb0d7615d4101432187de20bc6f486ab23562ba217bc43f094d096e2688ec484074b5c57840e581ca15d41a286bb0d2e13241018aed15e2096c95f4203835a0f9c7048f8d1a1641e4688849f0dc2341c19085cb19de00c421a87ab0e0a080c17c83a905ee341234bc6bb01ca0d1434b8dad1e021f8c5dd8bc5173e2eb41e5851a8fc73c047c683e7035a377c1d482f70a16154468f46978d760d142ba8af515e218fc477434581ca15d41a286bb22722bc21a2c19d07b64b6437780e50222044c0f786bb0fc610dc26584a7094a032431a83450ae2208426484370996129431a80e5022215a464887cd1b7e36ec72390031eea402c89c80e30c961ab45d891530f8e170c17a8696904344e45e247e38dde03943f184c509922f023f1c1ad24fa16442b38113014e44b444b8bbc8c0313bc2ab845281cb1aec3f1863f21c61bbc07281110aea15a45788bb717520f9c1f783c90a6e0df496c8ddf174610444c186a10f2e05cc40f84871b7618ac071900b1de6133c3e384bb0d5a2ec430087dc8fc7039408885750ad21aec5428af1178a05847be83e71c5a13245db92d917360fbc8ba83cb0a6e1e7c6e28ba30f2a038c2cd854124ca2004265857111291ec66f4864901be414419082be8bc7162c8c44443a2e61e5a072c8210c7e1bbc87188ef07ce06746ef8ed50d32199c2b585450d5e4b5c783880f1026039470887070f2a498c3688f0908c2110c2f187b10fc6172467748efa1c615d457691d115d1234e2648896904315d444b84c1098a132441082671781225e78488878f9a213e6dd92d6909b1e547844849950219cc53e482f95ca19cc5764821898a132457a8a891c362f0240dc4c91921205e14a92128fe7346c2cb45eb85e6062473c45bd87ca192478845a3822220e2069c3e301a513a653f8fee81df16dc2d784e901dd13960b982e51cd50cc62028f4884c70f2c1e6889680a716dc2d7820d0416162404c80530506168c077c4e50c2d00ae29780a50b7a16dc01586c90cca03fc76586f480571fcc29780a50056237c48586f51d2e136402988752272))) (q (q (ReplayFast.packedGroup 6 0x14cc4a1481d88420724976898b0a92183a3f5c6050da11eee4b581c90de2264a3adc96b03924bb44c589930a921cde2128421084615fc35787ba8d7f402c35687c684f72074455901b111d07260e4896b04f60fc435f86ed136d1af621284210d7907264b587e91c96150424081c90a8215842e744818dba22e20e4c3cd0712392c2a0896b04f6181420f842107e21b7434a81c90f2e1e743ad88cd0f221cdc240925900ee210a3f4c5871c9613fc7c6458181e201347c4427ba5da09ec47285891efe150436e858084f74bb4725827b0ac221ea3e3c585127d1f1621f85108f7b1a1c3d2c51f201514ce2c387c1021e3b2c161866300d614cc2b946bf8a921afa3bbc32f0d911d6e36e86b112f51cde36e88ea8b9f1b7443f427b8a824bb413d85818aaa268a13dc5810b9e09ec95f41f782a207da389c425084615fc77d8ef68dbf152c36e452b8afe3cac3de852a8dbb0fc435f46c98b66209a35fc42508421abc795857f22ed1af628087b90a491ae631688c084fb10dc7f380230c8a419413e46a39f1e22e2295c42508421abc295469587120c52345c42508421ad42954687884a108c2b7874f03e5186e30d80e303ea1d344098db509a644f233fc16d0d2919f6210854b0c1e109421185810a961ddc3dc85ce8c9f18b47f346319b7e1d343cb88131fde1b347a5462b884a108c2b7874f0e8607d408b81e08c3b026c094461b888e259a307c4671c22203c96b45e98ce6177646687968b9f109421081790a49170e03a837f037517061ea8e5e8b6f1a6436c45af8aa24ac22d1c59b1f8a3f72297d0e30d56424a244c3f1051a0f2c24442d9880a091c16c84e907860d8c749451d809a1452228c3e725b206742b98e57037a18ac279801f0222461c25f8451003514161768d4481b33c0c89980d88a03108c21287768967133472d4493880a3e4a233c56b0ad21abc29144358792052c87c408b886e158c7ca9055094e13cc27880570192022c307849c885718d400f44298d4201340de810c876f19d43f48f74869f0dc41bb836b15510d3603387b4869709bc6ae80b6840b054413741b98b12082c0fe41218c0e01d41c58f290cea06e4090827904ee1b6436b86230c9e01442e7820486730ffc81c8f99048e0f0c35691e905b10c8e38487610e46181c03a8fdd07163ca41528278827704ec2b942fb87b224a2161c4cd09710a8e4ca8c34848b161c26684b680b301641228e60852f13247e4400d801a2122007c00d001d0a0e0068500811700340454193801a064a13ec00d11a1031e00680c684df00342144263801a10aa130c00d0d15085e00684348423003414b420f801a229a0b4c00d02d1083600688948417003444841f7801a222a0e0c00d058506f60068878833300342ee4165801a21b20b0c00d10d1045600690fe822300343e240ef801a2172069c00d10a1030e0068834814b003440f40a1801a0662040c00d02c9015e006863080a70034351404d801a1faa017c00d018500ae0068830804700343e3401f801a170a00dc023001b00342db85af04be006c30e8ff920aa226200dc00d041a082c727401587f6372a006c04d01a6006c00f820d001a0054105861b04c20f9c7048f8d00560fa420384090286368c02b826f11821bb4140827f0d32185433e80a30a160494029801f005e16dc2e086b910ea25bc2a886b106ee361a02bc01b0c7e00aa029c5b70b821ae4106894d069625fa026c01b009a00ae0158260809b034c00d801f002a09847048da31e02013402991a30746101402b81250d7d015e30d801b01a63c0400f811102c2368c026805323460e8c13084050c7e1bb449c8f8d1182143434c8143005e19fc252405381a6006c6d1801f02220584704800d002a09f430a80a3024a1a0437686151e02368c7c681430c36007c10688c10d32142c33e82db005e256443a8989132e0e0c2a78d6a809b3c046d18f8d0286007c088816107ce098430d820d041e082c13f828307460d3c1a68615080a18fc46086990a16143428286ed0cfa1a1c49c802f096614ec233875b0eae269a017c02f009a246c4a683cb07121cda026c20d228d00be106914710c9007e6d681bc803714bc01780d300360134029801f117a186c1318853071210443cf87950aa220cc817401f80a6034c017801b009a007c42283e1014203ba00fc61b001a007c10580a502e2331402b81c105f63aac0408114838318fc36f80ef805637ba052c3e11bde434c01540a1841a082c1b192cd050102061e684110f321c9475581dd0aea052c441405381a600bc00d88a9009a265c2ba8875041a15442bd90191fbe41042cb86af12de25643e68991071e3f6c4a988de809b01342d186ed0c36124c0158def07c208441d1404d801a007c10586ed005633bc6f786dd07c234540b88cc506121a544af8f8b10d5006e01780d3009a020400d80530dda0292029c20d0416026414180ef0261006e30d8263001a006c05c80e10a3a02642708363073a157409788b701c6014c75584110ad21e5c6df8dbb03ea23a2040c04d03ee034a026c0a1035a034c0e0899711be0a8c1cb839d12de256497f89910ab2044430d8839124a026410580d3041a0a0c6778cfb18d6343410c8217009a153438980811312341c68486151d3d0a8e28e85a28383028401780d30b6e16bc106820b0382) (ReplayFast.packedGroup 6 0x4adc3668410886b03642bd80670aea10942118fe50f9e1664260880d12e220ec1fb8713098a264c240898a882f03642bd80670aea10942118fe50f9e1664260880d0b1e03fc80e83e90dd2192c25e41c980ce03642ba8425084615ec2b740d9839203644cc8067082e221434a84dd0ad2072406c899900ce105c44283f10f2e36ec374864b0a5625941bd8435017211fc12a89bc88ff072423f8f411c4a253a295c1c908fe00a442585018b1e03fc26884bc89bb072406c899900ce105c44283f106b225948718649126645d43cb86bb103a26c223fc1c911e2160c06c899900ce105c44283cd08fe26c41c48695226e1e5c3258dbf2006038c85f86f488ff072420b888501b21b7c4cc444989de487a20bc1c901b226641f88067082e15a42c1857f11e226c47eb884b0dea00a44b2837d1d56108605c8254882f072406c8999082e260487789650d7647444d84417839203644cc806706e21ac449a8f4a81b31aec0e489b107b6036444287771c2e260206cc0d90392406c47886bb0cfa26c206cc1c91096036420b888500ce0724014896502960f4421086bb13621e142a591391302119c47887b923ae1c9419a8932882f072441c80670392036420b898121de25941e886af08423cbc478860f25ae3c1c2a08549101a038c4d4872509963f9c46e84b9097a1894224827c882f072406c856907ee3bdc295880f0302384429c40d9839211fc4d88423084a03643c68739082e221428087b909ba14e647881c90806163c0fe8dd502e61a2c4c044dd884610940e4806701b21e3439c802912ca0f440f080b91f6e24cc2b7874f2102253c3248e0a88ff0724211842500ce03643c68739082e22142b7874f0f16204c27790450ab223c41fe90810d0e400c7db894f02e6038c4998e270b1643d429c441780ce0724014841681b3072403385770b0615fc47889b1208a13bc442802912ca3c0c0a5873d0e6a0e0c88c89a90aae111c7478f210d5a05cc0cf898107ee036220bcf0312c9019e26e81c91072072426e806711e222fc33e883480cf072426e88bf07ce019c20b88850a9611fc4d840938172050c0f3408981263fac044801a908b132c7f344dd89ba2114033854d11623fa40e486f4908b1374033854d1162151445c8845208a3eec447485189de2634400800f1c91211626e80670aa22152421c0c901b6006a3dec26f1c111a8e21b92a089bb019c35d85510a8a368c43f408b89ba022a1a5c42508463bec35141519f12035490e815106951a8e1fe87bc8a3b2034240c6e90c9644f223fc58d1c65107e146801483f7400c26081ed8c9603de0718ec48143163407b81fb014223b2033c8450902019c42886bb10fe0f9c35188eb07fa107c4218f5703da03544c9816d12c21d143cf87950b36130412a8e49136e130c4d1441f90fe23ac2bd841f084221744db84c92262166c4a487cd0fa611446df8dbb0f2215c48be90031c8e402c7ba847f02e6038c4bd86ad0c96268c3ee9187099610dc7f3824f0db6147242ec3e7083e20dc6ef46a380ce214435d887f108a12043518843083e108442e89b70dde18fc4c990e307e225843a283c90f3a45843c884c108fe3f9c4d146a380ce1aec351485d8af621743e68dbb1e8238944a4485d905226bc421485381aa0952428cda30901211603388448183163406048498352148e3c18522908b072441cc6bb136120de7c687bf8a161efa41acda3110920ce0b688e703cd030607f81fb11da0674050c0c101411cde0cf819510b51b762c688268903019c35d88b884f7192c080825a80cf1cdc033827b090222aa13dc0670dba102c210860f04f51b7603381c9117e1b7445586ef118a132421284210d5e498c411ce110fa2166a36ec06709031464240434b83d60ee407b81f9031a0d2c0e040f781ee03c400d46bd8812034c0fc45cf9f1a38240ce85ce80cf368c03345cf819207da033c06710aa1af428c85cf05f621da35ec85b0e6e1084307452584c2101c0fc819704de0d2c415426181ee3f4a033c52502f2019c447817b114a101c91740678a4a05ec0bc86bd00ce1b740b988e112e2101c737416b906e15ca033c3d903d205ac7ab814302e605e41ec840b02f6019c3fe882311b63c047388e0f11aa032400d82611072166a130c42508421f343e887b70e6a498c2e186ad11960e4c7d7406784c2019c20f84211a4e142469947bf8a1a34aa292c6bd10661efc41a8421084a15e42928e110fa2166c41c83e70af2108421285251c221edc3fb880f05f63c044ad8845133e377c34c875b8d5e1d6a422c82d1c4a250a41cc8e11eae1bbc41184c911f120de27980ee906b1af42bc8421084a149470887d1202e165a419c7bf0a3220cc24088aa9067108421285790a4a38443e8840b0dde231440d827a8f7f108421285790a4a1efc3a7917c8d7b072435e88be905701340f3416182e6058235ec57f0392108441588f102f2183c35e483187ce101c90447858afe0fdc35a817b0d160da417287848b0303dc2c0482b83923c044b282fb133217344c0840706f60fc46d689330afe109421090350f2e1edc9178524904f0f642019206903f08e41a1481d884a108c2bf878c8f770e4c75f475b87061b52291c80f201507260e492ed084a10843dd857f0d5e1bc44c5875b0a92148c708880f103a2384376899f1e82)) (q (ReplayFast.packedGroup 6 0x36cc7a0421b800a1bb45264135871216ba002c005026a36b450c4135826a290410d8a4f000627f41f891750f2e36ec41680ac84370014001819113f904d600189fd0b1e209c002c1350b221bd410d8a1913d200141e890d91461086e00189fd0b1e04d4527804f13d20f4c0028a4107e245d49598797098236ec7a086e9144e192c08784bc800b013c4f4800313fa00142cb880b1e5e095a002c7cd0f9e36ec3928ef303be28e479789d31ade00143558a30826b27a43778a410436013c2cb880b000627f42c7813514324ab451891e50f2e36ec7798dd51471086e1f883cd000627f43e687d91b761e847798f4b08221a548f28a390d5a0d8c4e9899b146105d6320858f23b237a209ac3f104aa02e439d92c8815b38945134003826a36b40568a270006293c7bb88150f420ff44f4817523c229020bac0ad144e000c5278f77101a1c9410d8a3113d20f4432883fd0de2293402787b31b8e07842a684c1017205d210dd0d90269000e09a911300021bbc52086ed149a02b4513858307fa21044f4804f079a216471f84130f2e1e646df8dbb0e4a45f480186e903c204cc07580e9059200b40b48002826b160c1fe8a19062229048ba87971b7e36ec80186e901c6192c09a8ecb149904d60568a2714320a341888a4107960ff48ba87970f1205a43cc87671b7e45f409a900301d603a42c18dbb0dd21b9c2f3868d0ca63ddc52780e30c96086c19d82cb07ce0df43bd84cf0c7e377c12a84a50976415434c80b90a1a141c52388ef1ec615341808cce8437000442082eb0dfe1c043c7821b08420a9a19dc00122ea1e7c3ca87990e4a0f2c42089e91d96293442c804f125e3aa40f0872d017e1be2188c0ad144e2864146858307fa1bbc5278f770ca22034408914d002a1c943b9817301c60b3c11b831113d20cec51c877102ee28c40af89d28677289c50c83ff25ea28c490b82e306c214c48a34311846e05cc5278a2707a6243c171833714720ffc97a835706c228c41ca853113a63b2c6b78a4c82d30ff46df8dbb06761e2206cc22d1dd223da063c2ed071e3a4a056c58307fa03645188169082e29041e484130f2e1e643ce8dbf1b761d9c3bd876122fa400c37386e902e6038c356864b07ce031c526837d0d6228e48d887dd049e282c11b8311143202b401589d2818f03640b484171482160c1fe8a310792104c3cb8dbb0dd2192c6df900301c645f40b986e70f3a1d843cc877b0ece0f9c356837d1de628e47d987dd141608dc1278311018e2862188c21504ea1b0c18891511ec5105e0b480d9039228c450c83cf08020f6479a8a391f22282c1efc2150697428467741c9852a25f20b4c0d914620ff44f483d102d229340e48a410527177420941c982d21bc4526416981b228c44f483d1058a0ff4420857502d2290420987970f3236fc392917d20060724952416981b228c44f486ef149e05a412bca3903f716cc70241698b0605a450c904113a615d41e88f91072a282c1c082150c0e45cc39c875d0f9a078413c85970b3202e423c84c102eb392452341698aea408426084c3148e19247f340d98b060ff406c83df02ea29340af89d31ffa28e420282ed1bba37f41e28a1905160a643788a4120520e241e587970f32121c89b89831b761d9c071864b02e61b9c35687dd04a2093c107805302d218b41958213233905d606c81751d7a0ff43778a4103f610548ba83711432377451c41fb87be160c1fe87971b7e36ec80186e91de6038c3258a391f660bb4835816d0a5d03662c183fd21b2286406c8a4d0de229048ba88bb0f2d03664f485910aea07ec37a80d90a9a095c40540d987fa3f7c158901901b228e212bd0dd148d07ee4f4857521b228641e986ef14823a242a6863f20aa291a0e4c001133a36820bad18b07360e340ba89d2815b1bb40568a4e82eb3ff451c40ad9186289c14a858307de0a7c2438a03082a28e43cb8ddd080a36fc6dd8a31078a45f437483c905c605d43268789015a03b438e829281ef1d1c406900b22fa036635681730a69019e1ff838d04ad00160a1814b21da28c2001c7df1d51000603380d90aea00140018001084a108c2bd8fe503923aec40687470f9e166407b8417035a10d47ba834b07fa400c8be900b02e61ab40fd8ef312f606141ff839521de0d6c397896105c61c6c1e887930c560b2407641fb884a108c06c80671fca203421a87471eea15ec2ba87cf03f6166221ac41701ee019c06c8575084a108c2bd8ebb03921d0c21a9045031623542a692cf11ca050c7f14435882e03642bd80670aea10942118fe50f9e16642608ebb0a8207243a1880d25a2153477988eb134625ec86e8dd512c20f4446e4417886a019c06c8575084a108c7f287cf101a4b44779887f10e2105c1fe83fb10b61cdc3e08866882f10d403380d90aea1094211857b1d76153443d8fe50f9e4b4420b887e886b03642bd80670aea109421185511d75105e2cc84c10a3903de20b843501b215ec0338575084a108c7f287cf0b32130475d8747101a23847ba834b2006192c07b8992882f105c92c80d90af6019c2ba842508463f943e7859903921d0c21a883b099213147e8899f1316249c23fc64320a910d606c857b00ce15d421284231fca3aec3cc880d08fd105e20b80d90af6019c2ba842508463f9475d8799101a10d423fc3cd07e2) (ReplayFast.packedGroup 6 0x300c38683e121c60bb4036406b899a161c58789bb0fe2038c59282c31d96101c2fd82010cca01ac31a8fe6859b161c2b984f307e213345808bd1079a0b242b492a506b202e45ed8e2b09f60c4213eca930962342c2638bf084cf1fa4015406d8c5a1b6c29c403f8056000c62d803f165a01b4596800300562e142c188bb0e7232545f580bd07a607740a184cd04fa2afc1668c5304ce41c2166c4c70c0a179c45983b684fb2e140158583000622ec3fb871f099a161c8988c11165a392c2a0827d17d602f432685ae84fb3ff46208de923e21a647b98bb680db1cbc55f8c5b04fa01b4608427d8b121334121c13b021e14cc33186610586157c13e406d8b1213340e28beb07a602f40368c2d0296077439f87230ed619342118f5280db16242b984f3099a0c44871855f00d907166f486491f9900fe0158003007e2e1462d91311822161c22841a7880e20ba0cccdbf07920dec6e740b3881220ba057c82f080e19f2036c62d0c4a314a01fc82f080e1c9a015c6f50c7e00ac001802918b2133c80784a5007e090c5c880af0332197c0d38e8101c212ec059852b080a01b417041a79bd2167c76a91f10a5506660018b91005230e41e481c5183902be31f900f017200a461c88c1222602bc34c8bf7183a0df48f2865f0b06121c3cb8799034e038c6dd877b1e963d8c35882150331090e37a802b000631648628175183a2fdc0c88b391b5215a42dd41a787de0f243b287671b7e1e64801840d01c60d941bc8199989a3ecc5e140af815e2fdc1f780291872039c1be9185206902be1f3802918720f2432086e10b06479429b8797183a36ec2cf8ded201600f476a86b123e23132039c76f023a0b4416680af00e6195412186c30eb1036e348819880571bd400180db00560c742e7857b07e2178431f8003099e403c252803f01c23a04059865f09760fc431f81a722ea1e5c3cc8dbb0e4a3bcc7e88b2515be10148e5806d9fce01b22f0c1a7079645d43cc87251fa22c3c29b8ade8b9f0c7401586f501b615ec2ddc3f10c7e133c807858f094a00fc7408fb90c96196c32b86e9041e20543c79058863b1bd431f84cf094a1bd431f88c10a1a3e32015c6f50c7e036c00183e51bd236b42dd859f1bda00f4015825f063a43aa2ddc57b07e236b431f900f02ea02e42dd8575161e2b7c29b92ad0f1d16ee2dd83cd0b6916ee2bd8b0f0b9e2b7a015c3e50c7e37b405c8de9099e05d432f8eb300561a3c68b402b805616ec94a91f115e100ae01581b88b9f039c7838fc30d9a13f2216d175082a0e2454940db8dea000c21680db165a18fc2bd85e117d63f247e584c10b9e12922f0c5750c7e133c0ba84a5170a0ff42e78fdf1fe635f462080e301ce192c25d8c110b3e0a548f884050bc20b822e7c54d0f71036e001863f07ce36b42e78ddf099e403c32f90f1094a036c30884c50f71184687180230c221c722e7c5cf0e9e1304262864e8f7310dc629442d80062afc2bd87b917d610b419d8b2c885b0f9c37a8ddf157e154431f84cf094a10b441b47b98af62afc37a8dad165a41049568c2c8f271d9c1e483ed051a46cc90b478f879a0f2458d478d8c0e3ca48e386d28e630614003c731000d1d3e7cf874e8f170fc42ba8da68f0b15d495a41a796b61094580400587ce001209fc13f034d124618486d8891f123c24847718af60b223a7cc1118f22e123a1c0dd04ad008602f80208e771ac462747378d622ec21f1d12b101d07de1e881e082bb0f5c6fb402ba3da2d2a008c15d07c600ac0f4801103ed1cbe786872783f63102044c613011218ea0aec3e302b91c766168beb128e2eda38dc6b117c91c4e2d992951a2d1c363588ee28e0715f438688568e03038c10046ff83f62ada29cd04d065513fe34387968277043c76541218b120b4408e864b01723b2c29c8e2a8217162427f813b03d2079c421810b1cfd0006000812081570004055469b80021a6a37cc0010e05001e00080068def000437b46df80021f6a2d2c0010b491b0e00087008d2b038c0b987ee8d1b01b416d468b8c0a1b5a343c8cd16b519f62d98e05189d193e7f38c528c9b01dc880462b900613fe2c384ff1c95189603b84c70c0a048c39386768bcf379c80145af9d0a314a2b7c64b226d14e621f816a8a5707ec626451d9c1e37c473880c904161af2283c57b067513762bd85990f9e1c9428386cb09b9141e61d8d6f167513765878d6f180510d621a84c917f110d65e886cb17f1109644685ba8847193c629435d9b76402c3568dbf22fa05cc1ae824f1dc20bcc42144179b7e36ec8f5885f05323dac00d433b8aa23f2a189cb69107e2e4a0f5c3fd2102039c1468f070d5a45ba0dcc6b116f902c60f581e90076101c0dc80b11cf90c061ff87ba85d7473c72342579bd2192471b84aa8437130c89d400582d60a0a001c005000627f42bd8a4d060200142bd8a4d000627f417589e9043629041f885690aee0d641c48a3112260f840a190e30d56389412b840705da3cec82b81ff06560c4c91343118d560f843f680ef05050bae175882e8603274c786825685d7101c12b421b800a1bc42bd8a4c815b132c2b34005800627f40028a4d0de2290405689e9105e101c2048a39144e086c52782c91e820f2440a8a310f42057c6cf89d2815b000c4fe8005149a1bc452083cd0436293c05682c987e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6543004423889617cc29d44178a7a345a1efc403208a3f6c1d2841c876f16ac31043b59b761062032c4cf00c902b611080ac83d70ff40f5435d9c463dec7998fbc844b184c112434f85ca052c907434788fa11c4643431d89ee044202dc05b247908462c5821086270f3430442e1899221ba06ec43f01ba12b2168c29511fd0b362ab84ef10a2114a161c559089108461088165089a0a7626784b684cf153451f42519b7e36ec126d003219e3dd2121c0810a25085e10b824308b634da121cd3508ea31c210bcd271a5a11a463741eb8afa40420ddc071037506e60dc834f07120df455341b9869e2acc1c18c22827b0bb41b04139887a143a091c03503cd04561e491f881bf19046f640af8d620ed2036cef30d620dac77f403f80e600ac1ed80030de21bbc01f806d17ee2ce405e80af18c62fdc0148c390a560e5479781151f062f0c3038215070234846788ed3193902be001802b0de21bbc0368c63007e2fdc0398b39017a0f4c56580291872052c0ee87390e7e36ec3b787230ed614ac0578b9104863dd45e18fdd0cd610ca057c3ff18c638945fb80df183901b601f802b00e6000c03680ae81bf1f0c4dd406d8dde0f6c036857501be0ffc1ca812317f23edc2bd87391f923cbc6df84c102722e4c42b83fd12a63b8460f8fe725b2094417a842a82470f6c1ca83ff0aea13242bd86cb1f9216645e887cd0fa63e0c3848b9b1e5218b479790f116b60ff44a98ee104a20bd496c801e81bf16cc06f8d170e7638942bd857509923f2438d8d7916b5037e2d98575086a3edc39c80df0626100c68b873b09921e8c82d8fc880db1bbc1ed8b011676132438983ff072a01b47c18af10c0e3cbc56f81230b36153459990ef09962c6c1c08d1c82470ff43e687d312a63b843b0823705da4b4c58d406d9e5e01b2057c00300e600ac377803f07b602bc2ba812317f22a4c21a926f09921b2c64886c70fa61f445ed87230ec21c2439a870700023b445cd4123823e13246f992a6815f02bc1ff8b011676298c2648c910fa60c8c7a28af0815f02bc2ba81231f6e047c39c84c91b763bcc627412397ca49bc7ef411f8af63f22057cb3b0992047a01fc02b0de202bc01f82951bf2000c2958029024502be015803f015e3b9c09dc2951bf2048e1c991f6815f00fc14a802b1bf21004377807307b6000c05786491afd02be14a813b02460f1201fc02b0dde1bc40398003015e00fc2958f2f022900fe01586f10dde000c03980af1672045456584030a5600a461c814b027a0e4c6628bc300ea31ac01a803e827b00ac378800300e602bc3779125022902be37780af085e04f2057c6ef027a3b9c0dc80af09922b341a38c3a83732cec5878a6301cb20b426480e4827b16cc38985751a2e1cec41f870c827715ec14a813b0aea099c2cc84c9172630ec9168c4e82772b7c592929516360fd4779836b05ca449c4078237248d048e6f48693027a1f0208fcb2514c63bcc072cd7b192101b60368b3a81bf36fc6dd88571de6302a057c57509ba2b343658aa0815b117c792832880e700ac7be802b0dde36b401583db00061bc4056807317862fdc01483df187101ce001802b015a36b41ed807309922fe45e28f0107be30ea039c073005615ec0018e0f01721bc40568dad01be02bc0ce83db02763c040728aad150a0f7c54940e5880202e4072835d1ce2105a072c71f0f9a048c2cc807501c9037e2d9852b0af6345c0dc873b0992037c2cd859901ca206c55b86070d9a1b1479840af817202bc08a84c917262b3460f8bc500ea0b0a056c02b0de23e3470783db000602b418085b30a56345c39d84c9019241e496c8429118102b601586f11b5a383c05c80730006045406482d107fe0e4c10b80ad09922fe45c98c3b183e0f3c0f540ad822a0b341268c79023e154468f80ad1a3909365c98b69192235ec416421787260ffc10b85c1049a0a7475b85b90b621ada168c5b31a2e06e4386873b099231e2057c0af02290b365658a7718f22a82161c85701ce111206fc7cd0fa636fc6dd87230246037c7798ab681bf391c03a8bb0815f02e405780df027631e455085510b4509f677087cc848700a45c881151f22090a133c7cd1b7647ac9604243959630e45c89245189904ee53b8b9316b62d2c64883230fa504e626484c518c1048600c81391db5047e5508383180504566318c1d22622e42057cbc5169644c45d1407385f600aa035cfa30572230201fc58f0f960452015c02b0dda00fc035807317260fbc01588cd0f2e479461d80af23c22cea057cdad02be10b2039c02b0b1201ac4da803f00060fc464a8bf9079602bc59d80bd22ea369c3cb87990f3a15b42b48dbb0ede1c9439186e91e960774325873b0d6204ec7658f0d183e038c0b58acd051a0484012814500ea01ca035c267007e000c01584cd00d60fc464a824304fa0f3420987970f321e746dd8687119a1c943918da703ba15a40a186e90c963b2c071811f098e2e2c7f384370abe1b6c28b4243848609f658085e915bd090e1f883cd017a13fc209406d961e44c456f406b805613342c38243007e000c015826707e23254266806d04fa45d43cb87991b761dbc392806b1f6e15a47a08f4b15423c34386406d87e232540d6842d0f2e1e646dd876f0e4a1d9c16683cb00d602f47db88d703ba15a40a18f411e96) (ReplayFast.packedGroup 6 0x2076176838d00c5105e00a833716d619440b6841716fd0cde00a8b7716d60a6c5bf85b122d50a6e37a801516ee0f6c8ef8b4d1eb6489200ac01505362ae467686bb159504ae04e84df02550cc61e982af8ca20a342c187f1229a243c40883371e150a6e89c8ffd041f1aec626405385da0e3481c83d307b604042688331249a0a2c14d8053041e43b4192862d0286084c35d8e77025602e415781dc802b1bd47738014903705cc40892f50ee6467a374c7650d56438c192862d1f09005637a80151f221ba440d91392289206e7c886e907b63d6c91286bb10391ba65578a87042a0f6c96c9220802b1bd441286e90d76160c40d828d0ca23ddc8a68015101a05e4071872518722ce41e7814b09a238ec0ee46e98b060ff41ff8a6515460f4c1468651229a1ba4487817310220b8c3b986bb059e08dc413c3610a62344a412cf570de9207689c8bc2903744e460e47fb8c060a02150c3eb07961034150879889eb40948b144a784b615cc27a81bc827f102435d813e820f1aac710400d81fa1fd42c787c109a212f40cd81970972098c1208107094e10e400647ef880e03fc2c781f909a212f40cd81970972098c921925e8543052c17282a08faf052c10a87d7198d1fb610a8b4c8fd303ec13147c999622ddc6c08c3883330664570470fa03a03fc26883b905051a2e2a4868a827f163c09f433d867a1c3a09fc0ff03f213442b9813f0f91080e071820286f308541bc92228fbf162c27b87928fbb13442c584f70f260bde07a80fb0036098c17b47938b16134412d84b92486113c3e5430f8e4a1e4c0ee41398d4e04e2152cab915461b3455742a18ef61c940ee830b061e0a9415087048fb71eb466947d79dca33c2397c37d0e5d1f2e13184a88a070e2428144b58b16035426884b48f87191410747bb851a4a747ff919c83330fbc58e8b39033240920d9c4050365048e1f38f5902451ea63578eff22691d66356910e8df30f0c17887a88dd716cc0ab8d1685ab0f2c92e8b90802f0f24916801705aa13a234dc7810f061c5c407828b0dd6192c34145a58d620fc41e48dcd2015110e2218410840b026426d92ca83d30f241be91d108961e5c3cc8dbb03d247746268fd716fd07a67ba900b0b62192c0ab8b2707ce07a470484db1f62081201ec2f907921694581858307ce07a4704803d040a3e845ce837907da1fec3cb925d1b761a6c5fb45a58b4a0f241be844b24ba1e5c59c8dbb032a162c8ac900a8b4b0be41f381e91c1200f41028fa10b4a0df41f6844b0f2e36ec2c1869b8dd2192c26d8fb08b4b382405c828d07920df422587990ece0a9c10a8758861b1be42d2869b05d20c323dcc2ed2169135e26b812e8eef15fc7eb8c58815f02bc3f84759a4ba2f0a3a7c3f124651cee36d909882c7368c581415382a6058c00d461d89ae1872397c3871755082610382090f1114be1fe852e8e4f1944057471f870e103a163c2c70f2d1a561b887f1102a1e844088773101e1e0c35887fb075e0eb48a7869506811c7696b86af0a92203c38387ea888b3ddc1e4837d0889021607d8084815f20443b9880f0f0602ba222c44510291c6e52a837914b5005e2c183ef0d620dc47838f4b01c6203c40a82db0f061e8411b8017067d1c4e1f890b08e1f1e5c94e46cd86ca1b1e17284888d8b3cdc8f246c39b9a3d2a35ccac123a2442a33ed0050ca219f235bc3d11ed9105e68986b1082d1a4e6898e751a1d1a4611b8f3c80431ac4010468f87ca1b8487182c0862f0c5c16044739b2236642398c8e8d0f12742fa8498819b033478146578ad61c3a1d8c6ad076114962a3857b07ee1ad4078856b20310eee2ba895c84df0fd435986fa81e33bdc0bd8656819b052c86f40c383720e8c66f404d84c2149407880c3105601341dd80cd04de082c70642af8e7e1dac157467d8e9a204c843466b8af22552332d04115bd05b6176816d20d639cc1c7834e8bc30a642f0466386f62062330c3c3077a0c9a190c321242d195e35a8f468a0b077c0a186ab0a09193e07e85248acb0d4c2b246219dee1882218c0fd08622512312c5b30ac9188689a8b628c2344d458545fb8d5e46a20d8cc691b3506be1e685750afa0fbc0d885970fe606bc15845ef82861aac87645e987960f245094227844e0a2219cc393067116de3e887070fa61c247948607071618b42db45e1880a397a2dbc5b7118106ce12387d71dbd06c61e685e103623fbc39c81b3120517866d083cd036206d47f745cf820246b22e0c1010cbe38522ddc57d208116e68cb8ef2808b011477285108b630fec90c4447888e155a2d7c5510a9a2a7a2b6c3831365155e2c58fbe8a7f014c84d452f87f629b20d7c1af1049114e32b8452869f0f8429741b18aea06c2035c3d1069d00f601e806a80b317bc02c453b87fe170229cc5190eed037e1f280de8a571aec01f44ff852a3b7a27dc3ef130513761bb8860896f0f9432086e088bf194422f44b18d321ae4382447d8aea0f343f941ed901a1d1c7ba81ed200511a61fe846888a7196c2294469888e162c6df8dbb03ea07cc071817321961f2432591290a7d117e2a88d7c88a7008c33d88c0889b0dc47798db108970f2c3fd44458f421fea017c02f0259048e11a8041007a079a019c033024510fe2ab8e38886b1944978442388461862216cfdf17690c762c5831c8857)) (q (ReplayFast.packedGroup 6 0x16340fe83b91bbd066662186b106d216cc6b9417781860284066801502ee0dec0cc81b701fa0a840dd41f18c7e138c3e541bb88120b941f591e523a21ac43cb8b390efe41cc8ae41b785ca0dec1e782a116220b1c225419986f62c9c0a5819901fa10248e891e5189a1e6c7f4915d0e6a31240b98553036d06661e78c0d08961e64210830e82ef2ae417283eb079e479435882a50f2e1a5c07e8409237e1e22061c0cd0d76030a050c17717ba03345f382e5152a42cc1f38199033a475473880a117ed06665f38bdd17da1b145ae4177819a05dc0cc8c2f155e309c5bb83cb0cdd06660668177033205dc0dd81f1170d06ee9229139041d030e84e81a5018506665608ab90d8a29e20bbc0c10dd5033600a86ef019a09840668bed185e06645dc821515820dfc0918238819b03340bb819907e22f741e48a9506f60ea4126844321722d720bbc265019a06640bb8aaf163a06ec49b80fd0fea30e20bbc199075208ac13280cd02ee06ec07e87f504e225448868ee5119109c65798937178506ee1d4822b07960fc422181ba82ef0ea41158015150e18fc271895106f205da132c3cb019a0664327812304560ea41f88443036509865978bed185e06645dc8ac106fe0ea43eb4239875233c20ddcb4d15c21f5c5bb41b3969a25445bb41a987fa36fc6dd900322fa038c0b98fb321ea06ca0ccc0150b9e03368dd81a9019901c6203826103f201c409640cd802a06645f68c2f1582304c59783cf029603347ed8b8709b606ec21081dc8377160c39c873d1b7e11a439a900318aa038c2a981bb025d03366178b2f02960fec62c9249170e101c0664199802a08e492c86bb049a440c00a81990c7e138c68887c9017205dc138424d97ba47445fb4239952a2abc55182390896474453c8797159636fc6dd858b049903366178b2f18b215fc357854b015e05cc07f81f8815f052c0db80af019908e635c8aae83e3474420b41a990a600520bbce830959005600a834b0a5a31740d4817703e23dbc1cd8c51178e0dd461082390dd60d7467e41f1802a06a40bb852d09ea31720bbc1a9002a2fec2968c5d159e07c45e382cb18a20dcc1fb86b102ee30842008ffd172a10c483f85ad128a0a2c2bb8c6302e61b9c73586fd101a203c1d687670f060d0c1328e1f21c505de3ae8c510d622f1c567837302ee148c40f434b8a5a005462e86e903510b2e296801518ba06a41c68acf0d5207c60d480150a5a31741cc873318a236dc768840318420ddc3588b95201605dc40788130f061d341a181f1059614f20d4c015187a0d2c5e383811b2614b462e81a917f60f3c1ed8f5b19e20e5462886eb208a2e542c182fd1842100479a434b8a5a005462e81a917f630f41e783db1f06477c6fb8c2118a224b45ca41a9835200542968c5d159e0f6c6c98c3d069633bc59e8ee5239106a600a8c3d159e2fec1e7852d18ba0f6c8ef8c510d620fdc39d8c21051a06a43aed01b17291cee2e68c630b5a21245ca41a985ca1dd40d447338a5a00541d88c5c8e1f0f6c87b841c8e0b2eac1728bb2894f04042c584a68dd30f6c1c691df0d530bb403144d78d3245c438243378b063db204ec09d09ad0abe31e86e6850b02646eb40158e1e00520b1c6070df905062a587a8815f195c3994071832e098a00ac0710a5a2fb400a80af1ede2f4c1cd865116ba160c1fc83db1eee4534408881302e61dcc3a681f501c6058c5ce814106ea2f9c1ff82ed25ea08dc85282ce82c70264268812e815f01c45ee852d17da0f6c00a8b5d015e100470b8be7245a058a057c07117ba00542968bed16ba02bc5ce838102820e545f392ff22c505065ce860717a6348473a8284815f0f6c1cf809923be0cda038c14100e200542968b871ede2dac32882af169a43bc05742af81323b74157414180e200540a0829b9ede1bd20a0c07107c2005414d839b0d5243bc3758141083a0efc39d87930fd2497a354c01500e20a6c27ac39b21ee36da157c2af0dd502162688084855f13440a0808582620214131429b8a5a304c0af8b2f07a60fe487782af188501c600a852d05362e1c5bb83db00e22dac7c18331169901c61ed8b7709ea2d343038215070201c41ca8b7f047209d4726875c89eb0e7c68291df06d62dfa14dc01505361bd41ed84011cce3e0c70b836309ea309c5d585830d62181c68b8f311a1e1a6487287ae89eb0f3c27a83318c0e0cc491244f59e6a2eca198c7ad1a1d0a6e37a83db05360ff427a8f571eb61aa46138c0506622c72354d22524a113d614d80150dea0e7c04c833789a2021409880d122f6459214dc0150dea09ee1ed8e1680e308541c0860724a9014e26884a524be3a0c7d08262802b00545ae80530a5a2fb454a8ee721ad014e2968bed152a014c5ee913907062fdc7ab827b16063dd41e8814b101a203c40987250e6a1d340ee90030172038c096812709be01c488b8bf280a72f4c1fe8f7710261d3427a4015802a014c5bf86bb03f5014e37a8015066e0a6c7ab8ae114f20bb41c68053169a464c1c586070d5235b47fa880510410a6e00a8b7714f20a6c5bf85cd082f1aec5c843b187b6477a19bc337002a2dac32883fb14f21bd420b8ae1103a0e641d88b7f06ee1ac429ecd130a7a35ca1d8c3d3051a0f6c1ff82ed0dd236ec3b7878907621b9240ec651169a2074057c0af16fd) (ReplayFast.packedGroup 6 0x166c26084c313ce163c0ff8de301c603bc4dd8439212e27720b0c6bb05961bbc35d857b08060f842c7857309d61aac87184f30c5a00fc17091350a4a203c3d586af1c220bb41c685271b7a0582166c2fb04c10a7635791352352203c2b58e1124c611042c784cf05ae0a72127c24f04cb0f8480d80ff0b1e036c75e40cd89c6163c16b80cc849f1aec12785750d5637a401f926f0bf5093e2bd8575007e17ec2c7857309e6150418884c109963f24319419f89960b320c6c4cf05ae41547dc829d069a1a22065c5450aea17ea017c0cb055200bc13280cb153206347c78b06831b0fc406583cd036a192c28040cd81fe258a017c02f08163af2017c2650196063401785750199063613280cb033e138c7c78a5b071215ec07f858f097a036c32583c7226d061e2a285fa805f03fc7eb92610faa136c0c3818d24b61ef40178ae916362c5457c83cb049d03361e683ed09b6033405c85b4819b40741e087d520463cfc066433381721a8a0cfc0cb079a067a0f8c58d01fe134425c84f7089e07c43c943158b661c3468b430f8aa2151455042d78cb6395c0b28057087a129216ac5450a9a437459942cb8aa21514531427786e216e203dc07b04ed0b1e1e5916681b7036c6ef42a99fae03fc2c787d5030e063426884b904c612f430e8240833f163c07f83ed09a212f4325819e836b15d42bd8d7d226e10640da8df4833f104c1da87968197032c13283f1033e45d45e4852b0a8a1abc4798575054b36b4583419f8196099450f840b0f2e1e7c6dd8795107a4adc779802b0d5a2ff42c6819f1d9a10fc2a08973180108160ba86f483433e2c01540cb819609940d0820500223cbc509844d1455081602781c10a5506860658265081616444e581a110e62782065c2650816032c2c881a183221bd2065c3ed0342081429585790a8a07a406541c184ea4b42065c58f0b2205d412b8743163e3ed405c80cb099207043808fc6840b102c1028af9253a1e5c6dd86bb049b20f4015420587da102c12682a5040906861f681a10a5615e42a281e914b60e240ba8819163d06860d083890aa204d440c84c5049a2c647f48b1e854b15e4150c6bb0055068652d81a1151909d63e68dbb107909c602781e91c7e0f2c4ee42698a8a00aa132c40b04c31644882424f86da1d3a126c575079a36a43048bdf04731e64115c725041f108495242058aea0f3425741e98aea109a0e9ce87007600d409341d18326055413141bb8ab2074a0dbd16722da0aa20ccc1b3033106ae0058009035506ce0d9834708e506ce235847708f2322a0cccc89191902465ae87ed16ed021e04880870035005600b801482ef00240b8415787820f0c1cb835682731a8425b410d87361c3a06bc7270fe1005e06b864924bd005600a90d5002d033604681c08143139c0974053839e02642ef403d87c2439a00bc0150dde005c5f686bb0499005e00a86ef0142368c00b8b1d07a60054617803d16ee081435d872f24ba30e201ec017185e02846d18b1d007a46e48fa403d802a005c0508c2f1b462c7401e8c050b0618fc1e981b70e5e13ec2748173049e05540f8403da53a1aec3cb92c51871005e00a86ef0142005401e91b9002e014c62182e5079e0fdc3bb86b1019a304c4a281730d360d02066c77705fa08145dc40538142005c01e91b9002a18fc27182050742014c35d80cd128a25440b98bb30e0a39ac5e140cd8b66055c6ac821517661b1c5d24017807a46e40508015002e2e1c62183f505ca18fc27185830d6226e460986e7234e203c62c87830ab213bc7f48341067e04e411b80cd07422ee40298269042a201c6ac40cd82e602642718fa7206207440628080802f02846d1803d002a138c06681770c7e46e408683a100a625440d980171765043631f84e30cbe040435d810d09763acc82a87b4819b028401e91b9002a033401e8c0d0d8a2daa066d08d079e103c3cc92e30f2e36fc92e81ad0d8e07a490b8b7f05ce033201ec0a124c206640508015007a304c202863f09c609540c981550f9603e412782db05ae196432e83bd0046377a029ce83249d01160798fe0807b00f400a83cf01420fc41be863f09c6014c0dd8b4d05aa085438f855909de3fa43ce8045171a1d846a78cf30c1611e413c41bb86fa0f3c2c18315226e1e5c3258dbf2006038c27184a5097612143444053802a014c05041b789c602641cb82471fd618ec13f87cb0c26002411a4199802a02840cc838106fa06ea0ccc0a1007a06640db41bb80a62ee20dbc01501422e1c14683cf00a62ee410a825501720a9c0db876480a7138c31f8fa70326014c0aac2f302aa38320dbcdbb25ae402c3ac8c58833306b41fd828d065e0f3c92e844b0f2e1e646df878925c60b9c20b80cd879e400c187917d01d603a405f8730807b028493080a11b462cbc00a83f115c200f4588863f09c6033201ecda3165e00f400a405f80be0c520bbd1b9164e169457040cd8b060df41e791e5088644dc274879d072e192c11b876115e61a2410a860304e9030e2c584f704c5028600a86ef019a02840618bed152a2c0c5f383eb17ba4794358879706660d62061c0a1018630bc5578b1d126e4512061c177158202840668c43018600541d181b7182616b40cc41b78d620fdc59782e506d20f3c14685b10f121e043bc8345068201ac62c81730d32))) (q (q (ReplayFast.packedGroup 6 0x21e26f8087025e04c407c826282df06940ad91050b660f542008ed12316438c96c86a51a2e18d400f824b02de0c6414c801b0492094c2f8836d054a1cda125c1a502b6092c35185671a19092e871834f04c603e437c424981f20b52047c2870492023c143801b114222741258dfd0fc613e429f4357868e0be40338357094d0dce7ef8b8086db393c767826a86d304044c643578b4e16a43e143478b220cce8828ee7063b1aec152803e861f0c744c642d59df20b6c12987e2836b0fc40da405789e2015a113cddb0f9d023e0478226854b1464312427d87a615d40ef413f801a04fa0b6c2f91c4a019a0b0c5cb0c461f94317406784c23b9c0b6826100a6018c01786ef1e02058403385750a8a0fe42bc859705621f340c08dbb223e2aea0b0ca7b14a615140b0426f89921514732911e84b340140c08dbf0f9a3c24968856b0b2609ba0b6c05304c2018c01791390dde05b212bc7cd1b7618820b6cee704ae3c040b642578a4a2e020b6c5470a4a10d42ba8ad8811b204c89a406794ce19f452e405384c21bbc02980170a55014e017806304c21aec0b680670442014c5fc8b010aea10d42a690dd17e1014e11083f90afa014c59d8575007e02342cb854d21ba3182029c39b07aa095c2ba888900060f4c2ba857d0ca220b4487914d101a0b8c0b987251212014a12bc22105aa20b440987950b3643742618b3280cf00bc03182610d76019c0b642219eae01ca033c2210aea019c5fc926f0869019e11085750afa095c6f98acd0b2e1c543e68067189d095e01f8575105a10d440687570e4a0ccc964422187f200fc7ab8b3b1602298c1468ffd0ca220b4592881b229905b65c9816d007e3d5c0b08ade811b1f3c39287cd1b7e0f4c96481df01720232007c00f03ad080e05c905e810b026404241f18ca219c20b6c5510a9a1aac53b9091171505862ba843481df162c2688f8080c704ac0318b070aea00bc0958b61029204ac077406380c63ea4095802f16c214ac0b08bff02da2c1c0bec575029105860958a1f02c22f240178b61084a0a920b0c12b005e2d840318161160e15d47e887390e4a36ec3e792d118063bcc805875917f90586095816117fe05b67be806282c300bc0958b610ce61e5c6dd86bb107a300a046c1430119052644392d0825704ac031414584421ee2095c18b21de0c52046c39b07aa07cc0fa817301c6073c0298083011a0f0c05b88a081cb15f46df90330b3a07d4755891302fa0392083c18104dd018e0318a99005e2d8489c80ef8d76300a072c02d0155018e13086ef005e09840318a6d01ca14bc7808a590aea099455080ef0f66080c7f940ef9f7616ba031c0e501de005c2be85511eae044c8718635020e0ffc176838d00c614ec05a82b5025605142ba827d0b2d05165898b0d1dc2130c12c41078afa154408385750e2a165c1a3893d0f9e0f4c1fe872503be07841588ff3028a052405541079ffa2c22077cf5715aa15d42a8857b1fbe165c5b187cf0e4a43643558b5121da0f4c48440e58dde039478090d901de16bc083830e81df15f40f880ef0b36165c2ba804f09922c4a077c3fd0afa1f343e78dbf1b761c9449886e722fa1ab40b9853516122f2c7e88a2081cb29b44f98b6d0aa213242cd87cf0e4a039456a8fd121b22d42072ca6d0aa22db44f984c90b361f346dd816d1066188401f402f81ca00bc077816104ae2ffa1a6c7250f9e4b4212bd045040b3cbc18a40ef805e0394077820504ae406c5ff4257a0362a7431b8b0b0aea08c43f78c08840b03941028a99143e03bc60384c919221f4438387cf0e4a1f346dd85510af6095c58385751f962f2429586491bd23cac357869907561fac0f0906f1801095e17d834c840b0d3407780e5040a2724552857b09920bec52c85751f92166454587cf0a561c9413283ab03c2163c05c8256840b1aec18790d906ae1aec508800305f6277c027893b07a608143e787250bde077a1abc6bb1e020d5c3e687cf1b761c943b383690aea3f441a38bd1071a3cac1d5850486d32bdc5878ef31e562c2487183b307560bb41c6803c86af166c2648b131276307a1a6cebd01df03bc80d80e5005e09845ff40ef8dde03ba1a3c231179508161188a2083e3272452c8fcb151503be072802f0b22288c5ff8a9d01de08145e640ef8aa215ec7e58f0116150396072901b01dd04a62a88a8c81df039415480ef005e2aa41a38c31105a204c3ca80e51f1e2c5c49d81f11859013693a8f8901aa0ee4026858102b207e48978128868f0334072c52b01ca0cee35d8f2f0c490a762ba834681cb03bc01780e51b5a14ac14e804f030d0a766d6852b053a0fec19d84c9105a20fc40985750f2a324452d433b85962c7a14ec52b06ae151c14e40e581de0d341b483fb01ca272c027845f146903962bd80e515622a3414b8a5a81cb15ec0728bdf06762c7a1b4c2fb069a3af21aec3fb08bd0d36077802f03220d5c1a686ef14590d5e3778aa8869b1bbc5eb8507162d0d2e35d8c2c815b059c1ee839d01590d1e26487a28687132c68e434194ce3f2c54b4117995232f464081170bb60c462658d76859b151494540ef82c203ba165c57504cb1abc2ca424f890200aa0b0cd6304c103be132824f01de098417d89c10dde299c48b82e081df09843778403059a05844f68551105a204440987730f2a) (ReplayFast.packedGroup 6 0x2b6c01380491662015c4f2913116161aec0158ced01562c8202bcb3115fa2c5c1988aec8073015c01c818b0f1601be1f88425079a15d49598413098a1e640378b588073059c02b8575009200e4267820f0afa1ce43928dbf1b761f3c0f6859d256e165c28f80028073059c02b8049004e00e45098a1d02d315f41e682c907de15d442c8413029a051c3cb8799020e4b1a01cc1ad004e001c01c40ab872e081a003c3ef0afa0f342ba8e8910b2104c00380aa807315f41e68a35059200e20b3c0490316009c0a7c0e513e904b6500857507e21e148ba84c30f3227ec037c725042d015e096857d00ae0124013814f02ce2be41e4853715ee178c0374167829e04b42be805700920f2c33985370f2e36ec0b382510b1601ba0b3c0630bc609320a7c12d07de015c0248027029e2c1457c83c908261e5c3cf8dbf1b761e542ce92b710521aec0b3414f825a015c024867301ca053a0b3c51f0055053e3cb8dbf0b3a1e7c3ca8dbb004e2c7c41492b70a82147c224802a825b062c024802715ae039635d806fa3a200aa02bc18b009227642be80270bd2015c4f689e102ce00ac1be856f217d015e1f7857d13ba013c339879704e24ad46df8dbb0982130c2ce92b713ce147c1274049831601242bd8ebd025a03cc03785750d76039402b808282330fe413240838aea0b342cb87cf0e4a1084964406f83163af4024812d01e6138c57e8b0b07f21aec5968ced1642184413285450d5e20443078e950ee60954220817303a212ec041806f0c9608dc92940f395b62d942ba83fb04ca1aec5c240578c7e22ba024cebd00920f342ba8713041d012675e812d00ae1aec2be83f1035a009c09580f30f1e2c0458d88b5023209548f2837d051a2c9405c81d10f2e13ec89b8489029e01240b486550ca60ba410c86df0e5903ce01380f323a22be2095c22900c5015e0c5812d07e23af409780570d7615ec1658b8b02562da202bc4e3013610dc2b1868710b2050c82a8057100104ae2a6812a825f062c569929d0f2e36ec35d92b70d5e2b7a096cebd09c6496c097812d010607442e0420d8afa15d42cb8435017d04ce2ba86bb01c902fe3e68dbf22fa1f3c392857507a609f496480bf0266041a104c5710419041e6df83fd0412041a158c9870f0e054a14dc20325910a161e482c884c715142a686bb18c1095e35d8b3a81571e5c3cc814d028e36fc392859d03ea4a9497180aa84a715145c98fe30a9a2e3a125c6bb15bd08a68e88b0e842f080c95241858d7647445c940bb9b7e36ec025c7a522f9001e02583cd0aea0fbc2be929d0e261e5c42c81e11b7e36ec104814d028e02ec2ce81f50dce147c07580071d51012e36683cd022a012c3cb416982d21e241738184840f3a4c1e18ede8143026c05041c79de620248f74047808e1eb410b41bd8876145c77480468357208c29341a5988a20320c5c33b055214aa0c1c83d17ad0606862802e82cf27848e889e482b71324360415386d61acc345412b87da07a208cc44d160104361cb8f9880ff3f6c01540538a120a12028c3e31ded009e043815f021a15d4871862d00a20be40138053005e021c2c890dd034a2b7457184c30c0a3c2403f8676821b0be401380530a8a0be4013802f00a2021c87780530af2095c2cb40f3a53a4b143cb405185f2009c02980f30a8a0142079c2f9010e057c08690e30c5a43bc35583e1004e04ac1fc816700a614642ba811901e60a3494e83cb0f761e5c3c48213224103ce12c8afa80a30be4043815f021a43bc013812b07f2014c2bc8519035a3fcc2cb82b101d21f343e787d9030236fc39287a101e64a74590815b259202fc02840f3810e057c87780f315f504360868086811b1d34046414fa53a3ffc163411181ce4552079c2f9004e014c09580ed87f20b2a047c1b116f901165698f7d16ad009e04390ef008a009c08883e10d56092c2e04045810e009c08880ed01e602641ce83e121c640ec33d86810c7216cc1df8045011d04665908259165901460fa81f300a204cc0a787290dee25b40c0898e8223021c2c8829a81e70e7417682471fd617fc91a801b01e6413a076c18b010d009e355808702ce009c1ce832d2076429c33083bf05e20bbc11481bd02220b72072c14917d5012e2ba842507de03941038168807310942ba83ef0afa45d442c87970f3236fc392859d03ea4b240288133017e02ec0a780ed0e321ca2013c087004e0f84025816721c61aac943832924f60cac0e683bf05de145c2fe80390221041e8be80ab2005012e176839102a6177a013c6bb010e06ac1cd802b0a8a021c0af839b005615e41c88363004e012c0838a36809715e41f7847d0096278c27e8c6b02324b6a025d0050e923844816402782ce0e6c0158391035a0be46868cc518d6071c0138cdd0266012c0a787290e561b240c1410787ea0604083856b0561054e17685ff0bc2054a0d5ce25010e094c0c5816721c61aac0e7832903563dc2130c00317363f2c5784253a1de021a125c6850dc1021e86c8086849335f480c8ff3239a0ac2110ca770a8629d20d2c6ef2209021e043826082df44e40b6c6bb0441021e377808682b72c8413e8be082630a9437f40f987a642dc96440c58d0e127430c85d31fcd021e2c882df05f2019c1a380b702da16441ab81a502b6021c3ab816e816f0a6407980c5016d)) (q (ReplayFast.packedGroup 6 0x1534045820d175904ce2ba83fd04ca1aec619408b822615343058d3f0ab2022a08fc61f1efa047c0998af515de053c35d8af0829f0f6c1588e1715d504ce7be82150702381c59b860b1aaa04cc2a685591ab504ce59d86af115a357a08fc61f163e2c643028d0e810b1bbc00e4069803a1bbc042814f003a3df40c5806915c628042ba8fd10e721c946dd87cf1de64b445c0842b172501a608f801d010a053c0c581330af60f4c2ba8f7d052e056c0018069034a3f8a0adc57525a21f3c0aac725053504ce0c5801d029e047c0428563004e03642bd83db0ac60a5c4fa89ef042a381c1c092d90c3217cc09980031fc6108c0df8cf082671abc3f3411f831600747be814f010a158c08f824a80d315ec7a08ef302aa01a40ca8338823f276426485450621021600e818b1efa053c099811f010a130c1ed854d0b361f346dd857b1e823e0c0aac9f3052e2b5208fcae31402131408f4133826627ea0a7c01d1efa062c013815515c62de41e9857b02ce026c1ed814f1f06477c5b688fb1701053e0c58563004e2de400e8f7d169e056c10a8381029e0e546784167831600747be815515c615d45c78167073e470c2a683ff06e5059e0aa818b171e009c5bc801d1efa2d3c30f87a70702053c1ca8d2082ab055402bc01d073e009c8e183db07fe1004005c00b00ad056e1168e8b1dca06f20aac085003a0f6c0724085804e062c00e8f7d0c3e02141ed8f5b1c2e48945a28ad116921ac41fb85750a9a4062042d0e1168501a64fb829715b1015e04c828904fe17dc12e806900ae4b6430b400b87b64b6411a800b0109039604d856301c9053e2bd83cf15c623d45a78b81042a0b9477986b10d6e0fdc0e3880d101e0a3c148869d0ef61e0c185833f047608f418640e5a5b210dc26f91a080db00740c5802716a601b45aa839523be399c59f80e516a104ce56e8b8f0af60a5a097cb67107e2e3a096cb19186e28bc5b9857d052d003e04d800f03b103d62be82270b2d03961c08607251e20b2045c5750afa165c3e68dbb25ae083461d40818af6020202ac4c500a9014e1c0878c803b062c00e805301ca3af4096812f01ea1aec1f38ddf00564b443578f090a8a183c78384c1098a110407180e701164b643508c0f014a12ea07ac12f1d7a014c07a412f803a3af40c5805301ca04b4097808b043e2e0a097c0e5003a062c1f38ddf00a60a843e68dbb1de62dec3e88707004e2dc434c85450d5e44d436a86d116ca0d8c1c08603168e091c8d2412d8af627e4096808b04ce165c2cd84c10d76114c01586af0c1e3c1c2209210825b27e407ac3fd0f9a36fc6dd90031eea3cac071864b01e742fc01540e5803a014c079812f01ea3af404580e5004e087c5ec40f581e6014c0c580270f9a1f643d080f50d7604b2097c0f300a6009c0728a12825b00ac1f78dbb004e46ac0c140f5a3ca2d4a079c6bb01e60fbc1e580f50f2e104a07ac05301e6213c01540f380a600740c5802701ca053c07984c9098a2de40458b7281e71aec01582751e1102061f887f280a73ea400e40398ab237aa00ec0810072023c0298575003a00e407a8039020200740c580f28103014c2ba801d0072062c0408bef171215f435d80f518b6248c522408180a615d400e803901c6062c0408b5701ea285426481ea8103014c01c80e3053a1aec2ba801d031615ec04080f5029200aa07ac6bb01c601bc1fe82cd1fe5020607189f902022d94328841e80df134407a80fb05ee020421b856309e61442029c03900a601bc047c4cf237901be00e818b15b6014c4f28b31099200e407185e7200602e46df87cd0d76417c2cd802b0a862caa02bc56303ad014e02b818b003a2b6c2be8027162e2bf401c80e320061d1c3b38101161601bc5768afd02022c2c146805280df0a341e78215036d015e0c5801d15b62bf401c8b3101c6400c3a58773020226ec585405389c63e9c04c8b1715fa0f3c31f92fd1eda2c841cb819300a6073a00ec01d00ae15f401c80e307de07d46df879723c1007604780570316007403789f0803b023c01c818b003a456c02b8255025d007602b8575031604b40998b5f047204b40c5813316be023c4f8802716a604545aa8155098a2d64834801d167d05560c5812d02662d7c02b857b0aea166411587ce8267062c047812d13e2056c02b412d811e015c2ba818b025a1e643cf87250f2a4a947db80b90af616642608e4913f61aec63a802a825b04b40c5808f00ae00e4071802723ca0f342ba89f5017a3edc8ba88e30e421cfc1d983eb137e1dac1538b6f098a09b45b99069168504b604780570aea062c1f88da7025904be3c5812c811f015c01c808f0afa038c1f781f50aea3f0c1e6857d0c61023e0c583f1025e138c02b83cd00721aec17b82cb011e06240aa412f80ae0f3401c818b020204bc5af877116a104be080857503160fc48ba88590f2e1e7c0a18dbb0f2a1aec2bd859704a615144168b6881572de4416806280af00e4097857d01c60fbc0fa8dbf0f2e009c94e91ab15f101267ba864b05b100e602b8039031601240998b56809720343a387cf0096165a024c18b009200e402b80ab02fa0a82055c57b13f23f2c7e484c5170626341344057831600e456d80270092279402b80ab1ba22c2a055cafd162e197c2f1802b19da2c847d98aed1eca489202bc18b0072) (ReplayFast.packedGroup 6 0x32e08c86ef01ca044408f801d01950746539886316e1032e29580cb14a604ac56b411f801214ac08880e50232061c2ba86ef255a047c56b41cf839e14aa088c19f023203ee2a283e71bbe3e342858d0c809715f402540e582320394088852b0dde0ff428c82cb01f50586325812f811e42fa088c0e50a56044429583f9039d039608c812f036e067c377851900c644e4072412f825e067a018c03102c104be0ec8119036e007402383e70cce1464405863f033a377c96c8dad046a3e3428587bf1a8233d4018816108a6350a08cc12f02322db41fd81ed15c615d40e841ed825e04645b681b71b5a067c00e8a7b16be2de4146854707f644d41c1880d09621ea20e8c2650a5504be29581d1023204bc0f68a6d00c613242a3859b0fb21e8448e8b650fa21c1c2e68b6310c62b5435783830b6e1a2c5a081df16cd07b628c84c9105a0b84409862d0f2a166c2a38845044104be0e88119036e00243248de90d3209bc56a857525a21abc2a287d10e0e21143f5812e83d70f2430441d18232074401389f483a3011c08c857b140227cc7a088130f2a20343b383fb03a2270c431854713b2166c26084c31b5a27ec4f88fe707060f3c14692170c5a482c3d441d78e9a204c79541198232009e86c80268233075c08c852b029215d458981b722722a9208cc52b11a604620efc3930685075e0ef81192262075c2ba819f04ad077e08c81d990ae1d3440983f91e55075e08c913124e61c0c0eb86bb1be5075e26080090c923f9c13141198232011c0a4804f036e44e44e4411987f2046451a8651229a14ac0bc89cb03a3002471681cf809e099208cc04707f20464132804f036e44e44eb411999da14641fc857d1e8219444068811102a45343b987a102e605e408c804f036e27346d689c7051a485c94e82cf05c6273c11b83ff104d071e54681af15f104d609a8a5a837b0dec28d8547037906fe25a8f888023004400441bd93b2206457141b79b5a00220d9c00914d506960048a8f1f96297a0cfc6bb00e506561c982471ad2123c6b541938a8e05b20c4c84501723d520c0c077219a1814290868a82fb021c4e54165817a3292079c16501e505ae39281f681873a2c77281e680cf095403380c282cf04042f1415b85c6485a0a7c5cd161104ce53382c914b104b680d812c80e303f4038412d9d7a03c642986ef01e204b40998045029e2dc41dd8b16829f03c40968133008a24dc09fd13915ad04ce0c0812d8dde3e3c0788863019a04ae89c811fa3a22b6a07dc12b161503c637788530016021c0788aa907e20b2c52d40f181de002c8e8854514e61abc1fe90190c7e15d44d68a5e81df496415240e59542474454e40d99862008461440c5861209e2050c2950b79014635a8050813b0aa409f408b899e0b5a042c3c3062d01be2bf80f0800b163c002406d8b1e05aa034c5410365019e07d80ee80af018c6024045835a021a00ec2f900cd003e3538428800b0674002400b802e002600786bb007e062c00e800b0aea002401392d10f9a1f3c6dd872525ae2d4c5ac820303ed007600e800f0a5500760058c750f9a36ec0c5801d00121bbc02292d716bd01160058c750fa21c1c3e787250f9a36ec2a185750316002401392d716a64b3c3578605008a1faa007c00b0aea00740048057001e1aec034814917e101a600e86bb001201a403686ef17f101b602b800b110e31d2034c0270d76015c2be8113001615d400484c30b321f343e7872500da2f6c1e892cf03ee05340a3806880db015c261889680d31b2c0834057801615d40c5801d0012009c5a9800f07a22d642a686bb16b640ac3e787d10e4a1c1c37783db03be2d7c30286af00da011618386d68017002400e840b031601147be86ef160a015c4ee84c90015015e004801d1efa1bbc582840b031601140078aff0986002e44b86bb1601002602b800b0aea00240cf905f01724b2439287cf25a200fa02bc009003a003e02b800e80170214005405780de0282007c09b0ac6137c02b8e49073e003c04e405789be10dc062400b801600741ed80090ac601a47be8027086e4b640cf905f108a132c05c862d0c6a0ff402b8b3b04ca1abc2a2860f1e0e11040718499092e12ec04f8e5480af0ff41ed85630afa3df402b84c90bce380c071864b1d42454c011850e80af15f44f08003079e4b5c8db880d13be3e0c3b3843313b5002e00e8009004e0f6c072839f0015002602b800900d215f400e808b052e3f2c3778262811715d41fe8265008f1aec0014009810a0074004805700d23df40c58027008e04b459b89e7079e44c458684011f223cd45914047803a002402b80690a9a3df402389ed098a166c3e68dbf1b76215c5898ef31f221eaa023c54d0986166c3e68897058600fa004c057003a3df40c58027001204b45778b3707b6187c7ad8e068013015c034857d003a3df401380090116187c2a6804713b62bd426486bb112e0982045c01d1efa009c58f84c30d76225c01f4057803a1bbc02b4047842a182c67b40099d163b94741822d045e3b1c06c80470012169c72e405780ae022a005d1df1cce002a045c01d022601a401383db0c3e3d6c08f83d3011648940998bc1041a1aec93241338aea15f42a680f50b2e050c3e887070266181421683fd04ca0e540dd8bc4826733dc18284908117047c30f81130266)))) (q (q (q (ReplayFast.packedGroup 6 0xff40898005058a01cc6f992d70d5e0994307880f1e0e01643af8974815702ac00840678dba04c2019c03300cd0306676819e80cf1aec0334033836e021c00280330182389453740c180221324055c113112e067a019c0051d7a00cc051c8031c1e0674064820b02b21af2019c0110226067c00884c9036e021c00281c90246022c0199225015500ce0db8011022600141c9824704fe00cc7848d7b00b9014e357805280bb15ec00283390726091c13f82810a8a01746868495014502ae44b8a688117225c0d94067836e04c2031ce250009012e1c991ae805f1e5c3cf80bb24d900467c78011036e05f2008c59100223d5c42986f4802300bc3778010805f1aec0398005002238947be89c313ae225c96b8259098620344e68dad13a21d9c7c889c7108a417c4e2862d017210ca008c6bb00e606dc008401d8c8212dc14a91ed058100468e889ce800f002c2954005800a1bbc0088005000e03341504011800a03c400380c1000a06440034005800e012c80d852b0022151c031801d000a001c0178863162613242cd87d10e0e1cd43e98791029e012c8eb8af707060c8c0c08ae703be2c32031c0070096406c0028011003a00bc03389de80970014008801d000e00bc35d806310c6151c0258b130cc62c2a031cc11161e0fc4055404b805e218c07789de800b004400389af05f61aec0158547005e173402581ad003a1644002819d0982132c036859b0fa61f6439187a1123a30546078c090c9a101c05c81f903ce159c08b404b800e004417d89af003a00bc511891d0f3e1e5435d8063000500462bd8007003a004475e901b0096022c29580cb154a296426485750b321f346dd8ef723ae2a6a065c007003a1aec102408b83162a2c552829714b1012e003901b0806163c00e802f139214ac004815d1e5e28140fe8a2106ce1392008c00705f600740038011135e27240178a9d07e20f24209879f000a1e540cf84cb12ee2a7a00ec08b0dde012c089801d0d76032c2a3803e8197012c00e80cb10fa001c35d808b05f6100c1fd857b005e165c2cd857509922cec59b83db108a417c89a8649056a2034582815b0789032e00e80070d76022c17d802f0f9a1f3c6dd8725105a35bc89a8b3a8117001c02581130116030475e408b800e0074045804b02261aec01580638a8e018c2cd408b80961f346dd81130d7644d4015404b8096001c066808b00960304003408b800e0644025c01d0af6001c0179041003a001c75e82fb2036013c1ae89ec803b012c37780cb01160fec00e8575107e1aec1328acc803b007404580cb14ce20b426486bb1026213453140cb800e012c797808b022614ac82286248117012c00e83fb000e406c0e7404b8096022c0658007005e07ac3cc87250af60f24089801d07f603542ba8da7257207dc26084c50172417c25486491521035606081328197007402581130116001c52f8575107e2b0c060c58f02ea023c8da80da81170024003858f01163af2025c01d018215ec003802f00960f2406585010c960df489b40cb8af6001c01783c9059200741fd89c1009e275c0ba8255138e02e414681e31d55012e4e7812d01fe012c55f408b899e190c04580dd00da42a2060c3fb0016073a00ec00705f6032c089819f000e032c01791d1002206440028ac3099620b455e801d10250136060804c8197001c17d8007135e06442bd8007005e06dc4e7828513ad02ae2ba835880cf218c023406389820012025c0670fbd00763ca8976800f032c0058007003a018c536857b01ca410456a401d8156012c00380cb0016007406a8ad70aea03b44398b7081db1bbc1ae8b7881ab02ac025857b000e032c06a83c9123a0b243cc87251ade044457140d58196001c02580ab0d76005c1fd80d50aea2b7c56d8ad307b60a3489a83830282135c40640d58156012c2bd8007030e1992055c0cb1eae002c00e800701aa2dc40258853057602aa06ac0070196214c2bd80d507920b240c240d5935a18b406a905f1eae0fec2bd8b8310a62e242618f128097001c065800b003a29bc005804b14a615d40c3808d8d7629da025c57b00163d5c4298a73050a29ea003c00700c615f40259041000e012c35d808d22722c3a046c0cb0d76012c00380631eae035482f808d1822305c12a891d0a9e255c60f408d80c603c428d82bd182a130c607404b800e032c005808d14b215d4031811309a2005c35d8a8b154203c40258aa50e4a08340fb85430172392454f408d80163d5c06a8a9d10a62a9400580170d76417c5458aa1153e19cc2a1895681071aec53140078196002c00e808d01da001c0d780f10afa1bbc31f801700ce2fac4228082800f03c400581130dde005c0338a93155a001c55f40ed823203b42ba83f9001600743ee85bb08be30ea08cc0ed0aea002c3ee8017159a2a4c41686cb098620340aa8ac4811b032c04681118c7e002c2c88067108a159c3ab8d0c811b0394065808d0196002c00e86bb002e2cec58d8b01105a19441e7880d10221d9c384821b16660624351408d8222023492b411199da14641fc800b003a296c5338a5d105a19442688017101a203c4088815229a295c90b8e110ee61e840b9828d05c626ec167929d01c608dc52f83ff06c2151413285311c86119a072c0cb10a6032c7ab8ebc819703940658063023214ac8e886ef16c9) (ReplayFast.packedGroup 6 0x4894542403380920fc4017800b006600340dc8ebd01e218fc022857520da3aaa019c049006600bc005800d00a618fc35d90550ead014e2a286bb0aea0fc41ac800b022600145668169013a29da024c02f001a154400585450d762afa019c00d005e00cc022c5510022002c0414033801a151c019402f8a561514006402d8a8a001a006c02f0aea15ec2cb87cf0e4a07dc6b787cd1b760f44029800d005a002c002804907ee0b946be87890c960a2c3418044809329c42d68130805f00b400680530022001401780550a4a01642d6804880b307ec02acad90b5a18945924053805a044c029857d000a0b142ba83d101ea165c0a681470f9a1f3c083816a80a700b400680530afa004489c86bb164a4a5417540538016004452e800b002233b4041400d805a001416281130af600342ba83d10b2e1f343e7872503ee4b3c0a68147020e02e46b78dbb016e002c2c8804500e203f42d6907f09be251409385710ace1d4410540458172002c04685190916192c26881010976417c346402f801600440028a53025a16b4531400d805a0034017804520360126008824a808b00bc016800d07b64b643778005014200447c88f6504ae00147c8801102021aec9268b0100a62bc2017c005005a02dc00580110b221464017807101fa41fc26f89450ae2159c0e987c5041500be0168005008a003437791390016004457183830092130c56e86ef15c6028456983db25b210142688101249a0824422905f005e0ae40688e8700962b44029c6191c0d01263578519002200142cd87d10e0e49a4345860715ba0654568400d805a00140068053008a00b40058011000a01541e4891d06f61e5c6dd824b07e201241d4844280ab004435d8b2c80a700b40228011000a00340954045805a002c00880830067004400580050142295c0778a5323a2297c1ed8052805f10dc7f385150c1a008a016c31d0af6016401780330aea0f442cb87cf0e4a35bc0fb92cf005a051c02a86ef0af63f2c1ed8011008a0d04264805d0d762a4a02ec57b0d5e017404540558af6165c3e68005058a041c03189c2809f15ec0334033805e1bbc0178033008a013c02a83db002200148e082570992166c3e887070e6a1f4c38487610e4615ec0088005058a000435d826080ab0f6c031805480cf1abc02ec0050f82043c2c78173050615cc26084eb0355015600880052382015489c8ae280ab0044264859b057a1f4c569832315a1013e02c802f00660114008800514ce13242cd87cd0fa61f446dd87090e0e013c53185ed0022295c1ed800514a6014e7c88f5b244a2952027c4c907b6004400288970916014c529864b14aa091c08782da808b04ec0024033802200140198003008a17b44ec404580220014017813b13ba1bbc4f683db25b2013c1fe8f9104923d6c4ed8ff51c0d00ce2bd8011009e165c3e687b71b760014245805d0c961f04087858f02e612fc2208528805f01642bd8011008a00bc2ba85970f9e1f6439287a11ade00cc03381a4806715d42bd85970f9e1c946b787d90f42271c94e89ce805f011402c857b002200cc0178073079247440158fe900aa0dec0b0913680ab004402a8a6080e700bc02c8033008a004400280730056020632f812e80e700442bd81a5000a4314095402f80b200cc02282a1000a01cc71283f1002206f452b8a6714a645d4264802e80e715ec0088005034a2cc426482bd1c4a2b6a00ec3e5003900ce008804f0066279202cc0050012220402c405d8022013c0a489d880b30024022c3e5000a00766f48ebd25b21a84052801c80670fc41e48011000a23cc0408d7d0d5a0d8c1bd871b0c96124a018c00511020022008cf8f00c600cc0028031002100ce2c8852d00b2067c008819d008a00140e48123006606b42a385251d7a021c5bc8b6f099232442db87cd168636ec02e4059806600440228a2d02de27d2019c0330dde00cc0088193006600440608059125614940b640598d76004401980c11eae01cc6d691390d5e00441c180050066028c5af832f015601141628123012613145c7884520be18b405c8301169e01d410a84330eca1da43b687b70ebe1e54139866b00b2119a049c011070600142cd80930fa22d3c3838393048e1fec36b40c181961aec0198f570181032e35d80ab000a004401984c90b361f346dd87d30e461d843c887090fa21cd438380a31eae01cc0d680451b5a0af406587cf0ece048c0ce805d019a024e2cd87d10e6a00442d180930b8503361e783830d5e3cac0c0848b0dae0ecc5a486691eba417a065c1ad058a0e0c0008181167e06545ac40ab806600440c980331eae001405586dd014603063128072815736b40198f5700221aec03985cd010e28044f889f707061abc05589fb09861ffc34540ab87063d5c422905f060218b405c89ef0866181c9358768810f44e40084033800a004475e8031902e199c02283e70c7e377c09192d90d4202942a88f8d0a161efc67a8d410062350a008c0050022044c0e48033036e021c03387971b761aec41e807280cf0fc48ba91e5151900ce35d80330022044c07d8072806706dc0198ac3015606dc55d80110182019c53d40c182260302055c1b707ce0014055851d14f502ae0db832f000a00440e48a97010e2ac47c88a89042a02ac26084c51592231c1878011098a06dc0438ab10702)) (q (ReplayFast.packedGroup 6 0x88c8f980e301a61ab4783812c8013064409381611b46003407f86f50012023c0c881939e5e049a047c08702c204b4840874d102637a409c92d70d4e08440154009810e0fec05f816101ba02f40048747011e3f64840812c83230e241c180ff002a03f6006816080c70f8482b862721c5017607e80590de230c202cc0fd00b22de42c4805d187615547bf405d80ba2ac407e805916f224dc29c8b1f034e30a202cc06300b10006000872e802b000400a418b80020a8a0c4c0011349061e00091b8830b000470c4183800229e20c0c001152905f6000884682eb000451d416f800228a20b6c00117a505ae0008b6a82d300045514167800229420b0c0011485056e0008c0c82b300046134155800231220a7c00117ed05260008c5e828f000459c41418002316209fc00118c504d60008b8c82670004570413180022dfa097c00116ed04b60008b86825700045ca4129800227fa093c0011581047e0008c548233000462e411780022f72088c001146504260008aae820f000461c40ff800230ba07ec001187903ee0008aca81eb000455c40f180022b3a077c00114c903b60008ac681cb000450d40df80022d7206ec00117d9036e0008a8681b300045d540d580022e92068c001173903360008b4c819700045dc40c180022c0a05fc001165d02ee0008b34816f000458e40af800227aa055c00115e5028e0008bc681430004506409d80022efa049c00113a902460008b10811b000460e408b80023082043c0011825020e0008b3c81030004628407380022922038c001183101a60008bf280cf0f4c19a406380021bc461e405d800230f42b080011c9630f202cc059186228d42c1806300ba0d8c1c38389175a2ac46d18b1f079a14dc60391f117be45cc3cb867280c730a406c8ffd163e368c558405d8002160c61883ef187a10543cb8dbf1b7607cc7a592d702e61ab43e38c3a80b330c41f8805916f2017461d8f2b10261d3495f8045156101760008f79187901660008c31187a01647bc8c3a80b3000461e8eed180e0fc47958f15102a2ac43d08389126e112c58f8f1f17bd01561db8dfe80a7160c30d404f870602ba024c0010dd501160008f15002900ce0cc8069006611cc2378d94806711ec6c7403180022fb483a8c2e805f0004048402d8002486a014c0010e5e30bc1c08bb8804f0004519837d148500768f68247072e0894052401180020c6a006c0010051002e1b591dc80131d9c19040078d3210240fc81fd020604242b88242800b1d6c3fb87f91b761dec7a886e68003009c00486ef000200240028011000e003400585ad01e221cc616400b800a0034000800901e20044003800b15522ab41e690b903622a9a008c00500120004006800b000e03c40b38b75155a06bc61640098012000404e8004801300b400e80090d76001c0068005000202845a983d307b615d4005859116ea149449d8b6f0f9e1c9413e81e1028602e496c8101002100b635d80070aea00744ae8001022600340028c3b01422f6c2a8820c803b0004005800d156229bc000800b001a001c2ba857b0226001416280a1151a02fc106859909862aac1b4854515590046268924d24be417c10486350ace008c2894009801a0004003857b000a00240088b7107e20f340da864b0202096c0f4854716e900460038575001a06bc4ae834a80130034000800b000e15ec2ba8113002200145548ab114de02841f881c722ea083426892b90f2e02ec2618dbb155a12045554007801a0044000800b14b600140038b1708020f6c00485ad1636251420e85250aca2c52004c011001a002435d8b1a801300040068011001604fc52d4007801a0044002800101422be40058a5b07e245d43cb8101013a36fc6dd8ad708324094325825b1635000600386ef0001001e0008009005a00740068007005e00c4015801101020012018c57b001a151c49d8fcb0f9a36ec0c1402f95521e2c546402d801215d40038001001a001429581c10aea2aa44ae8e2f03a100760048007005d00260068011162e0fc40068011000e296c4f080010c7e002457c91750f3e1e5443e8845163100260068011000e296c00080050a5638bc09f4007803a15d4003834d000a002400080df017200742ba8053000d007600486bb000e00c40008011001a2c5c0038009000a151425b801d0d3209dc58a40018af60124016800d006601140008129052e15445584001805a012475e83db006601142bd8575001a00141628fcb0b2e2a345ef87d30fa2132411887230ec21c2439a870717aa00048e08b96808b3af41ed857b005a15d4002852b0c9215143578ded0b2e406405c89a080673af41ed857b009200b42ba800d000a05f411885511456165c09d803313ea013c2f6804480a7068c13240499d7a001c00486bb00630f5c70b8624805f00340be8873145900b60068011005a15442a2802e805b0044006802d07b6278458f84c9000a0b142cd87cd0fa61f446dd87230ec21c2439a87071de62c540188a5b000247045744031801a00447798031162900b6006801113c22c7c2648b17026a00b4008800d162e278458f84c90b361f346dd92b70d5e14aa022c0031f962f6a019c00d000a0b1405f8a12805f001c52d400d801a154435d802f001604c4017800b001a1d5c26f800500661514050926f07b601c453b8f911eb6) (ReplayFast.packedGroup 6 0x8fc3aa87e10b92171c64b8e83193d04662c18a02822b0034377812701ea04241b28de481e303c407f83cd016d03c61e483d1017d028e0b0818900be022e2bf80468107037c17d8062810304bc17d80b680bb1bbc028c1910102017402880f10b9a1aec09f405d832a0172028c01500a2020c006805c81071bd40c880810d7604fc172808306c60e7c051857f1cd604ac17e81730ffa043c04540838322020435d813f002a014477b88150f42020c0c880810232003408a805c81071aec09f812b0106022c20491c281071aec09f8da3025606440408ef7102a1e84892808306260462095c191010233b409541918dea0f6c1ff819108390656006801500a1064637a838d072a0e4c02e80f10146005402880750322020c0a580a598d60294662405b87260e540898fdb007e1abc68b835306a2055c3fe87af04d6016c72741918de2005437782fb025602a689c819e810b0f6c30380850dc2191c30380850de206b408080150dde02a468286f1002a191c37781ad074a0644094862d1a1e07c433c8ff5093605ba054c60700ea31ac6878d051a2a3a643d7917e810b1bc400a86ef07b61b6c0d68101032a02141608075078231ac6878d05015220141d283f3057d065602880a10c0e0b0414a816f0ca21a4a0c8c01507ca477c05083ff083a04441c186ef00a20f7c01f86af02c6345c1fd834905a205ba0c3c6bb0091059e0a580bd198a3ac464d415f9fea126a0abc5ab0b7d051610a9254827b181c1c086d2820304041c1838101b5040606c838b0211033e712816e81832c3434a8b36816b0f2c19e407b8c321a1c30f406f80de014403d8f1f07123e340a1850316be0f2c92e407b95c60fbc0eb92be80df014492c87ab06de47541d6925c80bf0fc4361405182ce392c0b3856113ae014450085550de22914001805f147a101c417893713d9017e0b385550a72000a028c1670de201bc4eb805102ce29141e4858300f627b41be91d109f6017c00181730d5a16141af407b80de368c4eb406f80a201ec0378a4506f60fbc05a9249000502d60b3855502ce16140378a4500a2233c8f2407b8286052c7c689ec80df1bc40b3405182ce01443788a4480a3160c0b3805113da0f340378a0f070e017c27d86ad0d5e05cc3e3800280df01bc50e805d00a227b40108a3d05da0e3c3558f2280df0ff40b380538bba45d2028c05d0d56059c02e815f13ae44e433f8002808b0054029805107da496435d804500de1a54623893723a22c8c7808c2480df0fb434a8ab480a3496400a901b09b21f540b9805307f619441548abd1d1a30fc6298e97210e15044078e110e0e1734037852909da394c26e86fd00a2171473086cf0d3d014e7bc8eed24b20c52016c0c700f6014c0168a1280f7091c0808edf05b60f0c3258e931eea0d8c6e9405380f6014c2c183ef035a01dc6b380c7142617a41bd8745226e121c27d87970c96038c05a4053a052014c3cb84c7119a0392029d0290aa618143cb879d0aae1e44241402d80f603041f7844700a61e5c006802d082503065cc80c7048e2f641e4837b09d102d60b98dbb1d3a46c203dc40b0341018e06080630de22bf2031c063019e295c1bd83c900f62b4c814925d0f2e2c047ed8e2515f6477457b406380f62b4c7128af7027a2bf41f88af9018201ec569858907c21bb4582869515f6101c82b8063016a07fa09ecaf9027a3b9c57d413d827a14e4580413d80f62b4c06081038b1238ca03dc07b14ae033e62580c080f701ec1fe80c122722c04029c55b00a501ee03d9139160101ee03d8555018101ee060913916021614067807b15fa040c5828ffd15f62bfc2a98605035a2774898807715ee3e44053861f1925014e269805280f70e240ab8af922723ff45808afb028a2c144618af7080a031c5728607070a1e5c3ce8dbf1b761d848be900b02e61ab409e8447046e01ec57f41578b060dec1e483ef0182146c3a284fb16021e5c0b98dbb0d7d051637680c082071bcc06040fd87b61b82069ccc718da029618f9052811f13348af901281134af412084b28053152c3ad402782220bec09483d91f1a38240a180b9005205bc3778167004e028404480e51c5a0e946fc402782ea3e0c0134089879e05d41b582e50c0e08543be830b0c5a1dec46087f90d3206243694029822200a4072828d079e0bec094833702e900a6088817505f604a4716802781260624424401d812605d42e68110801305a420f818080030024000818706e200340ba400180120644000809306fa0034084400180120d8c00e80270002368c37a8029079a0df40528117011e1e5c3048057048e10140449127025d023e1be83f10002009c6df8dbb1e5600ac7ed812f23e2420404740a587e20f3405e91750f2e1e646dd87251e56077401581430375023e1be805680530df405b401d9e02002400680af079a0e1c05083f106c63cbc0948583018e05bc1648167003a039494e87971b760944795858b000500761ee814480130584004800d0051002600480fd030d002637a8191024e0d8c004801d01131014123818f240246bc0ab82f502063d7c04480a4803b368c05f8161003a037405e9069023e1014123800d01fe0f44096858307fa06a439c92c903ba15ac0a181bb02821abc2a48d170df605cc81c815705ea3abc7af401d848e17ac202801d09fe))) (q (q (ReplayFast.packedGroup 6 0xfdc15740058706152c357857f0009013600b802d1c96047a022c04d008a011a026c017005a3de408f4045805a005c08f8045157a158400b802d1d2e047a022c02d002e49645c186bb2272314a016c6f1005a0054039402d87b6061c089802d01da477c04e80a71bf500b613d86f1030d0086010862b00420bec7ab8135031600b403e92ff00bd00b602980211eae01cc026805105f6062c09a8045226201c47c8802c808b014c01083930089014e7be8020809b1bbc010404580423d5c039809d01da01d4053800d031636b40618c67042a01a2016c0ed00e60274053807506fe31fa010c017005a2e0c010804518a644e47d48abc808b06fc010402d802e008408f84e102a20132010c017023e042c5c18da301522af200bc097002e102c029802b00420f3402a8da3005a3e2c5644021808a021403780550dda00b400b808514962e3c2c180210a6e01f460d88cd0f2e431c8f28bc1018e0162037c02d010a1bb45c78da3159202142ee9028808b021408580850b1213340e2853300aa00b400b86bb008a18b431f8a4b18362fd405e849e808b133404784a901123b2a016c02d04be199c03f402d802e00b41f88085081601145a48533174219440378b99079645d414682c90f2e409c2bf876f00fa00ac3b189ba80df00b40428045169214cc5d083f11b5a01541e6841305921e642b48725254a02e480f4045805a021446687971b3a19cc02a87b1173100b601683f100aa01143cb8dbb002e102c795802b00a725ac0424045879a4a6a016c3f1010a36b40228da300de44c40298bcf1522233408c879700fa1d14016406f813236b40378b588133042c042406f87e245d43cb8dbb002e02142c3845116ce447c0cf40459b5a005c0228a1713f6014e1f88053010901161f38017010a02cc6d680b1144a285c05a807c802f027c03780450132005c5ac4099810a02641e683f10525027e042806f07e245d43cb8dbb1e56011446686bb171502667c7805480df01bc04bc6ed010901be04284d90226021404b8ac91ece24dc0374097810a1574630804723a243bc02c4085802a062c8e8805f8d76052202ac0bb012e2b7437886ed16562cdc2c1808500aa2c641e4837d0d8a111427d805f00fa2c340b986ad021a027a02ac085012e2b7405d83fd0b061bb43788b2b013201f41b886b11a2e3d2c02f8055101e20541d683cb0f061e8419f8aff218e08dc85d8aee8133021404b8add01760ff42c186ed166e1bc459583910146031c5868f77059219448988811075e0f2c4f38773059e2bfc04c8690814702ec3768b370de22cac577861f070e4b52042c09715ba02ec2c186ed166e1bc45958a6107123ff4461807d161a02143cb8dbf1b7641848be8f751e96038c0b9864b0d5a46c404fc07f15dd021604b8add01761bb459b86f116560e244618b0d1ffa01f41fe8745218e021204bc0bb0de22cac04b8f0d00fa0dc41f585890dda03048608409166607f43a78173075a39aa04bc0bb0de22cac53086ed07e23e2c5998fdb00fa3894060408b8afe1abc1c4805e810b2c640638aee80ff187c870407d80fa30fc378815480fb0fc403f807d082901fe03f8be30816419c7cb8387015a2eba03fc3f1253a01f63cb8dbb1e561aec62340478b66345c3578f18807b014406c8057003a4382013c027000500a62178186803b0f5c2ec86790ba6057a005c29504be47da003c6b107ee0dac1728dbb0efe002c3c486e5067e05ac1458f86800702bc0038001000604a40b083ef079a10443cb8dbb25ae0a82003c0af0006001c0ba801d02de00f408881290dde01447c880a10c0e00a4049814b010a03949128ee50fb500a608886ef00a23e44050860707020e5401482950c921a3a014c0a10052044201ec0071dce05d2014c14501c9007605780030252007408886ef00a20fe4003817502fa160c7a08651101e204c782914d0ebe1c1c3a680eb01d205cc02390250d5e05fc04983950052050c0a686f70e2200f4039807d0ac6075404f80a10702181c062813c807b1abc38e83070d1500a635785831e822034392880f0e0e0f440ee80b920be01cc38e868b0d320bfc6f4890f01c9007605780030252001c0ba80f70ece0072003c32f030d000e00380af000605841e680010116017c357807e800f02bc0018161079a000405140038dde001c0ba813f019e02bc00381751dce04441c1814b07a206b4045805108060b141fd86511e822034407870707b63f6c00186af00521a2c0b186fd0d3201cc05086030dc20e4c01e80d70082025c14440d782e23a1c179875306b60a2c31385f90e2e048418182b71aad00f666c853119b500761c683d505da438c355853b064a0a2c15980e507a600f2003c0af008e022c1fb86b10dce203c3838783065e014420185190b66035c0b7801d1ac6470c0888363073e054c1728e6b014201cc0b9813d0ac6001a00ec51907ee1ac41978093003a0ddc1a2910909ba05ec1ea81630dfa0b8c11b86990142180c1cc828719d604dc19340d78a32022c1fb86b10dce203c3838783065e100c162865101ae02840ae8093003a0ddc1a284dd02f60f541cc8d8905c61a6467583c51e4641f4314415d81ae028404583f70d621b9c406815d073e03941e985b1121e436c088413f9e5e024a095c32f0cce0b1422a825f0c2a091c6508c990bca) (ReplayFast.packedGroup 6 0x6c0018f2f00f6009c0ee87390e7a36ec39a86490dde07bc00a83330016000c04682fb003600447ed814e80230144008911f0afe05cc19c816c80f719240c0402180160e4c31682fb002a006c001840707a602f4010804f031e07e4071807b0eda0aac1098ea519363e841238ea280f71d0438581dd217a0472027c00b00131aec004402180160bec00a801b000607bc199808d035a0a7c0b3400b80f600540018407004200740058fdb005615fc2a586af245e013a03dc193002a0ccc7ed802b1e5e4744084407781b6042410a818080e7000c053809918d9009e013801c80db175c2e985d50c2601cc25285a100d901ce03984cd00e6175c2ea898480e7174c2ea861300db03f437a406b9a5231cc03b8d3080c731bc03e8d2680a731bc0448c76809b023c696404b8d5e3cac77e86d0802f005c639404580960114696806f1a690116044807b1a4d00de042805f0db1009e0a5800a803b005400e8003001a1aec0228146803b061c0138133002a1bbc0018051003a44c404d8090803b009c377801500060144303803d016e097c09991310122343c00e80630f5a4892013c0150037006c05580031e5e03bc03a86bb028e3b9c05b86af004e018c10a8cef045e3b1c0ab8c84804f1aec2c780a3003602ac77380b71e5e03bc1bf86bb028e014430386fd02760fec048401b9e5e03bc35d81470726009c048810f0f82091c6dc8ed11dbe066c0cb82db0d5a02dc14c801b0c9600dc2bf86030dc6203c2a583832525009e35d81470afe3cbc07786ef00a23d044078e110a961abc026400f80a636b401e8f7d001e04bc02b8108801f230400780271efa00f409183e7244a01ac8ef80da80d70144001800700af44e429540279efa1a6401e81db0106045c0c0838307fa009c295400f91823df4200803d1c123e3475f83a50192003a029c03d1b5a048c1f380531efa015c0b6922501aa05ac0b48ffd23be056a029cdad007a015c0b683cf1b46021c0b4837b0d7601fa003c2f901be01ac20d80531c12001c0998f5b02ca0332035c0df07b61b8403582f90956143474181e5194e0c14677406b87b61b8406f83cf05f2044c05c806d00e60a341fd865100d63d0440688110ece1dcc38482a7059e084c11b91a504fe180c33a84c101261234252406b8afe14aa029c06d01be001e1cf8183072604c420d83cf0dc21a641fb80070d621de4029863d00d615dc3f8813308a205aa039d1c502d501b606f82f9019a3a2c912404b9a6234a40398d3a80131bc400a86ef0de20ccc08480fb0012060c97f80f5009602841998003027644c40b440098096100c2c780a3001208043a1806c8147190c0c6404b8de2005437786f101f60024915800303060ccc025409d813a0282025c10901424bfc07a91552262038c0b4804b0139002637880fb014215fc05184031c4a163c0b481ff2292378c32880e3020a006c3a18008814703ec2bf817303060ff474892d6814301440508c95152d028602880a115860fc48ba87971b7623347958a7b02062b32050c6f100a1027606d81090662060204dc0ab1f2204ca00bcd3b002e34a204cc079008e036a046c00b010101fe0b58d81011901c603f8d351a7e01c4696407f813601fc04c8d26813734cc0398d2a812b061c797818707220e5404e809b012a028409680a30056000c37a86af1a2e055c1198f0701ce33bc043859f0061028e0e186008143061c1c88395013a026c6d18363038603c4300809fa4ba00aa04ec6bb030e0e5400a802b0722368c0e68085013a032c02f86af1a7e345c0ab8806813b03c41b1925c802f11d400b409988e2005a03cc079002d025e2a980168127131c00b408f88de005a044c46d002d02162a4801680ff119400b407d88c6005a03dc461002d01de22e801680e7116c00b407188b2005a037c457002d01a623d801680bf182c00b405d8c0a005a02cc5830351004e009817680ab072c743404780ee005a019c07b0066127400b403d802a0cca011c015000500462a5856c801700340058023007a011c02b83fd0021011e1fd800a807b0154011800b008e0fec00683b100790156005800d07ee0562011c00d022e02f400583ab07d20ecc02383db07fa0fec0c3812f00ae1aec08787c106aa493408381731bfa15fc2a586af00461b8431682ad01f2195c3b2400b801a011c005812f0d76041c2a5800d0d76041c795880f1c221abc2bf804d8b1e100c2b984eb22350046717812e8017002c37780468017076c08981ad008e00340058117017a00440c380571f22326c06c91811bf5002e023800d0022061c02b8f9100160362023c1db001a03c4023812f022603fc0008d810d76041a023c00d01fe061c49b8fdb020d011605b91d1017d00b608b91d101b900864188186800700847808002804f15fc357854b1ed1008601081610222000c8e8819e8043017408880031efa024c1c18027033e000c17d812907fa058c18080a0802f005c016811f1c96005c016811f0dda00b400b802117d2013486c8c2a804300b400b8021008a047c2b08abd0aaa314c62b913917061abc2bf804d185628fc02a83d3017a0f8487185a10c5a011c68b91b7080e415c0ab8dff181e39f41698d0f1a1619b4689404d802e00b408f802100aa01342a085610aaa2af4629857f0d5e013c0b9817b02f201f48688b8280a7)) (q (ReplayFast.packedGroup 5 0x4941208eca801700047d281250965002600085871cb1001e2af8000800b155400040038c3e01b430b400180460014377800111360012000c005001601940058003001a002400280070022044c0138001075233140b88019074648ec32f91ed01c2133c841400b800600340048005000e0044089802700020ea4662817100323a1c00983a3003a3a9c005923b0c02197c8f6802b01c200b405e812a8017001400180070226009c0068cc500263a9c26a908508fe3ac2004c0050006001c00e800d00020ea4004802719890026012825f007600d40218041001213540238c6518de319c05e85d10439002601a803b210500060018007004e044c0008005198e002401d8035193a31b4023811b09aa3472004c003001a044c0088001000e009c663801301e23a1c66f80090c0200ac0bc808b0259002608980471295000e00681870226000c00083971a09000e0898001000a0024005800f01b2061c0018139096e0334353848723a2038c07940118006061a007c00b0012368c0788113000200141f8840d0c8212dc3cd86990e0e415435d80370055002e00481130002032c00583a11a09002e0028641096e1a6482a8003025a0ff435d805f028202140254009800a002404a800b019600c47b28c671fd201e2005c113001600b4150400b9b4600740898009074203c400083f1081a1e64392809500ce050c01c809e8013368c0048113000203c435d809e8013044c00080311eca33c2003c007030600140018114800f160c00281130dde045486a8001024e04248f283a70f2e05a47f48059075201ca002c1870dea00141ca83ff23861bd2002c00500121bd2002c6f5000a003435d80490006001a002c005022607bc35d803f02f2003401381ad19ba01546624007835a044c003802707b6061c8ef80cd00ea0292003c6f5000b36b408986f10dde0bec002800f00a200f40ed9131000e0202002cdad0d76044c3788049007a383c15c82fb07ce00f496e91df19de01dc02b802e80073cbc00880150666002c17d801b000607bc1ed86e10d32013c046802707a23f6c002803e8023002c377800b07b6385c008801500061924199800b05f6006c0f78101003e02f4068807b00ea016c01380d2803f0ccc00183db0db618b464d918109463ac425092d90066027470e8541011a009c01f83d103ba1ce439f873d1b761dac39a85c301a236bc79540118c92005400180211e5e01ec00582fb003607bc199802907a2004405c8383003e199c0c2401f80f6002c1c980510c6a19142c786bb20be395c0a7805d012e159c00f86af1b0e17cc6c24029811a045c014807a80230084005801505f6) (q (ReplayFast.packedGroup 2 0xe00d8003002d006e00f806a802f005c010805280170184005913f0035008600b80690099007e031806f011e31c2005c0610015000e2fa8002803b17c40014001848a000200dce2b000100662b08000802b161c00040138dda0002008c4cd0001003e2d08000801b392c000400b8002392c0048e2b0016) (ReplayFast.packedGroup 1 0x68007002a00440008e59000a002c00140018026000400440038026000a005c019001500260048071001e0112000c01d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29925 : (runProg 6 (evenMask 217) (s29925,get4 s29925 0) p29925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29925 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z776 u77 77),Z4780,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1581 93),Z5511,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2617 113)⟩,⟨⟨Z165,Z4100,Z165,Z165⟩,⟨(R Z1037 u88 88),Z4941,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1842,(R (R Z6822 u24 24) u88 88),Z1842,Z1842⟩,(R u128 Z2877 128)⟩,⟨⟨(R u103 Z336 103),Z4258,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1315,Z5096,Z1315,Z1315⟩,⟨(R u106 Z2170 106),(R (R Z7416 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3325⟩,⟨⟨Z531,Z4495,Z531,Z531⟩,⟨(R u60 Z1428 60),Z5254,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2395 45),(R (R Z7676 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4814,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5577,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2680 u124 124)⟩,⟨⟨Z188,Z4140,Z188,Z188⟩,⟨Z1101,Z4973,Z1101,Z1101⟩,⟨(R u102 Z1966 102),(R (R Z6940 u16 16) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u126 (R u106 Z2978 106) 126)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4322,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,Z5127,Z1353,Z1353⟩,⟨Z2209,(R (R Z7438 u16 16) u80 80),Z2209,Z2209⟩,Z3393⟩,⟨⟨Z559,Z4540,Z559,Z559⟩,⟨(R Z1461 u124 124),Z5330,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u128 Z2478 128),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z4853,Z959,Z959⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,(R u126 Z2775 126)⟩,⟨⟨Z275,Z4172,Z275,Z275⟩,⟨(R Z1145 u88 88),Z5007,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,(R (R Z7115 u24 24) u88 88),Z2030,Z2030⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z455 u77 77),Z4378,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1383,Z5194,Z1383,Z1383⟩,⟨Z2242,(R (R Z7469 u16 16) u80 80),Z2242,Z2242⟩,Z3456⟩,⟨⟨Z595,Z4733,Z595,Z595⟩,⟨(R u93 Z1490 93),Z5378,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2519 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z4911,Z991,Z991⟩,⟨Z1824,Z5775,Z1824,Z1824⟩,(R u103 Z2829 103)⟩,⟨⟨Z294,Z4211,Z294,Z294⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨(R u102 Z2071 102),(R (R Z7298 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨(R u106 Z498 106),Z4447,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1412,Z5222,Z1412,Z1412⟩,⟨(R u106 Z2281 106),(R (R Z7567 u24 24) u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3512⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4755,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5443,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2558 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5521,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2647⟩,⟨⟨Z175,Z4106,Z175,Z175⟩,⟨(R Z1041 u88 88),Z4948,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,Z6841,Z1854,Z1854⟩,(R Z2889 u88 88)⟩,⟨⟨Z343,Z4268,Z343,Z343⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨(R u106 Z2177 106),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3335⟩,⟨⟨Z541,Z4514,Z541,Z541⟩,⟨(R u60 Z1432 60),Z5264,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2412 109),Z7728,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z4821,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5594,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨Z193,Z4146,Z193,Z193⟩,⟨(R Z1117 u24 24),Z4980,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z6975 u24 24) u88 88),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z401 u80 80),Z4328,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1357,Z5134,Z1357,Z1357⟩,⟨Z2214,(R (R Z7445 u16 16) u80 80),Z2214,Z2214⟩,Z3412⟩,⟨⟨Z563,Z4571,Z563,Z563⟩,⟨(R Z1465 u124 124),Z5346,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2507 113),Z3639⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,⟨Z968,Z4863,Z968,Z968⟩,⟨(R u103 Z1797 103),Z5667,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u126 (R u102 Z2780 102) 126)⟩,⟨⟨(R u102 Z282 102),Z4190,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1164,Z5017,Z1164,Z1164⟩,⟨Z2050,(R (R Z7195 u16 16) u80 80),Z2050,Z2050⟩,(R u60 Z3060 60)⟩,⟨⟨Z470,Z4399,Z470,Z470⟩,⟨Z1390,Z5198,Z1390,Z1390⟩,⟨(R u60 Z2250 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3463⟩,⟨⟨Z605,Z4737,Z605,Z605⟩,⟨(R u29 Z1501 29),Z5418,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2526 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,Z4921,Z998,Z998⟩,⟨Z1828,(R (R Z6780 u16 16) u80 80),Z1828,Z1828⟩,Z2841⟩,⟨⟨Z314,Z4230,Z314,Z314⟩,⟨(R u29 Z1261 29),Z5075,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2076,(R (R Z7341 u24 24) u88 88),Z2076,Z2076⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z502,Z4454,Z502,Z502⟩,⟨Z1416,Z5229,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R (R Z7635 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3530⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z4762,(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,(R u49 Z2587 49),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4799,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5536,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2661⟩,⟨⟨Z180,Z4124,Z180,Z180⟩,⟨(R u29 Z1051 29),Z4956,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1862,Z6861,Z1862,Z1862⟩,(R u113 Z2927 113)⟩,⟨⟨Z347,Z4290,Z347,Z347⟩,⟨Z1333,Z5110,Z1333,Z1333⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3351⟩,⟨⟨Z545,Z4530,Z545,Z545⟩,⟨Z1442,Z5298,Z1442,Z1442⟩,⟨Z2435,Z7742,Z2435,Z2435⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3996,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z4832,Z932,Z932⟩,⟨(R Z1735 u38 38),Z5604,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u65 Z221 65),Z4151,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1121 u24 24),Z4987,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2020 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4350,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨Z2222,(R (R Z7453 u16 16) u80 80),Z2222,Z2222⟩,Z3427⟩,⟨⟨Z569,Z4675,Z569,Z569⟩,⟨(R u29 Z1473 29),Z5357,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2511 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4036,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,Z4894,Z980,Z980⟩,⟨(R u103 Z1810 103),Z5698,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u102 Z286 102),Z4196,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1172 u24 24),Z5057,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z7227 u24 24) u88 88),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z486,Z4404,Z486,Z486⟩,⟨Z1395,Z5208,Z1395,Z1395⟩,⟨(R u60 Z2261 60),(R (R Z7506 u24 24) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3495⟩,⟨⟨(R Z613 u80 80),Z4741,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),Z5425,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2532 49),Z3760⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,⟨Z1005,Z4925,Z1005,Z1005⟩,⟨Z1832,(R (R Z6784 u16 16) u80 80),Z1832,Z1832⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z328,Z4235,Z328,Z328⟩,⟨(R u93 Z1287 93),Z5082,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7400 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z506,Z4471,Z506,Z506⟩,⟨(R u60 Z1420 60),Z5236,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),(R (R Z7639 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3538⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4769,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5467,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2602 113),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z4807,Z901,Z901⟩,⟨(R u128 Z1639 128),Z5546,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R Z2676 u124 124)⟩,⟨⟨Z184,Z4132,Z184,Z184⟩,⟨(R u93 Z1082 93),Z4966,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,(R (R Z6933 u16 16) u80 80),Z1866,Z1866⟩,Z2946⟩,⟨⟨Z360,Z4298,Z360,Z360⟩,⟨Z1345,Z5117,Z1345,Z1345⟩,⟨Z2189,(R (R Z7434 u16 16) u80 80),Z2189,Z2189⟩,Z3382⟩,⟨⟨Z551,Z4535,Z551,Z551⟩,⟨Z1450,Z5317,Z1450,Z1450⟩,⟨(R (R Z2459 u16 16) u64 64),Z7797,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z4843,Z941,Z941⟩,⟨(R u102 Z1751 102),Z5638,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u126 Z2771 126)⟩,⟨⟨Z247,Z4167,Z247,Z247⟩,⟨Z1140,Z4997,Z1140,Z1140⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z7107 u24 24) u88 88),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u65 Z440 65),Z4370,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨Z2238,(R (R Z7461 u16 16) u80 80),Z2238,Z2238⟩,Z3451⟩,⟨⟨(R Z590 u16 16),Z4680,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),Z5368,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2515 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4907,Z985,Z985⟩,⟨Z1820,Z5738,Z1820,Z1820⟩,Z2817⟩,⟨⟨Z290,Z4206,Z290,Z290⟩,⟨(R Z1196 u88 88),Z5061,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2065 103),Z7244,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4426,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1408,Z5212,Z1408,Z1408⟩,⟨(R u106 Z2272 106),Z7520,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3505⟩,⟨⟨(R Z617 u80 80),Z4751,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),Z5433,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2552 113),Z3764⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,⟨(R Z1015 u24 24),Z4932,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1836,(R (R Z6791 u16 16) u80 80),Z1836,Z1836⟩,Z2867⟩,⟨⟨Z332,Z4239,Z332,Z332⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3319⟩,⟨⟨Z519,Z4490,Z519,Z519⟩,⟨Z1424,Z5243,Z1424,Z1424⟩,⟨(R u45 Z2383 45),(R (R Z7661 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3563⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4773,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),Z5495,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2612 113),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4784,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2628⟩,⟨⟨Z172,Z4102,Z172,Z172⟩,⟨(R Z1038 u88 88),Z4942,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1843,(R (R Z6823 u24 24) u88 88),Z1843,Z1843⟩,Z2878⟩,⟨⟨Z340,Z4260,Z340,Z340⟩,⟨Z1316,Z5097,Z1316,Z1316⟩,⟨(R u106 Z2171 106),(R (R Z7421 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3327⟩,⟨⟨Z533,Z4496,Z533,Z533⟩,⟨(R u60 Z1429 60),Z5258,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7683 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3983,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,Z4815,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49)⟩,⟨⟨Z189,Z4142,Z189,Z189⟩,⟨Z1102,Z4974,Z1102,Z1102⟩,⟨(R u102 Z1969 102),(R (R Z6941 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 Z2979 126)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4324,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,Z5128,Z1354,Z1354⟩,⟨Z2210,(R (R Z7440 u16 16) u80 80),Z2210,Z2210⟩,Z3395⟩,⟨⟨Z560,Z4567,Z560,Z560⟩,⟨(R Z1462 u124 124),Z5334,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R Z2483 u80 80) u110 110),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z4854,Z960,Z960⟩,⟨(R Z1788 u39 39),Z5658,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u102 Z2776 102)⟩,⟨⟨Z276,Z4174,Z276,Z276⟩,⟨(R Z1147 u88 88),Z5008,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,(R (R Z7116 u24 24) u88 88),Z2047,Z2047⟩,(R u60 Z3054 60)⟩,⟨⟨Z459,Z4379,Z459,Z459⟩,⟨Z1384,Z5195,Z1384,Z1384⟩,⟨Z2247,(R (R Z7470 u16 16) u80 80),Z2247,Z2247⟩,Z3458⟩,⟨⟨Z599,Z4734,Z599,Z599⟩,⟨(R u93 Z1493 93),Z5403,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2521 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z4915,Z992,Z992⟩,⟨Z1825,Z5853,Z1825,Z1825⟩,(R u103 Z2832 103)⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨Z1254,Z5069,Z1254,Z1254⟩,⟨(R u102 Z2072 102),(R (R Z7305 u16 16) u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨Z1413,Z5223,Z1413,Z1413⟩,⟨(R u106 Z2283 106),(R (R Z7572 u24 24) u88 88),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3524⟩,⟨⟨(R Z696 u13 13),Z4756,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1534 93),Z5444,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2578 49),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4793,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,(R u60 Z2648 60)⟩,⟨⟨Z176,Z4108,Z176,Z176⟩,⟨Z1042,Z4952,Z1042,Z1042⟩,⟨Z1858,Z6842,Z1858,Z1858⟩,(R u49 Z2895 49)⟩,⟨⟨(R u103 Z344 103),Z4270,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨(R u106 Z2178 106),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3337⟩,⟨⟨Z542,Z4515,Z542,Z542⟩,⟨(R u60 Z1433 60),Z5271,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7733,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z4826,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5598,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R u1 Z195 1),Z4147,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),Z4981,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R Z7056 u24 24) u88 88),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,(R u126 (R u106 Z2991 106) 126)⟩,⟨⟨(R Z402 u88 88),Z4332,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨Z2215,(R (R Z7446 u16 16) u80 80),Z2215,Z2215⟩,Z3422⟩,⟨⟨Z564,Z4572,Z564,Z564⟩,⟨(R u29 Z1468 29),Z5347,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4031,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z4864,Z969,Z969⟩,⟨Z1799,Z5668,Z1799,Z1799⟩,Z2787⟩,⟨⟨(R u102 Z283 102),Z4191,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7200 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u60 Z3061 60)⟩,⟨⟨Z471,Z4400,Z471,Z471⟩,⟨Z1391,Z5202,Z1391,Z1391⟩,⟨(R u60 Z2252 60),(R (R Z7489 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3464⟩,⟨⟨Z606,Z4738,Z606,Z606⟩,⟨(R u29 Z1502 29),Z5419,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2528 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1829,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1829,Z1829⟩,Z2843⟩,⟨⟨Z317,Z4231,Z317,Z317⟩,⟨Z1278,Z5076,Z1278,Z1278⟩,⟨Z2083,Z7351,Z2083,Z2083⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u106 Z503 106),Z4456,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1417 60),Z5230,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R (R Z7636 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3531⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z4763,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4800,Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5537,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2667⟩,⟨⟨Z181,Z4126,Z181,Z181⟩,⟨Z1065,Z4960,Z1065,Z1065⟩,⟨Z1863,Z6863,Z1863,Z1863⟩,(R u113 Z2928 113)⟩,⟨⟨Z353,Z4292,Z353,Z353⟩,⟨Z1335,Z5111,Z1335,Z1335⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3352⟩,⟨⟨Z546,Z4531,Z546,Z546⟩,⟨Z1444,Z5299,Z1444,Z1444⟩,⟨Z2446,Z7746,Z2446,Z2446⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z4833,Z933,Z933⟩,⟨(R Z1736 u42 42),Z5611,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2764⟩,⟨⟨(R u65 Z226 65),Z4152,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z4991,Z1128,Z1128⟩,⟨(R u103 Z2021 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u1 Z408 1),Z4351,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5151,Z1369,Z1369⟩,⟨Z2230,(R (R Z7454 u16 16) u80 80),Z2230,Z2230⟩,Z3432⟩,⟨⟨Z575,Z4676,Z575,Z575⟩,⟨(R u29 Z1474 29),Z5358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2512 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4050,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,Z4904,Z981,Z981⟩,⟨Z1815,Z5711,Z1815,Z1815⟩,(R u63 Z2802 63)⟩,⟨⟨Z287,Z4198,Z287,Z287⟩,⟨Z1190,Z5058,Z1190,Z1190⟩,⟨(R u103 Z2061 103),(R (R Z7232 u24 24) u88 88),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z488,Z4406,Z488,Z488⟩,⟨Z1396,Z5209,Z1396,Z1396⟩,⟨(R u60 Z2262 60),(R (R Z7508 u24 24) u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3496⟩,⟨⟨(R Z614 u80 80),Z4745,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z5426,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2549 113),Z3761⟩⟩,⟨⟨⟨Z146,Z4076,Z146,Z146⟩,⟨(R Z1010 u24 24),Z4926,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1833,(R (R Z6785 u16 16) u80 80),Z1833,Z1833⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z329,Z4236,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5083,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z512,Z4472,Z512,Z512⟩,⟨Z1421,Z5237,Z1421,Z1421⟩,⟨(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),(R (R Z7641 u24 24) u88 88),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125)⟩,Z3540⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4770,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5468,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2603 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z902,Z4808,Z902,Z902⟩,⟨(R u128 Z1645 128),Z5547,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2677⟩,⟨⟨Z185,Z4134,Z185,Z185⟩,⟨(R u93 Z1083 93),Z4967,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1867,Z1867⟩,(R u60 Z2950 60)⟩,⟨⟨Z366,Z4314,Z366,Z366⟩,⟨Z1347,Z5121,Z1347,Z1347⟩,⟨Z2197,(R (R Z7435 u16 16) u80 80),Z2197,Z2197⟩,Z3385⟩,⟨⟨Z555,Z4536,Z555,Z555⟩,⟨Z1451,Z5321,Z1451,Z1451⟩,⟨(R (R Z2460 u16 16) u64 64),Z7801,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4007,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,Z4844,Z944,Z944⟩,⟨(R u106 Z1753 106),Z5639,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u102 Z2772 102)⟩,⟨⟨Z255,Z4168,Z255,Z255⟩,⟨(R Z1142 u88 88),Z4998,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z7110 u24 24) u88 88),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u65 Z441 65),Z4372,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5179,Z1376,Z1376⟩,⟨Z2239,(R (R Z7462 u16 16) u80 80),Z2239,Z2239⟩,Z3452⟩,⟨⟨(R Z591 u16 16),Z4694,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),Z5369,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2516 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,Z4908,Z986,Z986⟩,⟨Z1821,Z5739,Z1821,Z1821⟩,(R u103 Z2819 103)⟩,⟨⟨(R u102 Z291 102),Z4207,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1197 u88 88),Z5062,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2066 103),Z7246,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u106 Z495 106),Z4427,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,Z5216,Z1409,Z1409⟩,⟨Z2273,Z7546,Z2273,Z2273⟩,Z3506⟩,⟨⟨Z671,Z4752,Z671,Z671⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5437,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2555 113),Z3767⟩⟩,⟨⟨⟨Z161,Z4083,Z161,Z161⟩,⟨Z1029,Z4933,Z1029,Z1029⟩,⟨Z1837,(R (R Z6794 u24 24) u88 88),Z1837,Z1837⟩,(R u128 Z2868 128)⟩,⟨⟨(R u103 Z333 103),Z4240,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1309,Z5090,Z1309,Z1309⟩,⟨(R u106 Z2164 106),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3320⟩,⟨⟨Z522,Z4491,Z522,Z522⟩,⟨Z1425,Z5247,Z1425,Z1425⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7667 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3564⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4774,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5499,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2613 113),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4785,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u60 Z2645 60)⟩,⟨⟨Z173,Z4103,Z173,Z173⟩,⟨Z1039,Z4946,Z1039,Z1039⟩,⟨Z1847,(R (R Z6827 u24 24) u88 88),Z1847,Z1847⟩,(R u128 Z2880 128)⟩,⟨⟨(R u103 Z341 103),Z4262,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,Z5098,Z1321,Z1321⟩,⟨(R u106 Z2172 106),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3328⟩,⟨⟨Z536,Z4498,Z536,Z536⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨(R u109 Z2409 109),Z7712,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3984,Z35,Z35⟩,⟨Z922,Z4816,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2708 113)⟩,⟨⟨Z190,Z4143,Z190,Z190⟩,⟨Z1114,Z4975,Z1114,Z1114⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R Z6947 u24 24) u88 88),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,(R u106 Z2982 106)⟩,⟨⟨Z380,Z4326,Z380,Z380⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨Z2211,(R (R Z7442 u16 16) u80 80),Z2211,Z2211⟩,Z3397⟩,⟨⟨Z561,Z4568,Z561,Z561⟩,⟨(R Z1463 u124 124),Z5335,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2505 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,Z4855,Z962,Z962⟩,⟨Z1789,Z5659,Z1789,Z1789⟩,(R u126 (R u102 Z2777 102) 126)⟩,⟨⟨(R u102 Z277 102),Z4175,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1148,Z5015,Z1148,Z1148⟩,⟨Z2048,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2048,Z2048⟩,(R u60 Z3055 60)⟩,⟨⟨Z460,Z4384,Z460,Z460⟩,⟨Z1385,Z5196,Z1385,Z1385⟩,⟨(R u60 Z2248 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3460⟩,⟨⟨Z600,Z4735,Z600,Z600⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5404,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2524 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4916,Z993,Z993⟩,⟨Z1826,(R (R Z6716 u16 16) u80 80),Z1826,Z1826⟩,(R Z2835 u127 127)⟩,⟨⟨Z305,Z4215,Z305,Z305⟩,⟨(R u29 Z1255 29),Z5073,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,(R (R Z7320 u24 24) u88 88),Z2074,Z2074⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4451,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1414,Z5224,Z1414,Z1414⟩,⟨Z2286,(R (R Z7576 u24 24) u88 88),Z2286,Z2286⟩,Z3527⟩,⟨⟨Z714,Z4757,Z714,Z714⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5448,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2579 49),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4794,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5527,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2651⟩,⟨⟨Z178,Z4122,Z178,Z178⟩,⟨(R u29 Z1044 29),Z4953,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z6856,Z1860,Z1860⟩,(R u49 Z2908 49)⟩,⟨⟨(R u103 Z345 103),Z4274,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,Z5105,Z1329,Z1329⟩,⟨(R u106 Z2182 106),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3339⟩,⟨⟨Z543,Z4516,Z543,Z543⟩,⟨Z1440,Z5272,Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z7735,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z4827,Z930,Z930⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,Z2734⟩,⟨⟨(R u1 Z206 1),Z4148,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1119 u24 24),Z4985,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7068 u16 16) u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2999⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4346,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1359,Z5142,Z1359,Z1359⟩,⟨Z2219,(R (R Z7447 u16 16) u80 80),Z2219,Z2219⟩,Z3424⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨(R u29 Z1469 29),Z5348,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2509 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z4889,Z970,Z970⟩,⟨(R u103 Z1808 103),Z5693,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u63 Z2789 63)⟩,⟨⟨Z284,Z4192,Z284,Z284⟩,⟨(R Z1169 u24 24),Z5043,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z7203 u24 24) u88 88),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u60 Z3062 60)⟩,⟨⟨Z476,Z4402,Z476,Z476⟩,⟨Z1392,Z5203,Z1392,Z1392⟩,⟨(R u60 Z2259 60),(R (R Z7501 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3465⟩,⟨⟨Z611,Z4739,Z611,Z611⟩,⟨(R u29 Z1503 29),Z5420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,Z4923,Z1003,Z1003⟩,⟨Z1830,(R (R Z6782 u16 16) u80 80),Z1830,Z1830⟩,Z2846⟩,⟨⟨(R Z323 u39 39),Z4232,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),Z5077,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2095 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u106 Z504 106),Z4469,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1418,Z5231,Z1418,Z1418⟩,⟨(R u45 Z2299 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3533⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4764,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2590 49),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4802,Z894,Z894⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5538,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2673⟩,⟨⟨Z182,Z4128,Z182,Z182⟩,⟨(R u93 Z1070 93),Z4961,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R (R Z6905 u24 24) u88 88),Z1864,Z1864⟩,(R u113 Z2933 113)⟩,⟨⟨Z354,Z4294,Z354,Z354⟩,⟨Z1336,Z5115,Z1336,Z1336⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3359⟩,⟨⟨Z548,Z4532,Z548,Z548⟩,⟨Z1445,Z5303,Z1445,Z1445⟩,⟨(R Z2457 u16 16),Z7748,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z4834,Z934,Z934⟩,⟨(R (R Z1737 u38 38) u42 42),Z5612,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u126 (R u102 Z2768 102) 126)⟩,⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z4992,Z1131,Z1131⟩,⟨(R u103 Z2023 103),(R (R Z7079 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u1 Z420 1),Z4352,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨Z2236,(R (R Z7455 u16 16) u80 80),Z2236,Z2236⟩,Z3434⟩,⟨⟨Z581,Z4677,Z581,Z581⟩,⟨(R u29 Z1477 29),Z5359,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2513 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4051,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z983,Z4905,Z983,Z983⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,(R u63 Z2805 63)⟩,⟨⟨(R u102 Z288 102),Z4203,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1192,Z5059,Z1192,Z1192⟩,⟨(R u103 Z2062 103),(R (R Z7233 u24 24) u88 88),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u106 Z489 106),Z4408,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1400,Z5210,Z1400,Z1400⟩,⟨(R u106 Z2269 106),Z7516,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3498⟩,⟨⟨Z615,Z4746,Z615,Z615⟩,⟨(R u93 Z1527 93),Z5431,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2550 113),Z3762⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,⟨(R Z1011 u24 24),Z4927,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1834,(R (R Z6786 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u103 Z330 103),Z4237,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z5084,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z517,Z4474,Z517,Z517⟩,⟨(R u60 Z1422 60),Z5241,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),(R (R Z7645 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3559⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4771,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5469,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2604 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3979,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,Z4809,Z906,Z906⟩,⟨(R (R Z1653 u80 80) u88 88),Z5572,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2678 u124 124)⟩,⟨⟨Z186,Z4136,Z186,Z186⟩,⟨Z1091,Z4968,Z1091,Z1091⟩,⟨Z1870,(R (R Z6935 u16 16) u80 80),Z1870,Z1870⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4316,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2198,(R (R Z7436 u16 16) u80 80),Z2198,Z2198⟩,Z3388⟩,⟨⟨Z556,Z4538,Z556,Z556⟩,⟨Z1453,Z5322,Z1453,Z1453⟩,⟨(R (R Z2461 u16 16) u64 64),Z7815,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,Z4845,Z945,Z945⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5643,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2773⟩,⟨⟨Z261,Z4170,Z261,Z261⟩,⟨(R Z1143 u88 88),Z5002,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7111 u24 24) u88 88),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z446 65),Z4373,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5183,Z1380,Z1380⟩,⟨Z2240,(R (R Z7464 u16 16) u80 80),Z2240,Z2240⟩,Z3454⟩,⟨⟨Z593,Z4695,Z593,Z593⟩,⟨(R u93 Z1486 93),Z5376,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2517 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z4909,Z988,Z988⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,Z2820⟩,⟨⟨(R u102 Z292 102),Z4208,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1198 u88 88),Z5063,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z2068 102),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨Z496,Z4428,Z496,Z496⟩,⟨Z1410,Z5217,Z1410,Z1410⟩,⟨Z2275,Z7550,Z2275,Z2275⟩,Z3508⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4753,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2556 113),Z3771⟩⟩,⟨⟨⟨Z163,Z4084,Z163,Z163⟩,⟨Z1035,Z4937,Z1035,Z1035⟩,⟨Z1838,(R (R Z6806 u24 24) u88 88),Z1838,Z1838⟩,(R u128 Z2871 128)⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨Z1310,Z5091,Z1310,Z1310⟩,⟨(R u106 Z2165 106),(R (R Z7412 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3321⟩,⟨⟨Z524,Z4492,Z524,Z524⟩,⟨(R u60 Z1426 60),Z5252,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2386 45),(R (R Z7671 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4778,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5509,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2614 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4786,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5517,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 Z2646 60)⟩,⟨⟨Z174,Z4104,Z174,Z174⟩,⟨(R Z1040 u88 88),Z4947,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1852,Z6840,Z1852,Z1852⟩,(R u128 Z2883 128)⟩,⟨⟨(R u103 Z342 103),Z4266,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,Z5102,Z1323,Z1323⟩,⟨(R u106 Z2176 106),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3333⟩,⟨⟨Z539,Z4500,Z539,Z539⟩,⟨(R u60 Z1431 60),Z5263,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7716,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z4820,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2714 113)⟩,⟨⟨Z192,Z4144,Z192,Z192⟩,⟨(R Z1116 u24 24),Z4979,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z6971 u24 24) u88 88),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,(R u126 (R u106 Z2989 106) 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4327,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z5133,Z1356,Z1356⟩,⟨Z2212,(R (R Z7444 u16 16) u80 80),Z2212,Z2212⟩,Z3399⟩,⟨⟨Z562,Z4570,Z562,Z562⟩,⟨(R Z1464 u124 124),Z5341,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2506 113),Z3633⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,⟨Z967,Z4862,Z967,Z967⟩,⟨(R u103 Z1796 103),Z5666,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u126 Z2778 126)⟩,⟨⟨Z281,Z4176,Z281,Z281⟩,⟨Z1161,Z5016,Z1161,Z1161⟩,⟨Z2049,(R (R Z7191 u16 16) u80 80),Z2049,Z2049⟩,(R u60 Z3056 60)⟩,⟨⟨Z465,Z4398,Z465,Z465⟩,⟨Z1388,Z5197,Z1388,Z1388⟩,⟨Z2249,(R (R Z7481 u16 16) u80 80),Z2249,Z2249⟩,Z3462⟩,⟨⟨Z601,Z4736,Z601,Z601⟩,⟨Z1500,Z5408,Z1500,Z1500⟩,(R u49 Z2525 49),Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4067,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,Z4917,Z997,Z997⟩,⟨Z1827,(R (R Z6779 u16 16) u80 80),Z1827,Z1827⟩,Z2840⟩,⟨⟨Z308,Z4216,Z308,Z308⟩,⟨(R u29 Z1260 29),Z5074,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2075,(R (R Z7332 u24 24) u88 88),Z2075,Z2075⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4452,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1415,Z5225,Z1415,Z1415⟩,⟨(R Z2293 u124 124),Z7610,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3528⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z4758,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5449,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2586 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4795,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5532,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2660⟩,⟨⟨Z179,Z4123,Z179,Z179⟩,⟨(R u29 Z1050 29),Z4955,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1861,Z6857,Z1861,Z1861⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z346 103),Z4276,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3341⟩,⟨⟨Z544,Z4529,Z544,Z544⟩,⟨Z1441,Z5273,Z1441,Z1441⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7741,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z4828,Z931,Z931⟩,⟨(R (R Z1733 u38 38) u42 42),Z5603,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨(R Z218 u13 13),Z4150,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1120,Z4986,Z1120,Z1120⟩,⟨(R u103 Z2011 103),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4348,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨Z2221,(R (R Z7451 u16 16) u80 80),Z2221,Z2221⟩,Z3425⟩,⟨⟨Z568,Z4674,Z568,Z568⟩,⟨(R u29 Z1470 29),Z5353,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2510 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z4890,Z979,Z979⟩,⟨(R u103 Z1809 103),Z5694,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u63 Z2792 63)⟩,⟨⟨Z285,Z4194,Z285,Z285⟩,⟨(R Z1170 u24 24),Z5047,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z7220,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z483 u42 42),Z4403,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1393,Z5204,Z1393,Z1393⟩,⟨Z2260,(R (R Z7505 u24 24) u88 88),Z2260,Z2260⟩,Z3467⟩,⟨⟨(R Z612 u80 80),Z4740,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z5421,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2531 49),Z3759⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,⟨Z1004,Z4924,Z1004,Z1004⟩,⟨Z1831,(R (R Z6783 u16 16) u80 80),Z1831,Z1831⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z325 u39 39),Z4234,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1286 93),Z5078,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R u106 Z505 106),Z4470,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1419,Z5235,Z1419,Z1419⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7638 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3536⟩,⟨⟨Z724,Z4768,Z724,Z724⟩,⟨(R u29 Z1556 29),Z5460,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2591 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z4803,Z900,Z900⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5545,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2675 u124 124)⟩,⟨⟨Z183,Z4130,Z183,Z183⟩,⟨(R u93 Z1077 93),Z4962,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,(R (R Z6932 u16 16) u80 80),Z1865,Z1865⟩,(R Z2942 u125 125)⟩,⟨⟨Z357,Z4296,Z357,Z357⟩,⟨Z1342,Z5116,Z1342,Z1342⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3361⟩,⟨⟨Z550,Z4534,Z550,Z550⟩,⟨Z1447,Z5314,Z1447,Z1447⟩,⟨(R (R Z2458 u16 16) u64 64),Z7774,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4838,Z936,Z936⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5613,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u126 Z2769 126)⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z4166,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1139,Z4996,Z1139,Z1139⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z7095 u24 24) u88 88),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,Z5153,Z1374,Z1374⟩,⟨Z2237,(R (R Z7459 u16 16) u80 80),Z2237,Z2237⟩,Z3437⟩,⟨⟨(R Z588 u16 16),Z4679,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5367,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2514 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4052,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,Z4906,Z984,Z984⟩,⟨Z1819,Z5713,Z1819,Z1819⟩,(R u103 Z2816 103)⟩,⟨⟨(R u102 Z289 102),Z4204,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1195 u88 88),Z5060,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2063 103),(R (R Z7234 u24 24) u88 88),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨Z1407,Z5211,Z1407,Z1407⟩,⟨(R u106 Z2270 106),Z7518,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3501⟩,⟨⟨(R Z616 u80 80),Z4747,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2551 113),Z3763⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,⟨(R Z1014 u24 24),Z4931,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1835,(R (R Z6787 u16 16) u80 80),Z1835,Z1835⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z331,Z4238,Z331,Z331⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317⟩,⟨⟨Z518,Z4476,Z518,Z518⟩,⟨(R u60 Z1423 60),Z5242,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2382,(R (R Z7660 u24 24) u88 88),Z2382,Z2382⟩,Z3560⟩,⟨⟨(R Z750 u13 13),Z4772,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5494,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2605 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z4813,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5573,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2679 u124 124)⟩,⟨⟨Z187,Z4138,Z187,Z187⟩,⟨Z1095,Z4969,Z1095,Z1095⟩,⟨(R u102 Z1963 102),(R (R Z6936 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z2971 u42 42) u62 62)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4318,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1349,Z5123,Z1349,Z1349⟩,⟨Z2199,(R (R Z7437 u16 16) u80 80),Z2199,Z2199⟩,Z3392⟩,⟨⟨Z557,Z4539,Z557,Z557⟩,⟨Z1456,Z5323,Z1456,Z1456⟩,(R u128 Z2469 128),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z4849,Z958,Z958⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5653,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u126 (R u102 Z2774 102) 126)⟩,⟨⟨Z264,Z4171,Z264,Z264⟩,⟨(R Z1144 u88 88),Z5006,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7112 u24 24) u88 88),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5193,Z1382,Z1382⟩,⟨Z2241,(R (R Z7468 u16 16) u80 80),Z2241,Z2241⟩,Z3455⟩,⟨⟨Z594,Z4696,Z594,Z594⟩,⟨(R u93 Z1489 93),Z5377,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2518 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4910,Z989,Z989⟩,⟨Z1823,Z5774,Z1823,Z1823⟩,(R u103 Z2823 103)⟩,⟨⟨(R u102 Z293 102),Z4210,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1199 u88 88),Z5067,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z2069 102),(R (R Z7296 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z497,Z4446,Z497,Z497⟩,⟨Z1411,Z5218,Z1411,Z1411⟩,⟨(R u106 Z2279 106),Z7555,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3510⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4754,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),Z5439,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2557 113),Z3774⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,⟨(R Z1036 u88 88),Z4939,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1840,(R (R Z6818 u24 24) u88 88),Z1840,Z1840⟩,(R u128 Z2874 128)⟩,⟨⟨(R u103 Z335 103),Z4256,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1311,Z5092,Z1311,Z1311⟩,⟨(R u106 Z2166 106),(R (R Z7415 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3323⟩,⟨⟨Z525,Z4494,Z525,Z525⟩,⟨Z1427,Z5253,Z1427,Z1427⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7674 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3572⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4779,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2616 113),Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29925 ok29925)
