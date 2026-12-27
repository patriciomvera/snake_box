import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s24009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 139649654702126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 8781388846397831544844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9372026984762366017710)) (node (node (lf 9740205138888510980100) (lf 13423108168) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 1135023662652096576) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 8560036930209727168534) (lf 65426780905495) (lf 65426780905495)) (lf 140204310421687)) (node (node (lf 14161191059) (lf 954858784151683088) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 1130534357481406472) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 8707755023276515573828) (lf 6376054815) (lf 6376054815)) (lf 3187075)) (node (node (lf 12819095695) (lf 131951999451166) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 1130538759554515012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3473723))) (node (node (node (lf 1335435) (lf 819744752982736926) (lf 1335435) (lf 1335435)) (node (lf 15906218149) (lf 1008905279020466228) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 9076861010750892507148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974511)) (node (node (lf 13624254603) (lf 14227767363) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 131955086458956) (lf 31339772698647) (lf 31339772698647)) (node (lf 794711) (lf 9003074039953478221846) (lf 794711) (lf 794711)) (lf 7986815033)) (node (node (lf 117110136283269) (lf 139646432968720) (lf 117110136283269) (lf 117110136283269)) (node (lf 138551150149804) (lf 1130494775867523092) (lf 138551150149804) (lf 138551150149804)) (node (lf 827427) (lf 8781695123058330501190) (lf 827427) (lf 827427)) (lf 3326217)) (node (node (lf 12148121765) (lf 98967589650476) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 1071986464089030764) (lf 44535120453701) (lf 44535120453701)) (lf 15638257865) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1008913530458210348) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1008906378532094006) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 132506252353737) (lf 9076545759876487626766) (lf 132506252353737) (lf 132506252353737)) (lf 16577880275)) (node (node (lf 112159649513604) (lf 963886881576763476) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 7674674288259443916838) (lf 2056413) (lf 2056413)) (lf 14020088513050675216444)) (node (node (lf 12282159239) (lf 1144052852273938448) (lf 12282159239) (lf 12282159239)) (node (lf 17114325167) (lf 1130531060825522212) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 9076870070726705397868) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 100617059360903) (lf 7822338316140471222316) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047094345) (lf 7305586267904576503816) (lf 7047094345) (lf 7047094345)) (lf 68726792478765) (lf 3162467))) (node (node (node (lf 2617434119) (lf 1080962877555081268) (lf 2617434119) (lf 2617434119)) (node (lf 3691405331) (lf 9298167919530025418806) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 9076734911060837531662) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461493)) (node (node (lf 95668115988614) (lf 86865713807376) (lf 95668115988614) (lf 95668115988614)) (node (lf 516139) (lf 698136016694919176) (lf 516139) (lf 516139)) (node (lf 761941) (lf 8560181064089500958776) (lf 761941) (lf 761941)) (lf 17114783967)) (node (node (lf 1220745) (lf 7896026205547059920926) (lf 1220745) (lf 1220745)) (node (lf 1728707) (lf 1130538757541249062) (lf 1728707) (lf 1728707)) (lf 16443613413) (lf 3162411)) (node (node (lf 1908921) (lf 100067235512366) (lf 1908921) (lf 1908921)) (node (lf 1663051) (lf 8781587002582412951560) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116) (lf 3277175)))) (node (node (node (node (lf 286727) (lf 286736) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 9298167915131978907694) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 9002839847275296391180) (lf 130305886871693) (lf 130305886871693)) (lf 1974385)) (node (node (lf 1188989885118226436) (lf 1008916278633300040) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702322573477) (lf 116561655005256) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 9076545764274534137878) (lf 135804653068487) (lf 135804653068487)) (lf 140204310192311)) (node (node (lf 1220629) (lf 12080021520) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 1130504670935449612) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 8781587035567761784900) (lf 17114587351) (lf 17114587351)) (lf 3260675)) (node (node (lf 303139) (lf 9371909846634584522782) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 1130531063107223622) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040911047) (lf 3408193))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 7896107282434980642868) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 6789077437138304417806) (lf 44535388905489) (lf 44535388905489)) (lf 16175177937)) (node (node (lf 7453250302387237781643) (lf 14362894422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 9298113888429124780108) (lf 65424633159703) (lf 65424633159703)) (node (lf 696393) (lf 7674674287159932289060) (lf 696393) (lf 696393)) (lf 958521)) (node (node (lf 47830836371475) (lf 13690830864) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592287) (lf 1130538756333289492) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 8707908152260916215888) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 8412526040113556504708) (lf 7896026213243641315372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 1130538762238869612) (lf 5436416071) (lf 5436416071)) (lf 1080992019110461640) (lf 3539277))) (node (node (node (lf 11074183301) (lf 918829992434565166) (lf 11074183301) (lf 11074183301)) (node (lf 16040452239) (lf 112162400469046) (lf 16040452239) (lf 16040452239)) (node (lf 131956429430984) (lf 8560117990604973473806) (lf 131956429430984) (lf 131956429430984)) (lf 2007157)) (node (node (lf 25840603766799) (lf 1080980471888609364) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 7674737338654227218470) (lf 2056415) (lf 2056415)) (lf 16980549853)) (node (node (lf 118208171532435) (lf 9297933719155262193694) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 1130537657895387172) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852597349) (lf 3490079)) (node (node (lf 11208532105) (lf 116559775957036) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 7674593206973476683784) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005) (lf 3211625))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 954873077803057216) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 6124994653782087483412) (lf 121510330671253) (lf 121510330671253)) (lf 1135041812513849524)) (node (node (lf 44531361898505) (lf 1134993975837704208) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548467) (lf 1130494775062216712) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 9002947957855609290808) (lf 15101305045) (lf 15101305045)) (lf 9408965512754617893054)) (node (node (lf 1302683) (lf 954849988058808350) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 1062950677531951160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3391789)) (node (node (lf 3154485291) (lf 1144009971319963694) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 9076861008551869251592) (lf 15772246155) (lf 15772246155)) (lf 9298240007367613317292) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 116561319460880) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 7527091336166825705524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960662733) (lf 7674737324360576057356) (lf 130306960662733) (lf 130306960662733)) (lf 62129722695761)) (node (node (lf 1122437) (lf 954875284275494988) (lf 1122437) (lf 1122437)) (node (lf 6936804533563976614036) (lf 138551887888456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 9076626829067826954262) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1144050111280234678)) (node (node (lf 5704687637) (lf 100059853537296) (lf 5704687637) (lf 5704687637)) (node (lf 499765) (lf 1062934733606715404) (lf 499765) (lf 499765)) (node (lf 1585320401457348688) (lf 9003056050843736145988) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251)) (node (node (lf 1351843) (lf 9372026940224896368670) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 1130531063778312272) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959) (lf 3522881))) (node (node (node (lf 4630585349) (lf 783720904101576748) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 117659824472116) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 8559964868217642598414) (lf 62128917192777) (lf 62128917192777)) (lf 16175145169)) (node (node (lf 3020038157) (lf 16107462768) (lf 3020038157) (lf 3020038157)) (node (lf 135802102669491) (lf 117661971955796) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 8707800041680603316260) (lf 761931) (lf 761931)) (lf 1024123)) (node (node (lf 10256777044238822162438) (lf 14227767312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341879) (lf 1130504671606538262) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 9003074071839315427408) (lf 1925351) (lf 1925351)) (lf 3195157)) (node (node (lf 56628003266567) (lf 11543248940) (lf 56628003266567) (lf 56628003266567)) (node (lf 4899528713) (lf 8707493781512778776584) (lf 4899528713) (lf 4899528713)) (lf 16040960235) (lf 3391835))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 116560447045686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 8560172033800502018062) (lf 16309215443) (lf 16309215443)) (lf 8389566517)) (node (node (lf 9961376916589078724614) (lf 1144031966183538774) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362543157) (lf 8855446078252865290324) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 8707800042780114944038) (lf 1728667) (lf 1728667)) (lf 16980353213)) (node (node (lf 118209782210711) (lf 8264925058224903012382) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223011896) (lf 891803996086911014) (lf 175926223011896) (lf 175926223011896)) (lf 7315693605) (lf 3260709)) (node (node (lf 1908903) (lf 138550008840236) (lf 1908903) (lf 1908903)) (node (lf 128106595147913) (lf 7674728314962298044424) (lf 128106595147913) (lf 128106595147913)) (lf 130307900154029) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1144014371850010678) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 954875276826345536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 9076734914359372414996) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7986896951)) (node (node (lf 1225023080250851336) (lf 900814488306286608) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1564851) (lf 891797947497889800) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 9003056044246666379320) (lf 16980353237) (lf 16980353237)) (lf 16980517089)) (node (node (lf 6241296397) (lf 109961766567966) (lf 6241296397) (lf 6241296397)) (node (lf 125908377215173) (lf 1130538758749208632) (lf 125908377215173) (lf 125908377215173)) (lf 7047274567) (lf 3408175)) (node (node (lf 7181033515) (lf 112161863598126) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 9076437672385918910476) (lf 59928820162629) (lf 59928820162629)) (lf 69826572574767) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 131952334995472) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 9371765743541136310324) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9002947933666353479692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175194345)) (node (node (lf 1006739467) (lf 1008918473160097859) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 9372081006510169096264) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 9076689879462610255894) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7986913385)) (node (node (lf 117110136283283) (lf 112155286831120) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024061) (lf 1130504671069667342) (lf 1024061) (lf 1024061)) (node (lf 1843421) (lf 8707800060372300988486) (lf 1843421) (lf 1843421)) (lf 3178761)) (node (node (lf 1351717) (lf 9297942734051098345516) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1130533264412213352) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584161865) (lf 3293509))) (node (node (node (lf 2483200005) (lf 918828892922937388) (lf 2483200005) (lf 2483200005)) (node (lf 11142112669538808283150) (lf 139650057355316) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12396716473473078755400) (lf 7231871352502177021966) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7718199347)) (node (node (lf 81000834017446539126980612) (lf 16912449603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322663) (lf 139652204838996) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844770111562) (lf 9003056033251550101540) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2056435)) (node (node (lf 14429642899) (lf 16912449552) (lf 14429642899) (lf 14429642899)) (node (lf 12819292335) (lf 1130494776941264932) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 9076861061328427384936) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 10847144912192639614982) (lf 109962706092076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 7674485120582419595272) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187) (lf 3408225))) (node (node (node (lf 4764803079) (lf 963869287243235380) (lf 4764803079) (lf 4764803079)) (node (lf 1974445) (lf 138550679928886) (lf 1974445) (lf 1974445)) (node (lf 1744981) (lf 8560226076996030562318) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 774706000279355408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515701) (lf 9372081019704308629600) (lf 1515701) (lf 1515701)) (node (lf 6510321741) (lf 7305793459875714990136) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529086)) (node (node (lf 10134659209) (lf 98966650126366) (lf 10134659209) (lf 10134659209)) (node (lf 680003) (lf 1062940781927301158) (lf 680003) (lf 680003)) (lf 15906709733) (lf 3227943)) (node (node (lf 1351817) (lf 9298167914032467279916) (lf 1351817) (lf 1351817)) (node (lf 936859236700815496) (lf 8560181037701221892104) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 13356032135) (lf 1597504) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 15033172032) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 6789149499130388987926) (lf 1761367) (lf 1761367)) (lf 69826975260727)) (node (node (lf 3422724115) (lf 1144008871808172048) (lf 3422724115) (lf 3422724115)) (node (lf 1466539) (lf 1044920334828765192) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 9003083065844430651448) (lf 6510338135) (lf 6510338135)) (lf 139654890127584)) (node (node (lf 1302559) (lf 9298077834343338311710) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1130517868833275972) (lf 125907840311429) (lf 125907840311429)) (lf 7986798663) (lf 3359031)) (node (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 9076464693983683182604) (lf 59928551661581) (lf 59928551661581)) (lf 140203907735727) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 89620801110032) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8265096203806836424750) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7674593209172499939340) (lf 114912724082885) (lf 114912724082885)) (lf 1080995317913796782)) (node (node (lf 9740205138888510980100) (lf 13422362691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593337380) (lf 1080987063388209216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 8707610882799672016918) (lf 135804116164807) (lf 135804116164807)) (lf 135805995245751)) (node (node (lf 14161207443) (lf 1135002771930857488) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 1130538755527983112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 9002902928456405270596) (lf 8523603999) (lf 8523603999)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 138549069316126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 936857584546742342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3522875))) (node (node (node (lf 1597579) (lf 918841536971112478) (lf 1597579) (lf 1597579)) (node (lf 12684992653) (lf 1135006070465888308) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 9003083041655174840332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194321)) (node (node (lf 11476787339) (lf 14228676692) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 138552156323916) (lf 65424767508519) (lf 65424767508519)) (node (lf 712777) (lf 9076861016248450646038) (lf 712777) (lf 712777)) (lf 974905)) (node (node (lf 954862087049461892) (lf 918844280247222288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 1130504671472320532) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 9003056051943247773766) (lf 843843) (lf 843843)) (lf 3178765)) (node (node (lf 12148056197) (lf 8264952087519248678956) (lf 12148056197) (lf 12148056197)) (node (lf 4899528773) (lf 1099008061853302892) (lf 4899528773) (lf 4899528773)) (lf 16175145189) (lf 3342663))) (node (node (node (lf 10000375941) (lf 1080958479508570156) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 1144014369366474806) (lf 11745452175) (lf 11745452175)) (node (lf 123159329734856) (lf 7231952417295469838350) (lf 123159329734856) (lf 123159329734856)) (lf 16577880243)) (node (node (lf 112161729912970) (lf 1008922871206674467) (lf 112161729912970) (lf 112161729912970)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 7305793449980110340134) (lf 1810587) (lf 1810587)) (lf 14020088513050138345532)) (node (node (lf 14429642887) (lf 7527046288075924013086) (lf 14429642887) (lf 14429642887)) (node (lf 17114325151) (lf 1062939682415673380) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 9076897092324469669996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 127005875364007) (lf 7896125292435443646508) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416009) (lf 7674584199774221926408) (lf 5436416009) (lf 5436416009)) (lf 68727060930637) (lf 3195235))) (node (node (node (lf 4764917767) (lf 1135006073083625524) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 9371954895824997842998) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 9076842997451894620174) (lf 134704470319301) (lf 134704470319301)) (lf 139104664330421)) (node (node (lf 783713206178758790) (lf 918821190502694928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 417835) (lf 1130481580922486792) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 8560226100085774745656) (lf 8389369933) (lf 8389369933)) (lf 17114783935)) (node (node (lf 1515669) (lf 9297978755151535980574) (lf 1515669) (lf 1515669)) (node (lf 1613893) (lf 1130511270958104632) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3309867)) (node (node (lf 1908873) (lf 7896026214343152943150) (lf 1908873) (lf 1908873)) (node (lf 12175328511995280900106) (lf 9002947931467330224136) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 9298240007368016167084) (lf 3424633)))) (node (node (node (node (lf 548871) (lf 1335312) (lf 548871) (lf 548871)) (node (lf 11068316684945203691532) (lf 9371954891426951331886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510062301381) (lf 7305793435686459179020) (lf 121510062301381) (lf 121510062301381)) (lf 62129856946281)) (node (node (lf 1122439) (lf 13691543628) (lf 1122439) (lf 1122439)) (node (lf 134702591025301) (lf 117661166649416) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 7305739397988488773654) (lf 122609976533143) (lf 122609976533143)) (lf 135805189939383)) (node (node (lf 3556941843) (lf 954862082686615568) (lf 3556941843) (lf 3556941843)) (node (lf 532541) (lf 936833944040112140) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 9002947964452679057476) (lf 14967038111) (lf 14967038111)) (lf 3293443)) (node (node (lf 319523) (lf 9298167906335885885470) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 1062958374113345606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911015) (lf 3440961))) (node (node (node (lf 872488965) (lf 954852741804097566) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 112162266251316) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 7231799294908138962958) (lf 62128917192781) (lf 62128917192781)) (lf 1974509)) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 8265105227498765598796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794697) (lf 7674728330355460833316) (lf 794697) (lf 794697)) (lf 860217)) (node (node (lf 47830836371463) (lf 954875276826345488) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523358271) (lf 747682760361295894) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 8781695128555888640080) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1130538762775740532) (lf 57729796874311) (lf 57729796874311)) (lf 7449976939) (lf 3244369))) (node (node (node (lf 13221666949) (lf 11678277678) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 7822338321638029361206) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 9002839848374808018958) (lf 14430150867) (lf 14430150867)) (lf 8389566579)) (node (node (lf 25840603750411) (lf 1135023665269669972) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558581) (lf 139654083887216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 8560181054193896308774) (lf 1826971) (lf 1826971)) (lf 16980549821)) (node (node (lf 118209782145171) (lf 9371720695450234617886) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 1130538757407031332) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258181) (lf 3178789)) (node (node (lf 15637733541) (lf 117659287601196) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 7231952413996934955016) (lf 128106595147973) (lf 128106595147973)) (lf 110016382146554406048989228) (lf 3228009))) (node (node (node (lf 11208302727) (lf 963870386754863158) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 963880277192015936) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 7674584206371291693076) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 44531361882121) (lf 1144001175226662928) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548459) (lf 1130504670667014152) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 9076734934150581715000) (lf 15101305037) (lf 15101305037)) (lf 17114833137)) (node (node (lf 1269907) (lf 1134993975837982750) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 1130533261190987832) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 3457325)) (node (node (lf 3020251147) (lf 109962840309806) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 9076897037348888281096) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1957999) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 117660831105040) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (node (lf 130306960629957) (lf 8560181039900245147660) (lf 130306960629957) (lf 130306960629957)) (lf 1657386792662138960)) (node (node (lf 13490004101) (lf 963882483530252364) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 139651399532616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 7674737329858134196246) (lf 999917328870719638) (lf 999917328870719638)) (lf 1112522164304265398)) (node (node (lf 10182981059645083369476) (lf 12214255632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107765) (lf 1130538755796418572) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 9003074065242245660740) (lf 15101321425) (lf 15101321425)) (lf 3482023)) (node (node (lf 1368227) (lf 9372080983420424912926) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 1062963871671484496) (lf 127008023044231) (lf 127008023044231)) (lf 9076870068535266164902) (lf 3547567))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810471) (lf 123157382692916) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 7674584203072756809742) (lf 53331750363153) (lf 53331750363153)) (lf 1974481)) (node (node (lf 5167521805) (lf 16107044931) (lf 5167521805) (lf 5167521805)) (node (lf 135802102669479) (lf 123159530176596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 8781587017975575740452) (lf 1007709) (lf 1007709)) (lf 1040507)) (node (node (lf 10256777044239291965446) (lf 14362001424) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228243487) (lf 1130531059885998102) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 9076861048134287851600) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 10846928735012479320070) (lf 1008900880973955116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 8781280757807751200776) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091) (lf 3539291))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 1433773) (lf 117659958689846) (lf 1433773) (lf 1433773)) (node (lf 14430134419) (lf 7674737325460087685134) (lf 14430134419) (lf 14430134419)) (lf 7852433461)) (node (node (lf 9961448974183116652550) (lf 1080987066810892384) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416639157) (lf 9371954912317672259668) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 9002947947960004640806) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700)) (node (node (lf 118209782145159) (lf 9297942726354516951070) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 1130512369261789222) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3309861)) (node (node (lf 15637880999) (lf 139649520484396) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035269) (lf 8560172030501967134728) (lf 128107132035269) (lf 128107132035269)) (lf 139104396091597) (lf 3342701))) (node (node (node (lf 13355835527) (lf 112161125400640) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 1144026463994478656) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 9076861015148939018260) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523800663)) (node (node (lf 1225023080250834952) (lf 918828887084204048) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564843) (lf 1130512367248523272) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 9076843020541638803512) (lf 16980353229) (lf 16980353229)) (lf 139654890127584)) (node (node (lf 156134677839884) (lf 9298059819944828796958) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111478853765) (lf 891820488761327684) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 3277107)) (node (node (lf 90068884478223274941366282) (lf 7896125293534955274286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 7231790286609372577804) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324271) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 139648916504592) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 900818886352961588) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9076734909961325903884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074449)) (node (node (lf 2885787659) (lf 1008918479804039244) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 116561923440716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 8560226081394077073430) (lf 6510272597) (lf 6510272597)) (lf 974965)) (node (node (lf 12147925125) (lf 524304) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 936833944174329870) (lf 12685058221) (lf 12685058221)) (node (lf 1843409) (lf 8781587036667273412678) (lf 1843409) (lf 1843409)) (lf 3211529)) (node (node (lf 10773132750418740527108) (lf 9371729710346070769708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 1130534363923857512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282160193960349040712) (lf 3342661))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 8855446060660679245876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709085556937) (lf 7305658328797149446158) (lf 123709085556937) (lf 123709085556937)) (lf 16577896691)) (node (node (lf 112711552835723) (lf 16913031292) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 9076861023945032040484) (lf 1827037) (lf 1827037)) (lf 2056427)) (node (node (lf 10671546503) (lf 17046683664) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 1130512369127571492) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 9003083092232709718120) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 12282355879) (lf 8265042159511796252716) (lf 12282355879) (lf 12282355879)) (node (lf 7047028805) (lf 9002650693891923230728) (lf 7047028805) (lf 7047028805)) (lf 9224444023324234301610) (lf 3490145))) (node (node (node (lf 1543626759) (lf 963877534721294388) (lf 1543626759) (lf 1543626759)) (node (lf 16107552940) (lf 139650191573046) (lf 16107552940) (lf 16107552940)) (node (lf 7852433477) (lf 8707800029585975410702) (lf 7852433477) (lf 7852433477)) (lf 139104664576181)) (node (node (lf 86871016292486) (lf 783713199668314128) (lf 86871016292486) (lf 86871016292486)) (node (lf 516157) (lf 129752774959212) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 7674728341350577111096) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902398014)) (node (node (lf 12416376981) (lf 9371756724247253647390) (lf 12416376981) (lf 12416376981)) (node (lf 1614019) (lf 1130533259983028262) (lf 1614019) (lf 1614019)) (lf 16443580645) (lf 3260711)) (node (node (lf 1908901) (lf 9371954890327439704108) (lf 1908901) (lf 1908901)) (node (lf 1044945627757707400) (lf 9002902895471056437256) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127590573) (lf 3457393))) (node (node (node (lf 1122313) (lf 131952334995520) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 16107044928) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667591) (lf 7231871356900223533078) (lf 7986667591) (lf 7986667591)) (lf 69826975031351)) (node (node (lf 5570207763) (lf 810743593928343568) (lf 5570207763) (lf 5570207763)) (node (lf 1466523) (lf 1130531058946473992) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 9076897063737167347768) (lf 8523620447) (lf 8523620447)) (lf 17047617760)) (node (node (lf 1288081174635470870) (lf 9371864810638310735902) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 125908377182341) (lf 1044942876092203076) (lf 125908377182341) (lf 125908377182341)) (lf 7986798631) (lf 3424567)) (node (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 7674521151578461880332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773485231) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 98966985670672) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 8855401021365870575662) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 7674674273965792755724) (lf 130305886871749) (lf 130305886871749)) (lf 1144046262788374702)) (node (node (lf 1188989884648439812) (lf 13423370312) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337364) (lf 1144037459110920256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 8781397859094644441110) (lf 118211661586583) (lf 118211661586583)) (lf 140204310323415)) (node (node (lf 14161436819) (lf 98960341893136) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 698136016963354636) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 8560226106682844512324) (lf 15101321431) (lf 15101321431)) (lf 3219847)) (node (node (lf 1843359) (lf 139648580960286) (lf 1843359) (lf 1843359)) (node (lf 8412670172895966150788) (lf 1130517868967493702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3350935))) (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 1144013269854847028) (lf 15906349229) (lf 15906349229)) (node (lf 1712209) (lf 8559955861018387841038) (lf 1712209) (lf 1712209)) (lf 16175177961)) (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 139651667968076) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510256201) (lf 9076897045045469675542) (lf 6510256201) (lf 6510256201)) (lf 958569)) (node (node (lf 1237015) (lf 13422362640) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 1130531059751780372) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 9076861042636729712710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195149)) (node (node (lf 15369412773) (lf 9297969755648862617644) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 1108015261108060268) (lf 57729259987013) (lf 57729259987013)) (lf 15638241481) (lf 3244363))) (node (node (node (lf 11074117765) (lf 1144008874291871788) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 109963377180726) (lf 11745419407) (lf 11745419407)) (node (lf 131955422757064) (lf 7305739393590442262542) (lf 131955422757064) (lf 131955422757064)) (lf 16309182643)) (node (node (lf 112161729912964) (lf 1008922871206674499) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651826838) (lf 138553498501216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 7674728331454972461094) (lf 1827027) (lf 1827027)) (lf 114852565098911132447113276)) (node (node (lf 14429905047) (lf 94568603549726) (lf 14429905047) (lf 14429905047)) (node (lf 1144019320927797406) (lf 1130533259848810532) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1876069) (lf 3359007)) (node (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9002749773083725561864) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930605) (lf 3309923))) (node (node (node (lf 4765048839) (lf 1144013272338382900) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 918844280247222336) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 9076861011850404134926) (lf 117112149942421) (lf 117112149942421)) (lf 1135041812513980628)) (node (node (lf 9346855575561) (lf 10603446288) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751533025017898) (lf 1130485978969063432) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761933) (lf 8707800052675719594040) (lf 761933) (lf 761933)) (lf 17114718431)) (node (node (lf 1515657) (lf 9371765731446508404766) (lf 1515657) (lf 1515657)) (node (lf 46734412161093) (lf 1130512370469748792) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901) (lf 3326251)) (node (node (lf 1044936279761125512) (lf 8264961095818015064110) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 9076734907762302648328) (lf 15772262603) (lf 15772262603)) (lf 8855504637150434525356) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 548880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 819754092523339828) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323589) (lf 7674728317161321299980) (lf 130306155323589) (lf 130306155323589)) (lf 62129856946257)) (node (node (lf 13490004103) (lf 13690830915) (lf 13490004103) (lf 13490004103)) (node (lf 134702859460757) (lf 123158724870216) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068439) (lf 7674674279463350894614) (lf 135804653068439) (lf 135804653068439)) (lf 1144050111280365782)) (node (node (lf 5704425491) (lf 1135006070465789968) (lf 5704425491) (lf 5704425491)) (node (lf 8389140541) (lf 1130517865075179532) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 9076734940747651481668) (lf 17114587295) (lf 17114587295)) (lf 3318163)) (node (node (lf 352291) (lf 9371954882630858309662) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 1130538759688732742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 3473729))) (node (node (node (lf 1409359877) (lf 1080953531370700830) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 7822338320538517733428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 7305586271203111387150) (lf 53331750395921) (lf 53331750395921)) (lf 16175145169)) (node (node (lf 1140957195) (lf 15033172035) (lf 1140957195) (lf 1140957195)) (node (lf 93696104730989123407855654) (lf 8855446073854818779212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054145634376) (lf 7674737337554715590692) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 1693418338862825528)) (node (node (lf 47832447049751) (lf 1135019264605519888) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1130494776001740822) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9003056057440805912656) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 30239724199943) (lf 900814488306450476) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 6789032397843495747592) (lf 44535120453641) (lf 44535120453641)) (lf 7315742763) (lf 3277145))) (node (node (node (lf 13221798021) (lf 1008913530592428078) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 7896125297933001785398) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 9076626824669780443150) (lf 16309199059) (lf 16309199059)) (lf 68727329415221)) (node (node (lf 25840603750407) (lf 1135024764781297750) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825655861) (lf 139654889193596) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 9076689888258703278118) (lf 1728715) (lf 1728715)) (lf 16980484317)) (node (node (lf 100615985488007) (lf 95668115193886) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028284) (lf 1130504672680280102) (lf 175926223028284) (lf 175926223028284)) (lf 7047258149) (lf 3195173)) (node (node (lf 1515687) (lf 123156845821996) (lf 1515687) (lf 1515687)) (node (lf 110514274869385) (lf 7674674271766769500168) (lf 110514274869385) (lf 110514274869385)) (lf 139104127639757) (lf 3309929))) (node (node (node (lf 13355786375) (lf 1080963977066709046) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 1144024264971190336) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 7674593213570546450452) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1135041811574325428)) (node (node (lf 1224988445433233416) (lf 810742494416699408) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548443) (lf 882790748243132424) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 8707908139066776682552) (lf 16980386013) (lf 16980386013)) (lf 17114833121)) (node (node (lf 1269899) (lf 1144001175226941470) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 1130534360702631992) (lf 125907840344261) (lf 125907840344261)) (lf 1892455) (lf 3522861)) (node (node (lf 7181017131) (lf 9298059828740921819182) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 6789041407241773760524) (lf 1679437) (lf 1679437)) (lf 62129856929839) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 123156241842192) (lf 1335429) (lf 1335429)) (node (lf 11611234445) (lf 8264961099116549947444) (lf 11611234445) (lf 11611234445)) (node (lf 121509793800333) (lf 8560226075896518934540) (lf 121509793800333) (lf 121509793800333)) (lf 1657386792527921232)) (node (node (lf 1646729) (lf 1008918473160097827) (lf 1646729) (lf 1646729)) (node (lf 9002857885867424759956) (lf 8265096218100487585864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 8560181045397803286550) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1144050110474928310)) (node (node (lf 12147925139) (lf 954863182198259728) (lf 12147925139) (lf 12147925139)) (node (lf 499757) (lf 747682759824424974) (lf 499757) (lf 499757)) (node (lf 1843423) (lf 9076861041537218084932) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 1400995) (lf 95669054717996) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 1062977065811017832) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1908841) (lf 3195205))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 34637770711055) (lf 131953475846196) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843385361) (lf 8560027918612425900046) (lf 62127843385361) (lf 62127843385361)) (lf 7986913395)) (node (node (lf 42334217707533) (lf 16107724912) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669463) (lf 131955623329876) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 9002947946860493013028) (lf 778315) (lf 778315)) (lf 2072827)) (node (node (lf 10671546515) (lf 15033171984) (lf 10671546515) (lf 10671546515)) (node (lf 8523341871) (lf 1062934734277804054) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 9076897076931306881104) (lf 1892547) (lf 1892547)) (lf 3162391)) (node (node (lf 10847144912193109418018) (lf 1135001672419377196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416069) (lf 9076428662987640897544) (lf 5436416069) (lf 5436416069)) (lf 15906726059) (lf 3318163))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (node (lf 16174669997) (lf 123157516910646) (lf 16174669997) (lf 16174669997)) (node (lf 16309182611) (lf 8560181040999756775438) (lf 16309182611) (lf 16309182611)) (lf 68727329300533)) (node (node (lf 96217938911371) (lf 1080987068958376032) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 9298239993616737894484) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 9076734924254977064998) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 9371729702649489375262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 581699) (lf 1130517866820010022) (lf 581699) (lf 581699)) (lf 7852564517) (lf 3162407)) (node (node (lf 15637733513) (lf 8265096202707324796972) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 9002893888271801679880) (lf 128106595131529) (lf 128106595131529)) (lf 139104396091565) (lf 3162479))) (node (node (node (lf 11208417415) (lf 1335360) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 14227767360) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 6125057705276382412822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800631)) (node (node (lf 1204243) (lf 11543085072) (lf 1204243) (lf 1204243)) (node (lf 1564827) (lf 936833943771676680) (lf 1564827) (lf 1564827)) (node (lf 1135030266232471756) (lf 8781713129760258621496) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17047716080)) (node (node (lf 156136825651220) (lf 112160789856286) (lf 156136825651220) (lf 156136825651220)) (node (lf 125908377247941) (lf 1130512371275055172) (lf 125908377247941) (lf 125908377247941)) (lf 7449927751) (lf 3391797)) (node (node (lf 11745468587) (lf 8265060175009817395246) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140365) (lf 7674512144379207122956) (lf 51132727140365) (lf 51132727140365)) (lf 110621361578709332567834670) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 774708756708950046) (lf 1335431) (lf 1335431)) (node (lf 12684992677) (lf 12080119860) (lf 12684992677) (lf 12684992677)) (node (lf 8707800064226900869260) (lf 9003056020057410568204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194345)) (node (node (lf 9597722763) (lf 1080976071694614604) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 712789) (lf 9076734915458884042774) (lf 712789) (lf 712789)) (lf 7986913337)) (node (node (lf 14295408773) (lf 116553870213136) (lf 14295408773) (lf 14295408773)) (node (lf 16980091061) (lf 1130531059349127182) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 9002947965552190685254) (lf 843877) (lf 843877)) (lf 3260681)) (node (node (lf 10773348923200854310916) (lf 810742495222071340) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 1130537662458789992) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132506789404873) (lf 3162439))) (node (node (node (lf 4630814725) (lf 963864889196724268) (lf 4630814725) (lf 4630814725)) (node (lf 11142328842320922066958) (lf 900819985864589366) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132505178579145) (lf 7674593210272011567118) (lf 132505178579145) (lf 132505178579145)) (lf 16443662547)) (node (node (lf 112711552835717) (lf 17046986878) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 7231952430489609371686) (lf 1810643) (lf 1810643)) (lf 2072701)) (node (node (lf 12282224791) (lf 1135023662652096528) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 936838892849070116) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 9076897090125446414440) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 15503581351) (lf 9371846803936382615596) (lf 15503581351) (lf 15503581351)) (node (lf 4899512329) (lf 9076437670186895654920) (lf 4899512329) (lf 4899512329)) (lf 1941613) (lf 3514795))) (node (node (node (lf 2617368583) (lf 1008905283517022260) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 8781587005880947834894) (lf 5704818709) (lf 5704818709)) (lf 134706483601589)) (node (node (lf 95667109314694) (lf 810734797835190288) (lf 95667109314694) (lf 95667109314694)) (node (lf 499755) (lf 698134917183275016) (lf 499755) (lf 499755)) (node (lf 794717) (lf 9002893914660080746552) (lf 794717) (lf 794717)) (lf 14093884496544365527102)) (node (node (lf 1237129) (lf 7527091324072197799966) (lf 1237129) (lf 1237129)) (node (lf 1630403) (lf 1130534359494672422) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 3309863)) (node (node (lf 15637880997) (lf 98967723868206) (lf 15637880997) (lf 15637880997)) (node (lf 1044949476249747592) (lf 8560226073697495678984) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 130307497500845) (lf 3482023))) (node (node (node (lf 40133315338247) (lf 139648916504640) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339638464533) (lf 16912449600) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 7305658333195195957270) (lf 5839052823) (lf 5839052823)) (lf 113039213249465437307715638)) (node (node (lf 10134659219) (lf 819750793317302288) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 1062934733338279944) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 7674737355146901635140) (lf 6510338079) (lf 6510338079)) (lf 16913400032)) (node (node (lf 1288081174635470862) (lf 116558836432926) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412670172896167502018) (lf 1130531062973005892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6912794663) (lf 3359035)) (node (node (lf 15772016811) (lf 131953073193006) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 7674584201973245181964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140203773452463) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 109955994902544) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 9371909855430677545006) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 8560117989505461846028) (lf 112713566560397) (lf 112713566560397)) (lf 1144046262788341934)) (node (node (lf 1188989885118226438) (lf 954873083104755784) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 99517816152213) (lf 8265060189303468556360) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 9002758787979561713686) (lf 135804116164759) (lf 135804116164759)) (lf 140204310323383)) (node (node (lf 7748434236364146507923) (lf 918833285130780688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 1130494775330652172) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 8707800059272789360708) (lf 17114603743) (lf 17114603743)) (lf 3227907)) (node (node (lf 1835166) (lf 8265096195010743402526) (lf 1835166) (lf 1835166)) (node (lf 1630279) (lf 1044943975603830854) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218125) (lf 109963242962996) (lf 15906218125) (lf 15906218125)) (node (lf 62127843418185) (lf 6124994650483552600078) (lf 62127843418185) (lf 62127843418185)) (lf 16175177961)) (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (node (lf 65425170161703) (lf 8265096220299510841420) (lf 65425170161703) (lf 65425170161703)) (node (lf 794709) (lf 7674593222366639472676) (lf 794709) (lf 794709)) (lf 7852597305)) (node (node (lf 30238650327059) (lf 1135017065582231568) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362592303) (lf 1062934734143586324) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 9076897071433748742214) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 99517413499013) (lf 9371756731943835041836) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1108015258960576620) (lf 40136939708425) (lf 40136939708425)) (lf 16175145161) (lf 3457357))) (node (node (node (lf 13221601413) (lf 810743601377476654) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 9371846809433940754486) (lf 16040452263) (lf 16040452263)) (node (lf 131956429430988) (lf 7674674275065304383502) (lf 131956429430988) (lf 131956429430988)) (lf 9224480056519836713138)) (node (node (lf 1171471) (lf 1008922877850550356) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 8560172046994641551398) (lf 1827019) (lf 1827019)) (lf 16980549869)) (node (node (lf 100615985488019) (lf 8264916051025648255006) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702584) (lf 1130534359360454692) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315726437) (lf 3408159)) (node (node (lf 1368229) (lf 9371864818334892130348) (lf 1368229) (lf 1368229)) (node (lf 7047028745) (lf 7305658325498614562824) (lf 7047028745) (lf 7047028745)) (lf 62129722466349) (lf 3178857))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 13422362688) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 9076897040647423164430) (lf 134705007206597) (lf 134705007206597)) (lf 1135041812513980596)) (node (node (lf 44531361898509) (lf 954849988058529808) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564861) (lf 1130493675550572552) (lf 1564861) (lf 1564861)) (node (lf 1024093) (lf 8781587028970692018232) (lf 1024093) (lf 1024093)) (lf 17114718399)) (node (node (lf 101165137297544) (lf 10603724830) (lf 101165137297544) (lf 101165137297544)) (node (lf 97926681079912863791333380) (lf 1130531062167699512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3375405)) (node (node (lf 1400875) (lf 11677466670) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9003074032256896827400) (lf 13758980235) (lf 13758980235)) (lf 9298240007368015970476) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 1597456) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 7379517383576880857140) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912724033677) (lf 8560172032700990390284) (lf 114912724033677) (lf 114912724033677)) (lf 62129856913489)) (node (node (lf 13490004103) (lf 13691805772) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 131954818023496) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8560117995003019984918) (lf 135804116066455) (lf 135804116066455)) (lf 1144050111280365750)) (node (node (lf 3556941829) (lf 1144013269854748688) (lf 3556941829) (lf 3556941829)) (node (lf 4094074925) (lf 1130531059214909452) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8707908145663846449220) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 417827) (lf 9298239963929923944478) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 1044949473161969744) (lf 127008023060679) (lf 127008023060679)) (lf 16577781927) (lf 3506497))) (node (node (node (lf 2483101701) (lf 1144003926154002462) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 7674521152677973508110) (lf 62127843418129) (lf 62127843418129)) (lf 1974505)) (node (node (lf 3020005387) (lf 15033983072) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730989123407855638) (lf 9371954907919625748556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 8560226089090658467876) (lf 778333) (lf 778333)) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 1144026463994478608) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309023) (lf 828744803063103510) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 9076843033735778336848) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 56628540203047) (lf 918828887084367916) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 7674476113383164837896) (lf 7047028807) (lf 7047028807)) (lf 7449960491) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 1144009973803499566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458745999) (lf 8265060179407863906358) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 7674728318260832927758) (lf 14295916691) (lf 14295916691)) (lf 8389566549)) (node (node (lf 81604190059559036492267526) (lf 1135024766928781398) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362543159) (lf 8265105231896812109908) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 8560226090190170095654) (lf 2056403) (lf 2056403)) (lf 16980484285)) (node (node (lf 118208171532423) (lf 7895990176750040891422) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223028280) (lf 1130511269750145062) (lf 175926223028280) (lf 175926223028280)) (lf 7852630117) (lf 3227941)) (node (node (lf 1368201) (lf 131952938975276) (lf 1368201) (lf 1368201)) (node (lf 128107132035271) (lf 7305793433487435923464) (lf 128107132035271) (lf 128107132035271)) (lf 139104127639725) (lf 3342697))) (node (node (node (lf 10134610055) (lf 1135007172595253302) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 13690830912) (lf 16308920467) (lf 16308920467)) (node (lf 990909030104334484) (lf 8560226080294565445652) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023543)) (node (node (lf 1225023080250851340) (lf 94562295316496) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 2056381) (lf 1130511267736879112) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 8781695115361749106744) (lf 14832804045) (lf 14832804045)) (lf 17114734817)) (node (node (lf 4093812749) (lf 7527172388865490616350) (lf 4093812749) (lf 4093812749)) (node (lf 112713432342661) (lf 1130537659237564472) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3359023)) (node (node (lf 3154468875) (lf 9371846805035894243374) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921869) (lf 9002650696090946486284) (lf 44535388921869) (lf 44535388921869)) (lf 62129856897071) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 123158389325840) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 9297978767246163886132) (lf 15906218155) (lf 15906218155)) (node (lf 130305886822541) (lf 8707800028486463782924) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107241)) (node (node (lf 1138699) (lf 1008918477656555596) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 9298239987019668127816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 9002902903167637831702) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9372058511608756486326)) (node (node (lf 14295408787) (lf 109955995140112) (lf 14295408787) (lf 14295408787)) (node (lf 8389107757) (lf 1130494775464869902) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 8560226107782356140102) (lf 15101305041) (lf 15101305041)) (lf 3547567)) (node (node (lf 1466531) (lf 8264925065921484406828) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 1062977063663534184) (lf 963880284776317062) (lf 963880284776317062)) (lf 7584161893) (lf 3260741))) (node (node (node (lf 4630618117) (lf 94568939257900) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 138550545711156) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192721) (lf 6789149494732342476814) (lf 62128917192721) (lf 62128917192721)) (lf 7986896947)) (node (node (lf 5167751181) (lf 16912769148) (lf 5167751181) (lf 5167751181)) (node (lf 135801968418983) (lf 138552693194836) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 9076734923155465437220) (lf 1007711) (lf 1007711)) (lf 2089211)) (node (node (lf 12282159251) (lf 16107044880) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 1130538756467507222) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 9003074085033454960744) (lf 1892515) (lf 1892515)) (lf 3277079)) (node (node (lf 10847144907794593103878) (lf 1144008871808335916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 6789041405042750504968) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3375457))) (node (node (node (lf 2617319431) (lf 954862087988478004) (lf 2617319431) (lf 2617319431)) (node (lf 1974447) (lf 131953610063926) (lf 1974447) (lf 1974447)) (node (lf 8929188018558074372242) (lf 9076689875064563744782) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329169461)) (node (node (lf 96217938911367) (lf 1144052854756982908) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515703) (lf 9298167937122211463254) (lf 1515703) (lf 1515703)) (node (lf 9224371956932425629850) (lf 9076861025044543668262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 69826975227967)) (node (node (lf 1237141) (lf 7527082316872943042590) (lf 1237141) (lf 1237141)) (node (lf 614467) (lf 1130531060959739942) (lf 614467) (lf 614467)) (lf 6778560549) (lf 3211559)) (node (node (lf 1515685) (lf 8265105209906579554348) (lf 1515685) (lf 1515685)) (node (lf 1044949476249747652) (lf 7674737322161552801800) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507057627309) (lf 3285391))) (node (node (node (lf 13355901063) (lf 548928) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 14362001472) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 7674584207470803320854) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7986667575)) (node (node (lf 1543675923) (lf 954857684640038928) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 1130517864806744072) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 9076861034940148318264) (lf 1826911) (lf 1826911)) (lf 17047716064)) (node (node (lf 156136825651212) (lf 7896125284738862252062) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111747289221) (lf 936856485035114564) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3424565)) (node (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 8559955859918876213260) (lf 59928820162573) (lf 59928820162573)) (lf 13503521126143666995246) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 810737553727979550) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 954862082686713908) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 9003074034455920082956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194321)) (node (node (lf 11476770955) (lf 1144026466477916236) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 123158993305676) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272585) (lf 9076843001849941131286) (lf 6510272585) (lf 6510272585)) (lf 974953)) (node (node (lf 14295670933) (lf 138546787123216) (lf 14295670933) (lf 14295670933)) (node (lf 16980091053) (lf 1062934733740933134) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 9076734941847163109446) (lf 827459) (lf 827459)) (lf 3293449)) (node (node (lf 10773348927598900822020) (lf 7527082324569524437036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 1130538761970434152) (lf 1646665) (lf 1646665)) (lf 16175145191) (lf 3260743))) (node (node (node (lf 9463472261) (lf 1008900885470511148) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 12214337590) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132506252353741) (lf 8560036925811680657422) (lf 132506252353741) (lf 132506252353741)) (lf 16443662515)) (node (node (lf 94567463469188) (lf 17046683715) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651925158) (lf 138552827412566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 7305739406784581795878) (lf 1810635) (lf 1810635)) (lf 14020088513050675347516)) (node (node (lf 14429708439) (lf 1144030862041055248) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 1130517866685792292) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 9003083094431732973676) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 12282290311) (lf 112161729380396) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 6124994647185017716744) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930667) (lf 3539297))) (node (node (node (lf 4764852231) (lf 1008913530995081268) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 8855446061760190873654) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 9002947934765865107470) (lf 7852433429) (lf 7852433429)) (lf 139104664461525)) (node (node (lf 95668115988618) (lf 819741997224149008) (lf 95668115988618) (lf 95668115988618)) (node (lf 516147) (lf 1130480481410842632) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 7674737348549831868472) (lf 8389369941) (lf 8389369941)) (lf 17114783983)) (node (node (lf 1515671) (lf 100066161770526) (lf 1515671) (lf 1515671)) (node (lf 1663171) (lf 1130537658029604902) (lf 1663171) (lf 1663171)) (lf 15638241445) (lf 3326247)) (node (node (lf 1515657) (lf 8264952088618760306734) (lf 1515657) (lf 1515657)) (node (lf 1044949476249731208) (lf 8707800026287440527368) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 918844286085726280) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864357) (lf 17046683712) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 7674593214670058078230) (lf 7986667543) (lf 7986667543)) (lf 140204310421719)) (node (node (lf 12013707411) (lf 11677319184) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 1130533257969762312) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 8560181070686570725444) (lf 8523604055) (lf 8523604055)) (lf 3162371)) (node (node (lf 10671546511) (lf 117658348077086) (lf 10671546511) (lf 10671546511)) (node (lf 7822338331541218279556) (lf 1062957274601717828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3391803)) (node (node (lf 15771984011) (lf 138550143057966) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 8560027917512914272268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144046262788374758) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p24009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c12d440b86ba014420546e986ba102e0a2839c872f16440e681d108160e5c02980511b7e310c628440b8b220d74028840b073916162c28dc918c5102e247839700a2372c20581451b511616351869f1891102e03e80530815110e35b86e8881707340ab8c24872f09146e64009853a03ac02a805700b2014c0288009072e102c6168c7d048a1e62205c29d00aa015c0298051081631fc6e08da888170a7402a805700a2102c63d83c91b7e1634644805700aa01446e5869f1901102e02a805300a216446d48c7918550e5e14e80eb00ae01640298051072e102c6298cc9048a064c0e28585039a345c3558cde8817015c02c8397088600242058cc2891b0d6c0c8804d004d102e02b805900a630ec0bf829d00a2036c0af801f197e0554205848d0d463332205c29d00a2015c02c8053187605fc06d801f02aa057c65f80111b7a2d4c5a8840b0d56332a205c35b07a6157420583830d43112c26b4443872e0a7402c805300a2064c22181c50b1e16146e68c5718aa07343508c4488870e5c122840380b2014c0af8c4500b2014c0e88dd0872f002414e80eb00ae014c0288c691b520e5c6e68c3c872f0a746d48dcd18722c5c58a83c906ba36fc1cb85270a62122c242840b09ae100c1f580110701102e28b840b088531a6642800901d6015c029815f193230f4660817f053a014463480da9933057c02b8053193230dc02b805300a2372c6e14c9982be0d7414e805102fe036c6de8dcb1b32004400f81550916121464c83c91b7e149c1c0840b09ae2d343558b56993332f43558cc698a30f246284c8581d6014c0af8c85048a311c0e88c938d5631623eac7e70fa9321602885910012014c12281d1190a31e46284c858b220024122815f00a6310e0288dbf07921aac6214c79879236fa63ac56b009a0e02004cc85053a03ac02a805700b201440048c75192636a463f4c7581d6015c02c805102be31d46648cdf032607142c286ab1a2d31d6075805700a601446d48c3d198205fc06c8c69803e05542478d9c8013321414e805500ae01640288dcf001231f43ccc193038a163c2c281cd193232543508c8a80130a746428dcf00aa015c0288da91b96320400481630e1b1aac63c400980a20a746d4805500ae372c640854b00fa01ec00580090002059c634845d06d21e643868753016206740eb8c749b9f057c6e78dcd1ba537563f4874c9ba7015c02c805300a230ec6228193038a16146e8c6ab18a9373e0288da900ae014c0288dcb1b9a370c61b4dcd82fe037a6e5c3cf1b8f160c6df40a982da02a23cbc55704fa1e5c1b44c85990a03ac02a805700b2014c6e0815f1b8e372c62982451991372e028835d072e36fc24785910b06335434f8cce9b8f0d8c075805700f601441ef83d90b060d741ce848f03a233046cec6a319a932166428c358a36371a612c0b31b9630d46248d9d1849372e34f8dc98d5631326e3c257088d1eb63eb87ac9b7b029406d4c8586c603ac02a805700b2014c03d80511b7a320c6e0817f027e32146298dc586ba0e5a6e0cc2f048a31fa642c17f027e370461e4c83830a320c12b8448990706141f6836300fa015402b805900a601ec028800b000210f46e28dc7184e31f412483cf190a32042a5856f06ce1a943ca8c870e0a1bf43e486c70b36182c6414dc7867e05a412281830a1637026e2c36300ae0164029807b00a205fc09f815f1b8230ec61b83cf1b871aac61f4dc1837a07446d683da9b7b02c46de4dbf86ba0e626dec0eb0156061c275836300fa015c02c805300f601446de841b06be0f9c06d8c53187a16441cc81d107bd36f621d8253137136de1ae8db6986b09140e381d11869367613e8d9c9b77007c0aa4c2b848a30aa6dcc6b7038a162c2c786e89b6f16441cc4db5832607126d9c117023a009a6d8c5390ccd36be277846e9b5b0d741ce4dab86ba16441ce4da9832616440e2479782261e5c399c7d70e651f463ef87d09b4f18ec3324da589d6106a6d1c7e90f2936863b087b88ed31fbc3b44d9f8fda1ee26cec00b001200042ab8367033e1e643da87529b3713cc210473b8eee1f9439e470f8e1e1cec0ba4d9982d205b406d4d978ca20c4c3604d958b62178a3f8c7770fca1fc26c9c5810b513646293868e9b1f14cc29c85fe9b1b149c29485fe9b171d043fa47db8b0e1a3a389c7130fb535ce18a8d729b131fe43f54d878fda35f61888d7c9b0b0b1c17c82509b0706540cb83029b030f9c26b4d7f8d6a0c7c2ef86d29acf1ac46b34d7d8d62139c32886c09ad30c946b44d7b8f121d863f7873a8e5f35ac1a447158e2a1cba380c7010ec207ca6bcc7890eeb1fbc3ba4d7786be0d8426b4d75821219242384d7389ce17143614d7184ca35be0fa831b060535b627381749ad71fb43c44d6984be0aba6b3c4e70d8135962b3838290031d2c303c7e70ea9181630285310c0d037e06f801901c11e4640083490e2f1c5c3c847c18e021f042924d6386821bd23b7c7fb0edd358622584709abf068c0f247ed8fde1fb26aec06701b5356e194834d1ab305f46abc7870e8b1fec3a24d5582fa354e3ff87498f7a1d223fcc7fb0ff135461a68d4f8ff21fec3c34d4d864e352e185834d01621e3c0bb87418e2a1d026a4c0b102ee0d46077873b0fde1caa1a7c35105b60d3a6a3c4dd061605d26a2c3e50831) (q (ReplayFast.packedGroup 6 0x15c043871b0e3e1fa43da87950eba06e414e81e11c2e32a42478e0f18ed38b615b82b9060538ae65680590a3a131404447c38fd21f0c292428b88d60a2c3354e29813a037210ac043013e085405f4e2783c232a2712c18b00ae321e2bd8c868113021c00080889c470f2c2d44e2186a600c41b44e1f8b62180a3cfc79f0bc1382e31d86c70cc91a566578e0b03a2329c02b8e1f1952021c38d87e90f2a38846e383cb19560d4c018836908ba1a546358cb70552056c63b469586a61a52710c05703161c6c38f87e90f6a1e543ae81b90a4615ec65b8dc7079632ac34ac03106d2154c22e8695196a0a2c6354e1f80ae021c70ec71b0fd21e5438f87b50eba015c3518cb71c360a741508e17091e31da70dc18b037206cc2bb822f1966186436f86049c3307f41814e178b060d741cd8693079618ec6558e131969385665583cb0731384e01885528d2b00c41b4855308b232d42ad86949c17382c6574e11831615f40dc4e0f83160a840dc87550fce1c640434e0d8f4238040db4e0b995a07446538059010e382639087850f4632122bcc3550af211ec1c64e078096059a702c4c50109380e38c80849bfb15cc04287210e3e1e143da87cf0eba166c304860b1bfa32ca111c223042a0c0a700c7b50eb937fe26384189bfb062c0dc8deb036e0a7465b822f1bf7161c36f8c950a7218026fccc3d0f8d37de016815718d537d62f1879f8a7219922a9c3530aa6116c1b444c58e421e143d18c8287130d543cf8388893309cc3354497892e131424c4db780f236da6f9c44b092937c631d85670a8537be22e83689acb0d6c6b24ded80aa04c400280849bd70aa46ed4de98d561a94654828b1969379e017802b17f912062bc8481071937963e68de3810a0b163da871e85870b0c17882c4984f06246134de18cca09a42f44ddb8316376a3acc7590e531f7c3944ddf831606dc6eecc6d0109376e2b980610371376631d8692872b0d741ca49a58fae1cda14dc07307310a5e14d82e9052d26766a9817a8cdb04fc28584948cd319a45118317133919a61868307061226922f4c66d0a5619a22f3c5e90a52179a6ebc43b09d6108a6e9c6b109c602d438685c9041e1fcc3b5c7dd0ed52a06328865315011db63c9876c9ba315ac0d44dcf88ca135a6e5c09d017d372631d86669b8718ec2b386669b830ce415e4d9d8a82009a67dccc319f6330c6714d2f8ac6105c2f44cfb8d5234b2673cce319ce182c6724ccd8f0a1f3a665c5631b29331e35586a9183906760c4803504120672661c6ab0d4a33a265fc09d01b132f635b86b50ded1a5631d866a8d231a442998694838b163c0e24c9f81ba07dc04e822c99330d6c27484eb07091e0e17287930f051dee3f2877a992b161c36f868e99271a3c34682bb0925324604e80c0991f05b40604c8b813a036a644c19503ee009a62bc05918ad321e15181b8990b15f4641c355071532060158035178931fe35286ab19f5025e04b80dc98f70d54032838c98f309941814c6d8c0e1c62634cc69121a193c4854c698ca2194c49e474d81061d343f4871a98c7181c3e34c5786aa0e2c628c08318931e743f38718872f006c1cb4c43878a0eac5794c418a861ae432084d6987f0c9c1a447e386160d2a388c7110fc50d9e1a9836697e700d401e8bf2987b1f9c3ce4c3b8986135420d4c398312067235fc6b10d7d30c635c8c30986b0d4c2a583b706cd30c631e84d6984f09f42a68039033d031609f850b0305030e061801101892cae277836b0835102e193840a8f6f197c32c85428e1b0c5c2e486c2896314441a684018f761ef43c743fd87fa12c4200470580960dfa381c71b080700343828702856301dc158439d8a221b743fc87b685630d74247858d073903861a0844280fb15741be40098a9a0672003c00700aa002402c805718fa074464a81cd0d56322a004c00701d6015402b800918fe074464d81cd0d563232004c0570806001c02a805100a6309c6e58c81186a038406e818101461c34158800900fa291402a8057000e100c0298c2700a230d407080dd014a372c64080ab07921a9464381850c661bf4618844685632cb4595869f0d4a322464382b10a3618cc37e86cb060530d6003840300aa015c0288dcb190230d46df858d0d3e322261ac05500ae001c2018053184e01446e58c8101560f2463d86a504ae30d4643843b19061bf46de8c318d8e366a386c05700aa01446e5870d190130a63198448984b146c22444038b22001c02a8051080636a40e881cd06ba0e746148c8f0d46309464f4c298d561a7c6488c258a3618cc34486fa8f2f0b0424a82650896048a201c00700aa014c12281d1039a30c43558c28800f03ac02b805900a60144003840318a61e5c6644403800e015c02c80530806309461d446788c6119c26b4c2d8a1e061a201c007080601443cbc17f048a03821cbc01f01b5001e1cb835d01d601f402b80510016001c000815702be30b46368cc10d461aac66a8ccf091e16341cd83cb03b63314653845d0f2d30de277841e985b057c1cb805700a601446128c370d461aac6208c3f091e0d741e78583073530ae13282be984b05fc5a8c51b030d102e186834c872f0e5c2c8840a962f2c5c671869f19d52c5e35586a31a5d0e5e1cb80eb00a601446d4824503a207346498c46962b0c7418f81a88f33) (ReplayFast.packedGroup 6 0xe361aa838c836f062c0db41b5831606d236cc6b30db11b6e35986da8f4f1ac46b947938d62365a360c6b10d811b0e35886c28dbb1acc36e47438f261d0a3c2c7bd0f751c263c287088e431e14390470b8f6a1c2a3d2c7dd0f4d1cb63ee872c8eef1f943bb47658fde1d923b1c7ef0ec51dce3fd87728ef31fec3bc42638fae098a3c0c7d70fc10f8e3ef83e28eff1f7c3d547258fd21c9237fc7e70dfd14963e2852489731ecc25c47738f5e12e23b2c7b109710f8e3d283e285cb1e0417247638efe0b92131c77304c507ce3b181f28e131d940f9400d8e120032383c70700191bfe37f800c8e171c2c0064cb38d8e15846fa4cb18b120e5234ac05f0d2932b60328e1085370d7414d4cab832237420cec551033932160328c8497e700e45f940c582d20312382c35b0e092c560c88b1480fb0d6c03e410782d6041a323c6b90c8d08060ca820087d70d7c1f541a9832206a21bfc35b06fd0e161ad83848b771aec2dd439b86ba0e6a138c19704e1115e1b08456830705a40c146d38d6a1b4a654c3191acd0e061ad838086fb0d6c1be45f78b1a17da653c0791b5131d61ad8c7498ef13cc6bf4c6b881e0e02631c1510376037a619c44b09212f0e09a80268fb30f346df47cf8b1a36fa3cec06d1b7d1e562c48dbe8ebf0ce46b8473182fe0362262c7850ebd0d4e1f3841e8567318c2cd4005898a059400241d39bf2166a002cbc3000a0f1c5e18353194e015c5e182b3098a1e741a98ca708f2001434f86a5196e32d4247863b18ee074c6358de9186632ac2a580311bfa32c42b086c70ccd0d4e0e684c483a718ec002802d199a074c07b871b0e420a743f48785192a1e5439887cf196615bc1a98cab0fb232c42a3860b0b351f662b38e0b0d8e11646e1827302250d4e1a9854b1bdd1e7626282b308f22f0c0028cad06aa15c402c838d0f3a1f9c38c86a5196a333463580050d3e32dc6198cab0e3f00c404244c5800a1aac654438b8326079215acd7b068d0ace2628bc3000a1a7c3528cb7196a0acc653857300ae1c7c63b82b51bb21634656835502b631ac1c58ccc8e3f001434f8cb70d4a32d41598ca700ae1c7c666808518d600c46198caa8e3f00141598ca70ae61c8438f87850f6a1e8c3ae8ddb053a37642c68cad0e6b0d5439a42b38b1e0acc6ec44c5800a16540f287d90989373e08084d6995f11a46e744c5978632b402c8e0d18ee32bc002857109890e2e39087850f460e2a706ccad000a16541ee847d151538260c58237036d0da61a983688373062c0dc4ddd831615cc6ee4df783161a5411b8e0c8577039404141c580ea064c15d81c4967b158470541d380aa33340e98b3c999b00b40424caf9bee0212619c63b0517159c1454bfd8b66135a3ecc0791b551df63908ccd0b351cde636807e891312247154005995e0784002462786ba189a2fbc35d00ee123c1cd439989de11c2002c737195e160c002839f06ba17dc03683988c4f0e7c1cc45f79786001465785f70aba0ef465545f799522f0c39b87d900ee31dc3be8ca7054201cc6198057031632bc2c18005073e16a4304861d0c4e32cc6588577046e16ac2fb81b88fb31cdc002839f1b8e32ba3beccaf0e6e160c1ae8005073e01e41cc439d89f60e72393c7e70e4d1cde6568005195e0ec40f18bc28bef17dc3af87850fb115e63fd877d05c9074e39b87d70e390016657800503a6078403c8073186601b45e1807700a2003c00c8ca7195231dc15085790af615dc65b8cb30c3a1d546558031010a1c7c3da875d1c351d562c18e228af30a840c585831c1e06e4072875517fa1f9c38c8085006232ac2ae83cb0b52096405f41d3800a32bc2bc8165195e074c002438986360a620e9c57902be074c653857900a231dc5e18cad0afa0d5423e838d0f3a1f9c38c838883a7074c2bc447788fa11da2bcccad1c1201d40a18141194e32a42bc8cb70b021a4c31d86a91969387629c860288ef0d5423b4e17863a0a42704ccad18ee32a41aa805108fa074465384778afa385c0eac2a11c210016657800517860f440028bc3195e05946568e091952018c0ea43d186ba160c1e8839888e711cc25e84768af301942bc438386b60e0a70bc7a10719385629486029bcf1334263849083ab0d540ea8ca7031615f41508de7037138260ae8c769bcf1d7c3c287a30e6b11f41c640878fce1cd2002ccaf000a021a6ddcdbb01b11486290851d1bbb0a840dc45798af21e84643c18b190d2cf607b8130800b001402a8053000e31dc6198b3d17f900160e88ca71bce32b40028cb71c1237742bd818b1c4d38262c1835d1c29380629a8537004d379e02c8005196e0744653848118ee37dc00280591bce0212240c3550552120470887a19c021e826f3ccb70e421e143d18e16967b05fc645400583a2329c0f08ca9000a32b459e8e1c800b078465481d1194e015c7048004967f1e543f4871b01092cf61ae8581167e2cf401480311bce32ac2ae83cb07360e0424184891c5f105420384d69c3b015c70e80849c4715747114e1580623852715c48309ad0e260b18085005a31aa002c057010a00141c48df718ed0e2602b82a108fa04c439b87d707111a562ba8c82810f32bc04386949c2f01642bc40878a42147470b8cb703a2329c02b80870e3e1ed43ae8e2783720a8c7134e178a3a38ac29081d1194e))) (q (ReplayFast.packedGroup 6 0x1d463a88d391cb637a23a8c7511a6631cc48b8def17d2396c67b802d18ca1cdc38d87191baa181c72f822f1bf11cde6f78be900a61cdc04280e5073e37dc6104df98eb2335c6f78be918ca014c0db81b30afa0a846928ca3079e38da48bc62300051d466398def17d21d6466b802d18ca014c00180e900fe0b143e687510c12187469c8573078a166a3a8cdef17d20f0c72d8cf70eb2335c6f78be918e600b4632805301d201fc38c86070e36375472e8d391cbe08bc0d98c3d1b4632146928df91a2a0f2c48b81db05961d4272fc25b03b6080c61c8cba9cbb37bc5f48c73005a1d6466b8e5b19ee319402980e900fe1c64303871b1baa15cc6138db5037232ec117825b059a0b3c0d089049cb737bc5f48c73005a1d6466b8c6500a6078469c8573078e108c38d8719058a375430387cd1b6a08bc72c859b0c12096c0eb8203001232ea72cc54d1cb5395e2b58e569c5318fc13840899bde02245f44e058ad601341c24d418f120d2a3bec54d0ef91d6607a81d11a711cc665d8695805e0212043c5390a5219aa001c7311a72000c043869480071d640018c211bde2fa43e682c5000e37bc5f4800318421d6470240879bde2fa46a080570eb2000c61087311a72396465d854d005615bc2cd86091c521c6c38c8dd50c0e00241018086857700ac02982ba800f001c0444e298eb237bc5f480031c52308272dc1d7197539663988d390d56075c67b4e57809a0e0a714c02b010938160158de49b5700ac2b780eb0c1e1df63be80828eb31cc469c87339bde0f1c5f440038e6234e46f78be9078e000a01dc733033d000e6f78be90006014c632805719ae01441228e2880071cc469c803b197615340018d410ade37bc5f480850e361c641628dd50c0e1f34004859b04061824043869599ae03d60e68de8810f1cc469c8db5045e096a01dc0031bde2fa401d8c6500a6021401d869518c900ee0228191000600ec692835d0e6234e46f78be9013a01cc01380f5191605e46d580850e32181c043875908f205240978ca29b5737bc5f4805500ae328c66b81491b551d6603980dd1b5a08bc2c88e048d2b37bc5f480530e6234e46a087190c0e071c66b80d3846e36d2001c03b1a4a1cc469c8d411bde2fa40008029000600bc0188cbb1a2a15ac34a8d331cae393463281c719ae08dc06987591b69395e6f78be901d23934632469587921ec201dcdef17d201646a087311a7215bc34a8029008e01140218d15197631cc2a5803b1bca166a01dcdef17d2016401d8e55858a333201dc7311a7218242a5875d0ea600ec0048cf70406096c0e6822f1c0b36d466b46959bde2fa402c8d411c0a31942ba869519ae1e8c39080851bde2fa40178e53838e32ea728c46b1c9f1a946a14e059bde2fa4702802f1976393610f8dca83a715bc30781d29c0b1cc469c8def17d201646a0856f1c090f4e2ae83d30f6139260258c928f63011c3d84e418aba38aa719c27f1c99380e2ad85a88e6f37bc03f8be88e6335046f78be91c821cc4610802b03a2335c2bb8e031c66319407282370e6e06da71bc0771b8d38ce6f78be91c62349471983c31a65380e6a081d119ae15dc0f08cf71bde2fa43988c210056390471b8c651c92380a1b3c55706cd392630381b71c363922719c5831c6538de2bb802b01ca38da726c555033d392e2ab87e69c9308bc723cdcd1945391608f82949c870f942dd4e419bde2fa402b81d119ad1cce39981129c7b312439a47319a82074466b85771bde2fa402b81db1976078467b87311c7a06dc70d822f046e328c632806f1c5138f66f78be9005e1d741628085073e37de1de8d15008e37da398cdef17d234cc1e18d4103a2335c2bb8def17d2015c0ed8cbb005e078467b8d331c72319404e8e3d010a1c643038e1b194601bc3984e3f8f32066a71ecdef17d208bc3de47dd845e1f7271dcdef07862fa271cc57700ae03a471bc237010631b40db4e359a2a37bc1de8be89c670f3c14d4e319bde0ec45f44e2b87960e02713c6ff0e4602e2711c0870e95074e0e98c82807700ec13e819e9c37018415081b89c23099419c82c09c1f12ec24a4e0d8a4e36fa705c11f1ac137f609c81069bf311741b44df78aba1ec26fac47d07520e3230cc57f0c310f4603683d08ea3067c65d47338e661d426f7cdef03c634e26f8c21f017d37be0ef8de98d5633da6efc2491c5136d62b981b68847015c666441d883a12fc211458b849a162c6da4dd3804e051c06c473580c61cd2172c76b05c9374613282909b7303244fc4da988d60e126cbc5310bc1361621b8abc9aff0cf41814d7388fa24ca6b8c5891b5935a60308ddc9acf13a423747e189d6106208cc119020d00de01b87e08e531ca40694d498aba0e0230cc6190b5132de48482d112351ca63948706996b11bc266841a992711ac6b24c6b80da371261ac50d03051fee1f380a88fdf0ce46c247e98e161d723f3c3f306cd1f962a5859a8f431e8465647e187e630d23eec7dd19091f7e0698759036d1f763d184c5036d1f5e399800c8f8b163c64947bd80ae377a3ddc3151a9115d62ba8df688ef019423b47b5862e374a3d9c1931b711ec61ad8c6a8a43018429047af86b637c2240c0650901075603281d480130624004470d8d621c32362c6b10d89066e0c4819a833f06240cf47ab859635a20d9c18b0365) (q (ReplayFast.packedGroup 6 0x193c36043878c9e32a2145cd890d81093e33d86da849b0cc410cc6750db5081e6c486da83bb16343ce41cb87d6135a0adc7f30f4a0ffa099c5610cce14e42f040fb80ee3712031c0fb026601940318bbe826703ec5e38061178103ee02a805700b231f204bc057076215f40428c49071901fe2ad855d1a25000e001807f043208c4692809703a2078407d8cd719ee1c6430381d481f7056c126820681eb025c07a81e119ed03d60ad8133049a000c10c80f5012e15fc6f78be9010a1c6c6ea8e331a8603ec701415b800601fc10c82311c623492099c00300fe08641188d251bde2fa41d880971976077467b8def17d2000c03f8219046234940e58cd70afa093407a81330f7a1c641178607187a056a10cc39f01ea37bc5f48219010a093604b8def17d200bc0ed8cba845315f40db42198e3230f4303809704320f2c692839f01ea01fc00181d10492078466b8cf70afa056e0ea8cad071a056c6514219812e169c2d2839f000615fc03f8def17d23454018824903c2076c67b8cbb0aae180c29c82070e36368c6ea83691c66067c22c84991a85081e07a813282b70a7423c828a81eb000c04b857f00fe37bc5f4805100aa015c02c8ca319ae349412686e9194d025e6f78be901ea32ec04b8057079d025e07a8cbb040e349469c80030b1201fc03986271bde2fa404b8c73005a04cc38c86070492075c0e38cf719ae377472340ff81fe09c204bcd39040e3494001858900fe01cc3138dad046203d465d8def17d2025c68a83df0062152c042871b1b46154c1b48d4308b215a414786ab0cd633dc29c863d02b6187c2ff86e50929025e07a8cbb1a72394470283ed1bde2fa45d28ba9000601fc07a8cbb009201cc10c8c21005634e42c48627000e1c6c3928231079234cc075856b02c633dc3538d43051e06a41018249012e02e2103c0f5197634e46f78be9070e081c0148031005a00ac68a8c73184215ac72883831c0a103c1ee4219813a15ac1ad8191004e03fc08a81a904520864181824f01b90f3e0e38cd6840f37bc5f48d39076604cc38c8c3d0ae21cd4103432d80e2162a103cd390ae237bc5f483b302661c6461e838d08f2181c03f8ca3040e335c6568db5053a08bc145c17f046b01bc6dd420781ea394a099cdef010a2fa207acd3900fe031c00185eb1bde2fa45d3802f0266349402c83b301ea01c466b8085040b1534017871b0e3237543038009033e36d418781e9046903d66f78be91a7204cc69283b3005e0a2c61080f519ae081c102428b80fe377c001413380fe000c039828b0006162403f80730c4e37bc5f4802f0266081e3a982c5000d04ce001807f0b1201cc3138def17d200bc1028cd702661c74003c007010904ce03f800300e6162c14e82490b1236b423c8def17d2318c06f89a5194605e402a8132840b34e46f78be9005e00241028207040615340cf800300fe092406385eb174e15cc11a86070f8e166c304825a846b15cc02b8db50372097c19682348517377c61042358ec61dc411f423180e61e520cdc031167e154a044cc3d190901fe03f816319ee066c6f78be918ca014c0448d15006208c404187190c0e1c6c6ea875919ae000c11a8ca30542377429081b31a7208bc30e8e5e846b055c03f423198ca37bc5f480e91a66146c0018def17d231940748d330c4601fc0cd80891a2a00c43ac8cd700a6021438c860702c6055c67b8ca308ee37746928d39079e11220cdc0891c6905be2a6802f0ae6014c38d87191baa181c004819f1b6a06e412f830f046208d4068c5790ece083a044c0d1184231946f78be902de34e41e98d3301d238ec044416f82de03446108def17d2319402983c7011203a4699840f0186087c3984089811205be3ac8cd71bde2fa463280530e32181c1458d390ae605bc0dc8e59033633da145c719187a0344610875919ae000c2ae83d31a6638ec6428d25079618620b7c2c50f9a1c6430380d1184201fc025875919ae37bc5f48c6500a6000c5d28573078e36d40dc859b045e066c352860919ee350c2b3846b05160e142998539082a101c30086e51861034603f804b01a234e40b78c931c9d05be3ac8cd71bde2fa40688d390ae631941cf82bb0e32181c02981b9033605bc67b43ef8a6638720cdc75919ae01fc1508157194505be0b1807e81a337bc5f480d11a4a0ec463280e500561d6466b805318a23212068c55d00fe000c2bf804b07960e0c23280d1098e371c1ca80770929034603f855d00960f2c1c184691c56000c2bf80ab17522e9420f8caf0c360e54282844880ff31cc6f78be91cb633dc3ac8cd7005a319402987510a3a147c3998d3301d201fc38d87191baa181c0db81b9045e08c411a829f01f6096c10180d1033632ea07dc621000503466f78be918e600b43ac8cd718ca014c074807f0e3a1eb438c87270e361c940c58ba70406087c61080990172100c1f683f307de0fd40b780fb021a34543c18c7509720e7c068850109fa12b2399c7510a3e14746398def17d2396c67b875919ae00b40c58c6500a62e9c48b8733010a1ef438d8719045e08c411a8dd50c0e096c0dc8203053e066c65d821f0342308404c80e5080605bc0858579120a1cde3c3834c833709f40cd473398e6245c6f78be91cb633dc0168c650e6634e439b871b0e32076c6ea8607197637e413e822f1c7d) (ReplayFast.packedGroup 6 0x3702127c4ff049d1c9e18483468e4313845df454b89ca152a089c0990066044a30ec4010a2115d609e833b057915c618683c88aab139c0bb454b816605da291c3431869104e202841309ad0da6018854b0ae2021438d87191b4630f41b4849d197506060c0834101bd14760258da8898b16c4261c5890bfd11de2b0879e83a701940e943cb801e36fa159c36b07bd023e15981b68007000c021808e871b0e345c183b516e50e361d183a916ed08d60ae849482df01942ba4155807a155c61c40e38dbe038a093cde30ea5038e17d84d10d8e191a067c6c70de9023e0b68227017d020e0b5816d0a7614f4013406b8aaa0a0401d405f91da02dc483400380061f5c5c94037808602fa001c16b02da000c58880e306b6011c01b80831716017c03580271102078c067406b806e01ac0f18b9480d700dc0348b3500d62d640418b8b075611dc0ef8b6880bf00dc071805f011e248a02fc39f024e2c7c0418b8b00be00dc07183d5172a15c464187a3098a05a40c9880b104a2d6406481b68107038c0018b11008e00dc1e6806d192636fa01bc0031622038c023835b024e2c7c01b8b4315b62bf401780e900a6055415d8b59046a020c71c816f17422e5430e875482ab2bf45c583ad024e2c7c0748037168600bc62b85710afa05545ca42bb82d605b40c98079004d081601f80c081c7109426184d508322dfc0938b1f006e2d0c0018b1101c6323c101803f15fa03a41dc80530aae00f43a68c38824f049c6cc8071040a2d62122c24901bd08165c5857d00ca36640338afd075a05a43ee80de824f000c588842501c605b40b4807304a60362071c4d5098605b406180bf00ff011c20c403780062c44022816d1be1000e0018b1f057600dc0718b58806f049c01b81db172900de03f8afd01d600ac02b80830e36368c0938003163e109426a84c30156107c0b5816d0b2a00dc5bf848d18ea01cc1ee412780fe2bf401580eb00062b6c5a18127172a0f142a6824516b2015c6d58205010509160018b1f01c709140714127824e05560e88b58824f2d0c0938b7f05760bfc05582ed045a055215dc07f046b0f0c57e415580fe2bf402b802b01d6000c58f842509aa130c055841f01061c643038c3d11e205a41e58b8b0afa32b46fa838d036e0a7459a8479045e08d2093c07f15fa00ac07583b91c961e6c0e8872116b2015c041407f80062c7c0b681691ab9000e0018afd01ce132c268807f00da01a45c58b35092635ca067c3ab172901fe0018afd01ce109426a84c30156107c03f80ab05fe05ac176816d12461234445822d016e20ea03fcb7f07e624a2001c07f16d2000c015816b0786071c0e882bb16862e5438d854d1b4637540cf8e4b1c66309c1398b7f17462c9c025846b024501fe0e6800387860aec636809901ce014c5ac87271742049c59a818b00560aec38d87191b46375461e80cf190a2e2c00181b91bb6148c5ca840301ee07845938b6900fe076c5a1407f884a135426180ab083e392c7198b7f00fe012c7154003845e00ac14e82a105522da400181e1172a075c5a1877d0c1237ea093cb590056014c1e182bb0e361c646d18c3d190a2e2c0aa860703720a7409341558a3a15cc2bd8b95174a17dc1e587e716fd049e38c8c3d00a605ac0b48c85171601dc0aa848f01ea321c0934727846e15dc3ef412782be2da2040c39f0101033e0c587270c0e06dc0d980cf0a46049c37f477d878a15cc3be4d158a0605f258dc5470b35038e0b6816900e2038a582c4e706321b0a570c4e70d85162e273858a95bb2b8456e80e501ce2bd256ecadd01d22c2a570cae1160a03ac58d4b5182d2061a3ebc16916a1044e3eb81129a2711f404b4b879a260eec5c34d1396e60ebc5bd4b8787462e1a491c16b02da0d6c020802691e3248c05b88f099ef05140b34cd79b62178a147c3b1077a2dca024c049051d001e0158006997701641c64ca382d605b429f8d9c992705ac0b68e0098fb0ca41a54c73816e05da632c11f05b2059a631c36106ba124a3bdc5630ac211b2155c32505560d2c3bd878a98a31aec2db84d6989310f41b783de829305240a7802685bb10f42e984f308960dac16e846d1a8a1eda610c4fb0d6613743b24a0f889611ba147c28f141d2fa61ad835f0831196e32d86610a852f1e29985270cd52f061ef83d90b0636b22cec4dd177d131e26e8bbf1b42144216ec59d071e0f5a108c4cd098e1252106c21105ba08325dfc315016205da5d4c3430df52e9e6828bdd074e345a59fc1bf0585283e2b481a8922f06ec16147598d121d623f9c2d1059e283a3f8c7ed070d1ed66a786da8f5b1dbc11c478383d21ed23b8c453020d1d9e2f886dc8eb3051416046dd866e140c36e4415821210523a8c4e30d851cd6320845681ff190c07f473383d2083a386c4e30e190f4e32b83d28a0f141c221473183823702292c70b0a491c96195849989fe126238ec64919511ba619586da8dcb1fdc1c3467b8626195c36042078a020cdc3398207070d18f60d082908c4f17c436e462384ca0a5230fc4c7083d186e2b183828c0319bc09282c28b170d242a9cd6b0d851486266841e87a70c4c1e986c08a3f159c1c044ad889e041a24cc6730db511a60d0829288cb112c24944158c920a52207c3371aaa1b6a1fac58d07290f4e3f88284879f112c23643c989be)))) (q (q (ReplayFast.packedGroup 6 0xa440848175053f1384559403b80760b5414f498d85e608b23bec6b70d6a2b6214fc03b04ca08ec65e830b14160a7c562877d0dd6276c56987210ec21e241a68329131a2abe0dd8574941708ec1858265155e27643be86eb1416276c56984e11a99276656c8a0913b21d6419381e915ae0d343c387450ede262e5d0898b027a15d429181ab018e08e2557c23b0616099418d8aaf0efa1bac5058ad3064e13841a687890ec205d4084863c955f0c6c1328ad914121d641938ad7069a1e1c3a28ba11c6a262a01dc03b14a91e7e185879e80770c9401d823b06160b3c1a587890ec2152c12a8cad155d298e08d829094c30c2c553854b0e42271201dc23b007629843758a62807734cc11d82cf04b20d3c3c387890ec21da401d42618616152a01dc2730616152c55786eb141227640f48d4d0e4202c410584b302e6083c2a885790072098401d4aaf95b2276c557831d0ba61c842798ad30cc61b4a6f4c4e102ed32b63758ac484770b6411d4b8b82860e4424b43c5897a1334210423b84760f1413281bb0aea061a59ac11f04ce396a1e2c3c5061a396439f87610e861dac3c487f7069a15c4170832514ba26ac08f8ca9016219241058199052d2c7e1948df8958f0574291818692a3065c6dd475f8d86187e6c585548b5b12ec30f43c584a608ea14fcb510ebd08ee1e2825b04760c34195834d0f121fb438e8761053d08ee11d8ac6878b08ec72e83c5061a16b4195834d0f121d8472f832b061a0d343c387450e2a1e243b08e61061a0cac1a687870ff2099419d8575027a06ac0c982c10cde163c36d86d909ee13fc2f58183018e1eb44eb8683171516b6505840b0f121d8458f43c58c1208ec18683c514160cac2d643c5878a3972478c6bb03f20c0a1e2c327063609941e247158a0632b2078c71501e11a1e09d8bc28b5b0d34273831b04061e2472787610fda15542a58ca90d86026c2a785ac878b0c34733834c847708ec1e246819bf235b21e2c6bd0df90a7e4788de884771a042f5823b030e09942ba813d0356148c06389fb064e09041e2840a847734cc12c86810bd60c3452a823b166a265a11dc30d0d6239644e687390ec207a43b785790f1208ec14f83468d03397473282650eb21a044a8830d069a1e2434387611cbd1a1e3c387890e8a1d84731468184ca31cc2ba813d0d0e1a040d581930a46031c4fd8b8b861a0c9c3d6840b0f0e1e24273876f0ec21fb420a8b8b047205d436086c305d6271408486490b7a390c14b81a51c01399672e8e65030d399e20a87889ccb0c6c1328e349cbb096472e4e639cc22e8458d89d69cc32c6c4a34e5f9636265a72ecd33061a0d343c487611cb1396e09a84ac9cb32c6c4e64e53825a1404728c3470fa7355c0bd4709815630da2d6c5ad0e121f4c2e54e4f8f121e1c358841504ba15e2725c33302f92a0e4d987a71505391e0b582671add38fe27383191c6205d246ac0d711a938ee0d3811b052d2e860648333174138d619e86b702d215d409e83030a4607dc038c07101b938c66c58ca89c571dac39f4e1d859e295270ac0c70a452a7e2a58a9e9c27152c52749f58a9627d2700c83f0a8607a442647ad864e102c0f487ad0f0d37ee33282949bf335ec1a64df789de31d239bc7450e6d37d63c4834e9be30dac20e4def84ae1bf24a8c327065225423d9c1c50f6601c4291432d8a4e385203ac32d0f6601d40c14de983420a5a6f1c6070369235606a8026908309a4323483f907e21042a148d391a623542a14ddf818e03c26eec6c31bb72dfc3fb4dbb84ce009a6dac50d0276060a6d8c31b1ade360c13485429b5713bc1b58b4308d90c5e18b84e30b921b0c3fa87410f4536a6052809d0835315e3438c568e2b1c543c7420187ca0f9c1004d9d8d6e038426b858d0c82120c3494d7383f609426aec04707bd34ce1938d329aab0c945c94d439af60d3a69cc1e7045934ce19289e49a4b057c2914cbb84d20c0a656c0c902f92a9e2a58aa6995714ac29386928fa32bf414c474f8fa21d3a649c3031b0607e42a14c8f80ce327a643c04707093216320854298ff019c2914c7586d61062639c50d0686110a636c5fd0a852c9e593840a98af1a042a14c35889a11b2613c1f91c852b861868ae1069d2e96192872e974732a4084864908e52e86280817c972b0ca40be4b9386961e245c5c7610a952e0e2fd8e4296ff1c5c1a64b7383f216ea5b4c12d16b314040bd4b43899a10623a8c5c30ea12cd61a68b278f121d8458d4b1f93b62c6e2738bbe96230dac23947a78f4e139c6c58bbe95c31e243f68ae095fb0be41164adb850e08b2478c1091ad908360cc820c91db02d410743c58ede1e1a1d5c3c51b550e76359839c86d30e941b441d38756074a067c62b019d222e2b98b1a8c4f0cd43134759867a1d62207c503081d11a618d846888470f1c21140d380ae034a131c18f04c507ce0c681f28e1306343844701831a1c021f1c35707c51e6e18a87a28663140c3cd424f8662093a2aac3190aa90d9e01e836684530194114467b89be19ea440c3bd1c251f9e34f8c7e8a3b159c28e42bb86ba0aea3efc04d19551f7619b87450ff2140c3cd817b0cde049424a47d789b210ac28847a389ca31ca3cfc4e5069635ec639479b866e1b6a20ac31909ce1d843f68175082a32a23bec31d023e198c14a474d8376) (q (ReplayFast.packedGroup 6 0xec51988af11560b441a787890ec205cc084813d05ae15d4291826b11aa02440b34403876215f43de4279915a100a13ac63b0d1d082e058820a841b0cf4106420b84f21e24393827504151fa62c185428567169c15947a3939a27ec01d8a3304b6268c37587a314f207a43f487891ad91fa6058876104f212cc5df42e5801e0372105c0b1062a2efc0b984b3041509de19d8b10841709f413b82e5041509d618782748f470c9c19a8a848e671ccc71587a284f30c543b087690ec605cc13c820a845306ec3f7406580ca1fa411449a3958a28ec01d84e7136628844d18d4d04ae277a4d9c9b305a22b5a4d9ce751366361c6fa4e7596361d843c4834f15ad39ce135874c9507092412d4a3b9476139c56b82d10f2635ac1a78a828ed7113c226827084eb1ce439f85790ed60b8c13a820a99af158466b424185c2082a11ec24105c208f251dc03b13461e9c51d4df1887a37c2738c31109c204440ba43d389ce04441e94ad795ae26ca737c9d71b161d425b4c32f16d12b5e3288ad69cdb193c56b4e6b8a4e199a6bcc3471af20a0a734c55b0ccd399e1868bb7976e0d1a39dc73b0509267605584e7063226742aa4e6586c20d6c2364c7f98fe1e1a636cc05179a03946234aaf8bf631b2531c2d9155d068e0d18a629cc7140c19b817a9a2b0cdc68a4e6182c2397e0ec829682430ddc0908dae9cbb13bc21084cd08e939665618435151935ce29a85871ae6009a727c38f07b938d619283469c63157c2ad82969c3b14e429886929c33112c709c36b1b5d380628484428acb15942f14de98d7638626dac44b09de0dac236414d8a62178a0a3c14d028e009a557c265155d32ee35c8cba8d4313bc3504db188a6135a597c0c702fe08e415282a9165e1d8a6b6c3090699356e0d582bc9aab0a442b48294840308041814cad89e6174c3694c7f8ff20cc2107ce2b041d298608d8a608a4b0cac1a641af835e06b42924bc38a16060a5dbcd6b19510b0613282c086cf0fc41b34b9389de1062588c50b02a2060a56cc58d0d1d1c0e381808495af38c458d499d8e862672569c0eb176d2ace2868d76928f15fc4a34a4f861637a24f2c1410e61275e18c854a93ab0a4438ec9d50e861fdc38e49d58212271618c8d6c874b0e945eb49bb84ca0af24d5c06918fd1f8e05587e28ebf0c64273875e933b1fdc36246e18d261b8423249878cca0a4a4a3c58108851ece2c0868e8dcb0c646b687430dc9093e22b84d6825b140419b824f025a2672199c3330f650a1e14383028fc71d042aa403b807629e23d9c5f10e2a354c36e424b8682092a160c1510581053e0a7849680eb14341a1807484770c34360420d8d12110a01dcab3061600ec195820d05920b543f187870f121fe43b0823b13ca19d436d84af0a962efc4e2423b84762acc01d820d05920b5436a86fb09e60cac3f187890ec21e1c3fc831d0ba61b4c3318986841b00ec5278ab3007608ec3d9894706160cac1a6820d0f11251e185831d065613cc2e986d30cc60d343c387890ff21d844c3833904ca0cac18e834d0f121d843c387f90ba613cc36986630e9a06ec09e82bf128e19bc198498795a62efc4e647b395660c2c11d803b06560d343c487b3041b1d841858bc304191ece559830b00760cac1a6823b063a13cc2e986d30cc626ac13284f30f121da43b087870e8a0c745e187b305221c544a3813d0aea07240b34947928e1c844c349ab863a174c27986d30cc60c2c195834d0f121da43b087870ff21d145e189ab15a61ecc1278d4d0e2a251c4ea89d7027e12a44dd816695a712bc27086db0cea2972559c03b04b2293e36a86fa8e1f1c3c3c449e58616384a4edc9e5149e0c2c2a589db1af630fa4c5c30b17251df618d8afd05210a7e2fe80e0849717f42fd8db0847708ec5624071899a124a01dc29f05aa099411d803b00e22b1418e877d0df6061c19c8169027a15d4181824b0a4501c611d877d00760a7c038898a94130c2c19389d99bf2152a4cbc5011ab501c637d8187067a0b54132831d02d204f42ba83030a46028c038498b853e0b54132823b0efa2b64504833d0eb20c2c1938ad716a227641a6831b0f0e0c0c3a2876f03ce262a14fc2d904761df401d829f156638744cb48ed8b8e23b2530c1a3052d265e37e834f0f121d841858bc3041a0c7437d8ad316221b1c14a420d8ec2265c185854b0ed20c7453089c50cc602c41064b11869e1e243b0830b1786265c18e834116a2360c56986c70b9a176458882969787042408f8bc29623099c13482f916a2068c0e38187068214346bb854311aa17f41284ad3932e0c2c18e834116a2360c369866315a60c0c0fd824316220a440848bc382ea05cc27080b113a92c465a881a3030e14346da85231aee2f0a569c31d0da62d4417c826705122e0c0c3831d0682360c2868d770cb617f40de8c7304a2160446a809103c92ace129829e955b0c2c52f8d5515590a7e01d829f04b526ae4d5872114b9265e27984f114c11ece18e899701621c840b98a030212198c106c6d3052e16f410640758f6601d463949bb812a26ea54fc66316210a7e01d82d9053d282e33b8aaa86a302cc1a849db859e37e470945ed83e217b411f429f9a660c2c1a687890ec21bf40d0829f06160d343c48761153d0a7e18d8c770bbe198c4ed822d01560a7c0bb49db85f2) (ReplayFast.packedGroup 6 0x160c1ca467b860e0b4433d4d398b9a390a699c337093107ae18381ea9a4b0c440ba4a9f823e2a7a1b4c05906d104de16b813694c30b645304c93822e396a5c1c1fd1705276613789d8991f00bc0024c8780de374a642c3730232009a15ac30b056931161498e490521310618a8176856b0ad40bb49f5822a27d2535c55d14d52e5e0648e4a965f006400780be962316442a14899882e226256bc1ff0b752b4627d84b0959f133425f8470955b0c7436947798ef21ffa555c4fb0dd12a9e17882e705252a5627d832b09611006200834e950b0cac1ce4119889e046253cc4dd0f7529ae023838294d30c2c0bb4a5f861a14924fac45313e929760a289ba946715741c14a1594e602cc4904a0b863a196c369441989e61062501c30b18f90e2e0c8838a93f712ac535426784ca0cf415e411984ce04624fac2671bf9276e194834c81b3004400780d8930f0c6c64948c588a219fc24a48878956129c44348c38ac60df244cc563190d225635b82651afd21360bf81668f57159c33243ab80aa0eaa083c267022a041a3c8c13f09251e2e6c18dbb06051de63c285108ed735ac1a747538a66149c332472f8322065c397406780de019c0b34733861a376c11d472f8a8214bc4c347158ae20c3439747118956129c5344703852a18ec6aa8dfa81e303c41a746c58036003c09146ad8f3635ec6b6467b86561e4424c45ed816e171c39940ed8ca603b20e0c14103820b0a2cbc0ff060512ce2ac8d9486ab15a433342e580220b921a3c011001e036a171cd77190a135a157c64304e10ab6278846c826f04dc7394285866a1c5213cc30705090976113825a8483114c08382fd09ad08fe2c68c40842f0c4c3624075863e0c0a032c06504a601d20f7c1bb03cf0b5c2ba41ab873213340cc407580ca096403a8065063e1bf20ccc4ef0842297c20f40ed862203b203ac075030d04be0cc8d3881db090473840ad98ee177c36f8685184e1eda03ac03b146619ec286834302d22a1403282590d6e00ec1888a79035634cc03a8355142a276c1a3825f0f0e1e243c587790ec21dd4388854b13ea09e444c889509e204bc29180c703de0ab40d681e703c2075c0b180ad0da611c410b876b060502b618883470f161c443c6872d0f121dd43c3825f04061924363828509661ab4085810f0b32165c0568c3901da39543a941e78686143429184f10d6e05a40f386490da6085c2e783030ed6135c11cc0a507d5079e142810903cd07be33786771be62aaa0f3c6ad0b32059c04a8a86825f049409f8a0b055d01d6032867b04b22a1453c81ab1a660c440bc82030076177c63b8649069a28543c387890f1a1e2c3b787790ec21dd439687111ce201d45018ad1178e230c52e88c504be12cc14281990212042c08782390a46031c0f381e1025e31cc2f5823d047e06b40f780ad01da1c0c077412f84be19243378dd90d5a0ab43d58479001206b4711812e83cf148c06385ed06862314461864902d21adc12e866f0ce22cbc63981e703de17ac181823d0c7e06bc2a2866a84bb1ab42cc825c8473049409f82af0cee2b3a03aca790622019433d8a85035634cc1a687870ede00ec0b4850d0d6e13cc6bb8c770bbe01d41a18d83155a148c0638ad7060623c411181e704261edc4a38239099a323c0f281631c2627ec11f85eb18e61a1455d84a3151908e627984d708c6366a0d5c311027a0b5c0d5884d05a20d3c3c487611ce227d45538a02835704f429180c705ae0c441a186b702d2360c19382e3152a152c13c889b05a213c41a387870f121dbc3ba823903562c4436985cf0bb6315a588c6490d8e197c14182850332042458841ab8a46031c0d54b118dbe315c0fc85bb045a02941028166952b0c9c6fc42e3864e04f429180c705ae0c44286834302d21adc63b84f30c9235dc1a68aa70f0e1e243b787610eea39c41688239050a04240d582d70d122b3c251825d82ce025454a423985c609746ad823895af38a4562c01f00360372056c203015602b4116870b03ce1d4c2bc819d00122e5a556c1691b0604ec09a8e290606088c0fb8213191236cc0488377009d2a9e2918c770bbe0d0c35b81691b06197c55382c3037e071c64f4aa78dbe309c62b41ab98e606ac1614a8580ca096437e4a5f86d6112223acdc308e1101e27784d7080e11d252ac561084106ae0d585eb047929063448df294770c647374a218c8a114c1384a15947628841678a1494770b441668a4093b3115432349cd8a6e14f42ff49a3860e082a381c4350e051e8e185834c84f30c4413c467b8cf61bea39dc13d09e605a4285844b1be61a2c26b83e50f6d1c9e18589d88cf7096403244b384be0b2c6bc435594be0b2c55642ab9ce2362c33d42799ce22a9a120c1110e75019603289cc84170cac0f5c2d1069501960c387270f46268c01d8a7914761bac51982d10162090418a834f0f121d845df81730966042c0878a55064a097c105818d03d6019429180c701de03b472c839f115a1c0c02b80550555019612f834f0f0e1de41178125027e04ec3d582ab0cde15ec63985fd1b5a01940bf8d25188a01740db82790ead01961aa806494771e8c12b86fa93bf142c6f94727830e1e8c12b87a314f21c9c37d49b3812a059a3dec13d1c29090618a872b0e5a1d843b4878d02e60d341a7827d04811c9e0dd80b1062a))) (q (q (ReplayFast.packedGroup 6 0x18a6059880e8823104428f87a1115e139c1ae83610aaa1d843dc851109ee13f427c84f590521e4445444218a2213dc3d84411901e02ac28f87a1115e104405984208823147c27386bd0a7614b42de8629160a178437987f508221adc3c2851109ee13f46bb81691051108628f87a1115e108427a84ef094e228a3edc3c9114513d628f87a1115e108425d84e70d7a0d6c27a87b10cf21ee23d8c35d06c2144425084fd11261e44411442186be0d6c21087b102121b944e288910e861fdc65486491cc91ec61ad8361094e11bc44847a18a360d6c5bc8b770e3d1d763278d0a8b0f10ec2c3451f910a10941ae835b07ae18bc28f469786560d2a2c3c4eb0b0d147e21286970f42161c275875d0556147c46347a1911e203c51d88b48ebb205c01d885e8e3f145428c8d768d2f1a5c21284a70d4e147c2508893085a204a353c4a111811a5e212835b06ba0f6434b8587097605746314697911e10b440746798ec21fb45d189c487e7142c3c843f187e60fc43af45939b162c12230c7610fda27142308ca88b170d6c1b084e90b161c74237458b86b60d846c3458786be0d6c5f4841b0b7a1176055875e88b7116c22e8e3e8a3f0d7c1ad836109de11b45c9841b0c9216f44ce448186ba0d6c1e183b119f9108e01f8d5c872f015434a43698a9a166a1aac6631af10c060208d64847f11bc28f847082df16343d741478632162a07ec4930d2100c6352803081a719e43e1409798862bdc1d98b8480df0f041d48b8880c7018c1da83a31709018e5ba83a916f1011635d86b906ba2c42018c6ab16dd001e0e381d7000d00b635c86b715b100ae1e08af6805301cc06e400783b6018c018802d0d761ae435b8191000e00a41ae85430ad22e74015848f0d1900ae34e8b9e8053076c03180071bea2d5c0ec8b89100208fc35c86b70d1a1a3c23c829d01f9001e069806303b62d5c02b802d0d6e15b429a8527047e16342c38b89173600a4348829d03721d74162802b161e0ec4003402b97362e240ec802b163a05bc1cf83ad10021ec45c8402b808a0644037809d004e051c1cb402988f20ec404b816f005200ac58e8e4d161d08fe03181db006207563518b9e83371fcc51e82cd143503f63d0857c81a7018c0ec81db15f5022635d86b906ba1fa2031c6ab0061012608f8e56806300b40ec8aeb169a00c45b18df500922d942c1858916ce2db40ea8df50b122db42c18b6700ee01341ad819100c61f1c3e68607058a034c58c83c708462c8c07e8027013a066a031cdf50b062d9c1e38062809301240ed8b66809300c45b18df503b22bac5a683b30092018c04487c680c7222c5b5862b00c5066e0038b08809318240318b6b0c162db42c3869f16e100c60188b6503b62d9c0ec836915d500c635d86b903220d740188b670abe1fa2018cb4d005a0764575803116e215ec1ae83bf009216245b6819b0fca0756304860b00c62daa024c6bb0d7206442a181a5090100c635c86b7091e1634346402d83b20bdc17e82bd03b600c45758b4d16ce2cc402b857303aa2dc434b802d16c6012435c86b70fca182403187db0b262daa0cdc05700931f34162819a805b076457581db16ce1ae435a86a516de00b40d08354805b13240c8835b09821aec26983010ad608fc5b28049164600b46894697877e0ecc5b18b650b1a37d20eac1d900622bac5a680571662076c5b38deb0eba0b140ea83c70d322dbc0248ccd1645120635c86b50d320d545b741d583b600c45b381d915d609641108b6b078e151c5a68b311bd6181c3e3866f0ae612042cd81d50b27182c5b640318d4600c22b2c6b50d6e087e31986f480c71aec35a806283ab1aec35b84c280c708842b2403183b60bf417b82bd03b21ae435b803100c62b64581406386ba1aec2698301099213040c8806316ae2cb45b080550b1a08fc6fa8569169e2d7c0ea819a80c7015c031858d173e2cdc6b4875d058a0f1c589419b877e1c7a031c05706ba1aec35c86b7032237d42a1856900c6087c0cd8696843f1a9c5d5419b8d72132435b84cf0d1e1252031c06316fa066c5ce41d58e36368c4404063878e0ef45be403183b60bf417b82bd03b2087c6fa8dfd00c61ae435b80310d1e2c0a018c1d50062164a0eac6b90d6e1a3c59b4031854200c40ea8d69171100c635c86b70eb61d744d282c51bda021423c80310d2e2e022c9c6b90d6e1a3c5b0421f83b2018c0ed856d0b262d5c5748b2d16a60ecc71e83b3000e0214583802d043e2c8402486a716bd164e0ec806303b6164c2c38b9f16062cdc5c683b31ad21d741628b13800e02143538b13005a2eac10f80491651164e0ed82fd05ee0af42c984c9099e124c35b869089032d345988b6509022dc26fecdfd15de0ec45ba4dfd87460ef45794dfb8d3e1aac5b84df58d761ae40c8835b0ad6150a400cb8916fa0e9c57d4155900205526edc56717f9172e30685ab0412172a047c573011d0e762f8839c89630ca427e84b084971adc1254dd9859e38d26b7c31b1ade23c43014c7b87ca107a2bec57d18f5374e13f8d0a8d030c343404dbb9bf2351a3dac32b09fe1ed452f4d9b8ec227123bcc4fb0ef21ba26c3c4e908d912fe26684bf08d935fe28284649ac313bc2364bfd89d235823e8c31b03421f423bdc77b0bc21aec5fe4d7984ca0b547224553861a17142a98d6c9ab7) (ReplayFast.packedGroup 6 0x21438d8da31baa38cc5ce802b16fa155c710819f08b209cc2f4402b800e1ae417786b505fa39242b382910ccd002e35a86b7043e025a004c007168200045b382ef05fa15945c8816102ba0a44592827d00122c3c0158db702e2002a015cb330992133c0378b89092611f4514400b96662d9c17b86b50d6e0bf415e8b570542286450b8a0d06561aa4399400996ce001c5a0827d16660bdc35a86b705fa02ac0e782bd16ae0a8450c8a17141a15546bd8a5e8003159400386b700fe00042a685470a92033c5a240018002073434b802b00fe01840048057053a001c00580350f8e1f3461e82c5011e1a545a5408f80ae001c35b802d0d2211e42be8695167500d62b986b50d6e00d2005c07f039a1a5c015800100c200242b986b50d6e002c3e48035806a166a005c0d1011e01fc0e686970056000403080090ae6062c00587c281a300ac441408f8ce20182005c1cd0d2e00ac03f800100c2002415282a705921abc35a86b70cea2a64536830d06921e1c00589bd04a627bc0f88578801707b42bc4009853a001c35a86b716722d545ae81890a9a00bc307808f0ade0da400580590f921f2c5a98dd50efe00b40048b61040619c43e185ab16b618ac2f386f907da143c21c4061800201fc01581cd0d2e001c35a86b700c22d1c5ae857300ae06e430386f50f8e18241b44061800201fc01580070d6a1adc2b780d100ae06e40308607000a1f1c307888b0dea18ac5a240d180fe000401581cd16aa023c02a815f1659023e0038b39005e15bc3078de506d101862b781b90c0e1f1c35a86b706d200d630486f48003005c0b2807f0056073434b82c9000e1abc57b8ae916022b9c0c585730c1e15341b481d30f921f1c5798da31baa181c3ea820915c601cc01a80ab013a023c005800100c2067c0048ae5061e080c2fb8b0301a206d411980d3045e32fc12d81510c560e6c57f853706ce321c0238aee81a71abc35b8a47147a1b5c2f983490f861e1c31b857881a30c3c005818b035a0a9c12f80d101a617d2068c5af0b560342047c00715ce15cc1b487c91baa00d403987c70c0e153404781b9045e0a740168cbf160637ac0bf8ae4806b001c57386bb09a6130435a8adf006a06740048aff040618ac1ad85e2841308dc02e808e80ff078433c86b50d6e1bd40f08b91039a1a5c5cd800716822d5c015802f1c722c7426984c10c562e6412c807f161e107c07583f7041223ca03fc4d30982372c03f80c28057078401546978d6a1adc31086f48a93001c2a68549169100ae0158b91078619e60b28afa805705941e3802a812f025c5c88afb075a2e2231ecac113f217c455e462d8d721adc3d9453b86520c2c26e841b9bf205da142c40b1aae0a121aec2f905d60a421adc5e70ac6106a156c1091a8d008e16a8e10802f008c00b818684170cac6b640178c5a18f4287853b02d221e4185801709420d7435a84f1055a0d6c6bb86630212142c42d8d470e821e3c10588d086bb0d74467463d830a22bc1ae863c8a7f0cac3d1453b8a7e14ec27886fc873b0c2c34b4335886e0cd41ce451f89f6147a31ec4a70d4d18c626e851084331fe410c462d804622ba2f6c3150bd918a619487a28b270c343a844b189ba0c2c25843b387662f4229fc6eb0a7d162e167834e8a7705a429d45878ec2167229fc017117514ee35b8ab286c318c4224435d86ba0d841f945359ad631f21adc35b06c214b6278846e8a3f10b428840238a36008c442835d06b6144e04a83d889ef141424844f59b1215c21afc5050925008e1af84f709ea078c01144f78c660e7c612435f876a0eec1d18023073e0d741ad81e3170e2e2468b835f185113d61ae835b09ea33fc1e08cfc89eb0ebc1d48d048903095c06e43bf8aee386a011c35b06ba008c147839f0a6a14b42d4835b06ba008c1df862d051f0ec41e383bd19fd008e1df80230c5a0a3a230c50909ad0a3e1ae835b051e0e361d183af17a50ab61ad83610559008e1cf83bf08920d6c1ae8dfd077e008c1d183b115da0d7a147cbcf00c70eec5ec4023877e0d6c1ae8dfd00462bc41af4023877e0d6c1ae8dfd051e0d7a00bc01700c6008a1afc35f06c21182031c35d06b6018c38f851b0719018e1ae835b0a36018a230c5170a26135a1dfc46106ba0d6c24043a5877e0e92252c3290e6512062408bcf07522f42240c3b507462f5a230c3bd090110862c989c48047008c21088c708c213d444d446188420c6429d85350a5a14fc230870d0ea220fc12c88d288c310843fa874113ae205a22dc265063618f2220c2d514b910862558016882306340c787628047005c25288ae802f108445785190822116c00b8023110a161c06084610a3e224440884f7016611045858b0d0a2a35da27bc8111476232227ac35b06c236bc38e862888c310842c588ae8843147c27384f509ee1084208835b0f721d843f68461138a15546548b05021202ac32485bd1cba228a27bc41109ee1ee43b087ed0aaa0fe458244f78a3e139c27ac51109ee13f427c835d06c213d2210c51f09ce1084208835b0f72118433c43fb8f4a0fea314c4ef1cc9104628f87a10632139c1af835b115e104431485550e7e1d843a187a50f721fdc2888b05096a16f41fd842117261f6a314c0ab0822147c44286bd0a5a0d7c29f835b0c52223c59586650eba228a33cc6791121)) (q (ReplayFast.packedGroup 6 0x7bc34b82a7063a0d0c2f9856d0a6e064c00e8191071617142a480f301de031c06286eb04b608bc2238dad1806323c2018c108a93152421684330b4e21fa2a3c219030d07be0b485f30ada1ad40ca8197032207bc18e82d90526198c181833f0a8e221a0f7c169032e15340f78257067e15246c183050aae21cc44f84dd1529155e26c8557152a21140c981950b3a29e43b080c70f1209442f58a850afd155e41b887d10f6167427d87610f721f5a2a6c5570bee0c542a64557907221cc42484dd1a99153621685f710ea13640c981970aae2b44432879f059215d42a645f7906e155c39345f3843208ca2b6c16102ca01ec10c856d054e171407985f3112e10cc04a887e8be710b421480951111171615382190e561d842f985c510ba167441945f3912e20e426e8c408b8b1cac3b085ab8622152a2b6c1970322385a2abc32b064e213a1a8c42f06a2098210cc8750de222c437681850de2155c41288bd0666140c314884b0f0e08642d5456586521c9a2a4c42d086e2272200c2cf08021f5a2a1c4db05390e7618584e502e9099e32486d68497099c12582d9059214bc2a086670e3217cc185839d11962edc1948694873b0c2c1ce88631ce203b43b082df1a810e761858bb705560ca42a4424b8496099c0cb8185116e0e742ab87590df110e616882cf10a10e76273852f0a82199c185834d0e661e242f987610de5092e0c982670bf20b9c52e81850df2064445b84e706160d341258732867713846a542a7816202cc41c4267916e0a9c377826706760e7421c832915c217140c2881c8873139c2a9883a873b0cec13384e71086087c40c433b84ce139c185819503220cec5db82b5028e194405585bd045a0c6c429433b84ce139c1858329030a1be41a787890fda0e1c32d86c084cf0b2416782d106761e6419d8193073a20c441e8833106a0c9c2058267030a1e1c092881d0e8a2d621cec30b0872216440281850a86265c40f433b8676094c1ce4439863617da1cec193107a20cc41a826714c6049440e83290a021f4c314433b89ce0cec430886d1032298c6a5832910590cee27385530f4e0ca42b6424998e6092429142bf85a610e2125c6490f12092c14b42a7873a159419585410a6e1a340c98197054e0b2416882c3057e0494173833b0bf2207c42c84991aa6398a2fcc197032217e2153c56506561c3c15388cc8e1f1594195830b0322139c3878bb704fa192432881090e3e2162387c32b054d196e3248191030a20ac32d811f0e3d15962a085370d1a235c2b28193032e064416482d1057e1c3c432456589ce06540c8872f108a15943b087ed0aaa2c143c980ab0b7a1c6c432456586161e2463e85648e5f139c10f881a8e3f0b5414b439d8616065c0c8839d11ae21c438f83250b162edc3c486490ca21d8443289c502120a6418d88451636206a1cec32b0e5e0e743c387f909322292397c2cf10de21ac33987b48e3f0b3c438471b863608b2165c2cb061a2e94360471982c62ff2387c2e70bf114d618682d10a6a1e4a11dc4db04751a5e0b486968d0f14dc2a084650d0e125a37cc329064a2082379c9c50daf04245fe46af86d612fa0b9c0b102e51a9e26d87328d2f1adc1a18d828d2b06144154587869e161c3c446878a121a3a33cc7871ad919c663f839c8cb7194440f4637887a31d22fcc291023e1cba2fbc197032217d64ea82928be717cc4318653119517ce328864f10ad16be6a78c3e8b57064c0ca801d0042273406d82510672219a2bfc8650a9a38d4438457d85960d3a2b9cd9b0f1115b60c288028acb0614417455786520cac41743d384be0f4a2a6c87d059621c22a4c185103d151e0c9819103ca169c12d4543903e032442344c9887e1072260c5f9088511663318e0a886310cc2188936887306ec615439b871a2f3a1cbc057041215fc1eb43698032003c060436784ca1cc21adc11f17f90d2613282d505290c3e1948737172d0bf6194830b1aa107f60fe8d3885df156c6d342dd8d0a19fc02b42a78932353c1ce42a58162083c2ce429d861a377213ec30b0e1e0e72125c1091b3508ae3b087ed138a35d4360421b843608ac18142378b02190c02b423380ca2052049c093011a009a10fcd43177d08262d8858900ad07c618689da82272714089855483db141461941d58d26225434641d3808e22641c281cd8ace1b4a0dcc5b301420faa00bc017190906d600b8986835b005c5054189802e25420b8c0170f1502b600b80ac8293005c39d40fd802e1a1a069c017155d034600b88d4819f005c1254097802e315a047c0170291021600b8db280ff005c16e406f802e196a030c0171911016600b87b680af005c2a14027802e009a02acdbf0a620faa01ac06d0fb100be0218dca801301041bf4001805e002400080350d72132435b84cf0f8a37ea01acdb7005f00242ca8001000e0794000800902ba0bdc17e82bd1bf600b626486b7099e00b407e402b8bd2370c2374009801218bc35a86b70de9002e2ac86250bc5002600380010012079400b800716822bec0178b670d761ae435a86b70326002c599805500560e5c38d87191b46375461e821f1c662e445ce8035008a150c5c4856d190500d60038b410ace15845be8367173100ae57d856507862e42005cb67001617dc0ea400b800e2d0457d802f16ce1ad45c480590016) (ReplayFast.packedGroup 6 0x6ac55f44b786d2322a0d5c1ab126612dc3878a7709ce061436b8d4b0a76272a387c9330dde2af43d38253139514ee2e584e7061a1ccc14e834d0c9216f43c487610aaa271405581090fa228c225bc1ab126612dc53b86ef0e1e1e1c3a281850e621c644bf44b7835629dc499830d030a1c6c1a687890fda1d842738175021229a405584b70a761fb458285bd195219243e846f986360d220d5cdef03562aea379c32b0de5195e19386f8835729dc0d5893304b2195c26d873b9a96272a0d5ca770356195e19389f8835724cc32b830d0d4e150c6dd834d0c9216f408487890ec21554055845f03562ac232bc65714122a7239bc4db0a22367c38647319b7225fa141c28313111cbe05980b113851cae21d8daa8e531fe456086dd12fd1b5e19583291311120636b838286af0d5c240411386ae044a0c5c35703151c1e1ab8706801b0d5c00646ff86ae1bfa38fc3570f811c2e1ab870a8e370ca4193894e8e3334545604657940a28ec4f9421789be195c10b470f8816297c50346f9864a278a379c327140d1b862168a9c8a772af43d389ca83ab32ec0ea44b78f2628c20c8c1910a750a0e33a8960825f12dc2bc812f05051b5e00984568beb0c6c0d082650be9189e1958d510c4d07c63c481f08197016c06586878ec21fb4343423b8f0e1fac1a586a904751a1e1ab831909ce27140bb875101ee00cc71344a5861a09346a78dd886b30dbc5e043578d0e1284453880d06ae12941ac854708961a1c255887710d20c2c6ec82cf064a1e244c58761111a351c0848e1311050d661ac86868da31634368435786ae22fa252c4a5030d0d6625388a086af21dc343835906ae30843c4853e8da336b415886c180e6148a357c30b1ca51a5e19482b48d2b114442042cd84be0b3407646938896143424a41838d361b02047c50b011e060a260cd6d09821e1a346c5230aae01cc05280d101b91a1e25288ac85830d0c34482c0879f0f3c37e4667861a37622cac343018913060dd84c08b0f010430d44a5894a21da2b6c3e500ad12e64a385a8894b12e4252888284cf1fb43b089c504ce32a2252c5950952128c45088a70ada22e427384a48adb14543768587117d129625286490ca215b2331c5051be5196e042802706ee11ba31bc66318ed185e0238d648c27000426b4601872a3714293800f070117e61c0838a8bef163414d45f38a520faa2e5cd7d05a21daa2e2c373141d151e0a8868913bd12fe13282d50eb111761b585470c9236ac25f85bd08ba2caa25cc4b90b2b0614413458f859e1c5225cc4b90dda22fc43b85150b0f140c19b86b306b20d5c31487870e8a1fe43b9817b0662126427081250cde229c6f988a0897322e443b84b90a0622fc28084af10ee0ca437788a71166203451d87330ae622343248db5114115ce1868733069a117c2b9457f8d12125a2bac7870c5115b61ad885489730ca418686b106b20d5c2738b7f0971155e28584648aa327f40648980806b163401a454d81a2060a125c24b0a9336842d5454789de38fc65481090fea1f8c65a45418b9a015a29ec4ed0da5147e55389ba85170cac18684db06961a8c354828b1555092e26c851e8127170c1254015802a024a104c01504110b7600a82dc872f00541cb416f802a05ba044c0150111005e00a8016835b00540d642e3802a0b8a056c0150159052600a814881fb005407e4219802a0862069c01501a5034600a80d0812f005404b4537802a248a047c015011d021600a808480ff005403f406f802a01ba271c0150f5d016600a805880af005402b4027802a009a1dbc11f00d70edc2668e128073117c01c806a8497138c14e40158a6e095c00a850f0a7908ce1298320802b08cc00a824a8a6f005429b824b849621d229bc5370a7b005437e453784b221d4405884b0a6e13746a6883a8a6f005412588aa89831fe43a28503098205ea297c28b1a6513063008330802b005440544b389e61b4a0c4c1a70311120602d80990e5111de3638476887309ac3b8406b81ee01aa204c3f70aa206743a785ca846f142411b43b789de18da10dc00704350e361d8838c874b0edc1d24237828a29020cbc197046d100e30b84b2879f0d04260438b89d20f3a1aac31d06a906e62ad8dc8832710240dc404583260112153c5d1184d06be370868e8317062c0d741498d6a052210cc58f1ae5068e16c81a283df09b432340758d6a01d20f3c0b30ebd06561a0830283230c2c19484fd09620d340738d5880f71374010c30b152900761858dba802b007400a82190df5005612c8014803b005418f86970a8d005600a8021017e0072012c16308dd007643a81910a8e08645a8801d0d6a14dc2978193002a065401285f303de360c182831d0d9e1b2c20181e7069a1e243c687610e5a1c4c153843704b601ec21c838b0b2a16a430985eb04a2213409186af033110e60af8523018e03bc058883a80f701ec6ef8ac683cf064c0cb832503ce10e42c38834880708640c886fa854f167442141ef83de17ca0c8c21911561bac43a88bd065606420f7c32310ea064626e8d4b107503ce270811105a209f200ec01d0042151c0f783430a1a03cc0af81830902151c0f7850d0686086434b80f302be060c0f082d702d217cc2b686b50a7a14dc2a080211506110c1f584470da21a4c244868707ba221a079c2190a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x244c4948401126d019e01484dd00fe112c0338909196e021c49c86b502d2142c27884d7063e0c1c27d893b0b2a151c052891307e619b4192858b04be16341c8867f056a1e1c3c480850e3202ac3ba812f08e1021e183865105962edc336891306561a2449d407f805224c44848e710ec21e2465b80ef03d500a60338029010e0304076896709fa137407f87610f72144405a8437086229ec03f8a7c81ff16ac6928a6f02123862076c0c1010e00a403380ed14fa03fc05a843700fe29ea07fc02900ce021c06080ed14fa137428780ff14fe1bec125807f14dd03fe225866d02d21ad428584f109ae0f8418f8595015a29bc07f85ab0166283c39f836307f503b66be84310fea1c7453740c180520f12043ca1d0053019c0608437085a00a40c8898112ea25642e5898300fe1cc2014c0670182054404382d10b9600a439e87610eee1e242be89a303d60b7c0768db504f23862076c42d1492151c3234029889605a42168d470212386432b8aa309e204fc12a84710dd600a2043c42d086e0b442e580870ec21e240f582df064e03b44fb82551569021e26e850f14d239c40558ab515362adc09f86eb010d054603380c1086e10b426e8a2b146a175c0a88789094e1d845178a69015637c20a8c0c1086e28d41858dd9142606542928a388183143c0608186810f177c2798c770df62f1c043843d083e10742718210818305a4033850f0bee030412485d5049213740a88acd1afa10c43fa871d1549092626e8151094e2ae20a8c4fb0c3a268a060c50b02d2019c35b8595055a0c7c0a8844b09e2135c052813f07e619b42c68391015a19fc06e80850e3207d45078373079a03040b381d704590546156831f0bee142c033871102a21a2410686eb092a125c3968451071e1c6436980870492180a388c711094e2942388c2d1063e0c2c26e8325059a097c2c5898b056a1e1c3c4878f153602ac3ba87850bbe31dc288812f8c9204ba156c50f0bee137403387110a8e0b443ae8a59064a162c4c5878915461d841568e188ebb35f432884310fea0b2c524871d8e8216aa388c50b0e22083431086fc8e231c4455b82cd14b11c461558651059629422fbc30b09ba17dc54a8a388bef019c2fb8a370e22112c2a38a13064a0b3c336898b015a28aa388c4a7145d17de26e84a7145e10c42a38a2b142602cc19282cf0569175618f84f1027e1bec2ea825500521b4a224c689058510c66da871d1c31019e03384ab1249019e2878067030d0da606489e6832b1a243ae406784b2143c033844b024e165437d40678e22143c03386fa824f04fc285866d0bee124a033c7910a1e112421880670b2903c60cd834e80cf031c18f813f0a1605a410182310cfe1a14344829b0e32124c25e84cd08a61b4c15780871c0619ac2b484e3032a15140028c9f0832014436289ab00ce0da41d282c917e630e409380f08f23143c37e4431886210dc547478b920a2474155891e8ee71dcc49f477f92161dac4734773921e0aac4a0477182d636c23b6c7190da5174e2e980bb004d10ae49b842b1251065635b81f503291dae19481ea8ed31c54474475d8c4231ca3acc0c913ed1d4660d8be501ca31823a7cca703c908c624b8c730462148a39dcbdd17c2182c5ef40ff868614240bf80a504721a4c1f5820d01fe23c211cc5b704711c6e33f86850e3206b438d88f08e63129c4be415382a6052c013464f9502288c3278a1e8e5f268c484472d897a383a394c921128215c449f471b85f22b6a379c13904211b862ee85d100ad174e2e980268daf353c5554657886e10b455043b3871e16841eb4287800e0a1a1d2cba7074a0ecc67e4647885a2a922a6c33f0a9900a635a850b0896277c2ab865909ae1634347805904ee0fa4014463d80aa135a2e9c0610ff510ce228864680470514011407b828601ea1e2c4a714e9070e1358074816b10b4537407b8272009a035c073004d00860d580210de229dc03d81ab126601ac05a86d70386096c18589cb15820d346a5897f0f0e12bc3a287f90e5205f40bd86e90bd6031c092866f0cea08a452941c38dae31dc1858ac1069a1e1c3c4897f0e8a1fe439487611cc6345419885eb0c7a0494063866f0cea07f452987ef038601bc02c8a311ce22ac2077c2df01d901ee53b8021126601ec05ac1ab0dda008203dca9d0e4e061436b406b830a008655d802114ee24cc1e2832b09ba1cea010c0b5035601ec53b893304aa137407786eb0de6174c01084331516007408484a700d62ac2258c30b083501ee53b83c512661b8403d43c5816a06ac077c6eb158102d655d86fb157a06ac4998a77078a06444bf84dd016a12ac25389cb15162ac410f8a9f05a228c205ac4dd061610dc3978a690e7e1d84396878901de0d3406383250a4604f44d480b514990f1612989331b0a2af453b8933078a272c26e8d4d13f10f1653b893303560f14258865715390f162ef89f909ba0c2c193801d069a04243c4876114d202ac25584a715162ac41b583c51c25195e39383510f7a195a258c71b09621c9c4bb41318262269400643ff865613746a540b5861210dc26c80b50b8e1d3c3eb84b507fe1ea438b876d0e611d3e18487b90f7e1da438b873191da0b846b646418c82040c22b47198bb6173c02b42798c92042413c470f98fe162a17ec2fd066114ee18881768357) (q (ReplayFast.packedGroup 6 0x9c0458c6486130c24495438d84ae143c37d428f9c5e08b2031c39b051e0e340314521897a14820d2c1a501a5136e2d085a500ad0a5619f81691bd201bc14a41bd837a357a1b4c3690925134e03b81f68243112c09044ab870e274224dc0f702f510de4c285f11301071665381c4805300a448f831711dd0ede06489388197154c06543358cee29920f8c11b02cd04363b081f081ef016c07b8174815f0c5462080af02ea00cc08642c18a5a015a00ec01d1859062e16a81450d160b0c2c88496803b062c00e89e6847b14cc73541b1836208f20c5c18b003a2872138c64504e10a9605980b1133d07de3688d7118e5062e00e818b01fe00a40fb8595018e1374100c91b14f626c421b87ba83ef165409f89f50052143435b81690dd60b940fb868d0d4215fa0fbca75123626c47368a7c83d312844fd418b803a246c0f4818b14fd07a648d8a7f0b3a13ec0f489b10042131c2558647094e299c0da8a74831713740c541e989f626c40f484c7054a126c24f86470b7a29d41db8a6683170cd453d418389a60802060c2cf142102b60fb87fa803b00744ee80ad003a23fa056c01d0306167406086eb132a062c26e8d4b043e131c05682c909f20b020c5c43713f903060608994830700742ce818313fe136c4ca8d4b015a12fc0c541838306030626e80c08307266426d89990306266a00ec01d121200742ce8708831712840d5401d8316007425084a7004201fc498418b8b3a00740c584dd094e35344e4418b80fe03fe250802081f313ec4e9401d81fe167449c830d09ba0c9c1a686a70f1219243f681830ae6192c2508021027e187429184bf018e0c34193834d0f121d843c386a70a86153c32486b1003a29a408480330cda23dc48a81e90b8202bc3d6857901f2062a336c44b0732151a30ec7290cda047c2258399125d03fe07f859d8942187207fc32706160d343c487610b3a136c2b980ff1636272207fc4a101fe00822cec59d13a103060608d4a8e1313746a689a085830b04010465b89de196a065c32908161e1c3c4874502fa032c0bd45538652154a366c5bd0e1115b620e8c3706ea15b234ac321060508c634a82310d991a561da83c107862f4a348cbdd075e2f5a2abc04b070111d60b1847500490af617982f905ae0af2256c69104ea16342ab426b84d6045c256413186ae0162086c10d0261171601380850b8912c627284b0822b045408d80268aa7139c2a9452f85ba1a52197c1a3004d063e167832e831b06340c7857886271944189852e8e1f069c01344f5865613d424c45af8ece0c1c16885ae8e1b13a4238422b863208aa04bc09708851b5e33a870e8da70c7c2ed855b0da51b3668283bd17b907d62818626838707d419c81c287370a3c1cd435787be160c1ec41139cc60d5c68a40f781ee044a364c65105a2399a357c1250cc519de3cd89ac86bb0b4c4dd43098f3623da109c21306b90a2e0fd86ae847719dc4b24183861a0cac145823b0f121fe43f6818315550b86192832912b9083e2e383090d5a0b8410746af867231e205bc0b711b113663b88026841f1e6c05b820e82b713640ad466d92821c3447c4669816619822dcc5b907d507160e284908cc31e6c47a4657816602dc47c45b98b720c0a2e2c4f10b89191e05a891a850f0a1c49d424182d60902197c32f0d5d10ae32b842a81db0ca4076461d8052008215fc339057d0e5e2d883968bef0ca472842a5862a0a922ebc32706560ca44aa45d58c8e24ea2c5c79b13610d5e07b8356896b0a642de8afc82b71cdc38685c9096a056a2bfc91b14fa29bc3c189b08a8f24a42e488f48a5b0fa456b4311862219a227ec07b00e6124a279c58309210b364988913059a24221b4c369092d11862d18056831302a40c4822c88b3055c0ae804f00f5072e36685cf039510e60a2857e88631adc2304401889614b21fdc38f0b02125a1f9c4bb1bfd0836284820c87c3114420943c58a5636421b4c4510d1d0d8e2c6827480d301a4036846485bf1a0c02b41ef88a207ba0e2c1c509250b2e6db81dd0585052e0a5843883df1a0c0f742ad956a28d41668a56805700ac2384289819227fa143c98501922802047c01f00262b14047424986060924157849484f338dc248425f8a4e365a125c4d10493133c510830284630f1c1dd8bd083f3142c09f854c8053094c12c802882a3037c2e9407f89e21162030c36912cd00a6014850f030e2d4437d86fd0b2a01fc287806080ff31dc330806700fd018601480610a1e00a437d81870b2a2d4437e86fb00fe049c33f8685097a054438c81f9035907ae25e8b42836b047c70c419587d2122203fc3430d6e04fc118807f0df906462c6858107b9054609f8127046212f426686df0d0a1c642dd81ac80c3061c09f89f50a162d4418d8cbd0dfa1bec5d4859505b201fc33f86850e320b9464880610d92198438d81b505121df2030c2e506362ab425e84930722327c03082870fa101fe09f831b18e61cb424b8b8b0b12387c6b7807f1559019e36f8066825f112c24880771be503fe225813f0cda155c077cc65012a0772076c32b064a2592060c32b064e2802056c325064e2782043c583092d01fe1448c9e80cf0a9c16e40298052246c2878187005232dc484807f08961374043893900ce19b433780ad12761b5c39740ad889619b42a380ad0dd6) (ReplayFast.packedGroup 6 0xabe2ee836d1bad0a5614a83c307820ea45ec429f85ba0fd214ac691078e0ec468b4097867a025a144c2e7131909c616a8cf684df186c1bf8d65096509ae13387888487140424d41a584ca069431141d585a60752032c06503890536293814c847305ac26584d102da13f4013403b8076071211bc4e70625043608689c4843f0f540208382803b00745434173862a05ca10cc3370a06099c3fe8747066205ec33786ae840b1d4c70142018a360f7a0d8c5e90865051e04e82048277124c3e78494821f1a2409d410b8d0a0a7a066c6b90d76015a05cc6611251026e273830d0d62280c15a8e67028e1e1c3c4864d0caa16fc2e1876f031a1d844e2810b021e09ec2bc809b01721c8c37f87010e3e03342f781b083f7007456141f986d637dc363846c83e31b7c29682dc83d307a43f38cf10d4634f20f4c6490d361f9c3548cf283af1b8c34485968397007454641c5803a24d20e1c6530ca22ada032c01d00c906be19584c0833702545e0403b803a00ea0ccc501061d03fe35a80ff026906261c984968283050416b8b3e8277054c24a413586360b5409a813b04ca37444f2870e819323a4064895282930a240a4417f87ca0b720b8c32903e1034619480d0803b167400e415b93fe0326064898282930edc481413f882e1fea09eca9b07e22ada017c02f0cb504ee16a8170824714ac29740ff82d6070a07ec10504e102b605d80ac81f31ad40e540ef85f2062206ec2b101dd035e26f857281ab2adc3c98a2e81a710dc4a640d1864e254a062cd291a0a0fe460a401d803a30b205ac1250475028e1688a38805f05b4017408f86562612027c33d058d00a6091816b1b9d007602780290686143435b821f02d2007407f8595027e08dc2258493011e0b9434980730d1a0abc06e8431014613c434a404f84ae143c37e80c5018600a428686b7043e05a428784f10dd6111c02780b506e6056c06b80c701aa034c068817f18e6324c135844f04de135c1f58531035e00d442682c90856007426e8201069e1e243b080f90a7619a449487bb137d03e651a8a2b041e2682078c58b14dd035e286815b06861654563852309a603f41ee81fb128e02a456783e900b102d610f80290dd602d406b844b024d035e014821f018a13c402786eb016a034c63980d701aa0214078804101a20e0409b8caa81e3008427c80b5018a213416481f90f7e1c5c1a781e881a7143435b81690472135c227844d01a20dec06940b5818a10ac2878447018600a400e8595158e148c010813d02be13e40fc87bf0e2e03e4636849f0335013e062850f00521bac223821f09e2013c05a80d501ae0214200846f02922f0205ac5950276148a027c21f018a13c406180b501aa035c042846f089e0344048884d03ae013a05ac21f0052031428786eb088e10ac00e8595158e148c010813d02ae134c27c847303f2197c32c87b90f7e034c3b0871718e632ac05a80f10669031610f8029003a143c07f80c50b29056e08b81570a9905262278014827704ec0ae8bc081f3246c484857d122502d66c983a4805f13bc26b83e70cb500a610f84a10042142c09f8df3005e03e40a4802902b610b405a83ff137d056e26e866f09f614443bc87b90ec2131c10c4029805e087c25080210292137400e83110a1604fc6f9866f01f200a449c864715561ff43f685470d8500a6017821f094200840a4850b027e37cc33780f909ba1de401489188293087c2508021005e00740ad40c5818a0524225850b027e124c093807301ba07146da83e7013a335c0cc41c5818a112c285813f092613bc093807301ba0dac21e8da8818b112c285813f09260cfc062812700e6035412141498896142c09f84931be616340b486b50d420f9402c8db51ac2049c2098bc305ce12ca07cc02f0942008410f85d51276007407c814902b7142c09f8df30896124c0b486b509e212240ad827704d6049c03980a50b89056e285813f1be6112c24984f1095a11c4236811d022e1f7c01a854d1c8207140b181e481f303e414a414981622a940ad8acc805f087c25084ef003a0084285813f0896124c6f9838d04ee09ac093807306d6384c6da865b005e05246e483e714a90e3610f84a10042142c09f8df30896143c2568db50732049c08e811717861534173825b195a1bda14ac4dd003a23e44e389a70a921442145c9af0b8626d2139c657125d090e0428e12843f129c53a84a7003a24c44e484dd043e0b44517423b85ae245a037c67304750076139806f0039060e26a818282fb1d14358817d031a03da037c06f185908664da88ef13ae26ba0fcc42b0c6107c6192896283ab09943a641bb867206ea0dec0ed069906ee0dd8440834b0a4c0038170832f02cc058894282e309944f28115026b05b4145406f871a01bc4d5833f0d6e05a42878ac701aa04d418e8091048605c209ac06f026a02440fc4135871a01bc4d580d5022a143c1e7816514c60244655839b1b4e397a037c38d0afe0b6418e854303e2153c2918157026a31cc2fe85fb00de0a5414b8269034904d62918157063a32ac70e8197026a29840de806e826b04ec09a833f02d203f410c81fb03a9065e18e850d067e251c0cb82948aff143c6f7454f81aa035c08a884c8a87099409e82d513ca148c42680d502290f3e28683ce83e304fc0f881f993ea07e21cdcb3501fa))) (q (ReplayFast.packedGroup 6 0xe8c5ed430d87620074681430986122f441d88cfc861300741d18bd68103020468341fb998a0e9c66440819a320e9c5ef40378b4600dc0fd855d0ab616942938081072a0e2c1e78ab4810302042ae85a50ab610940f081e304ee0f0c3548bca838b187c1c340818b4a0b7a01bc5a504d60f1c49485a5078e00dc212855d0ab2107448d830d078e02ac0e2818511ca2c7c2aa40378b4a0f1c0e285a504d60f1c0008425123615742ac855b006e24b427686d306961bb44798907125e082c3c487611ce219ec184838b004100de2ae85590ab6149c1f981eb0fc2107426a83e7127231dc1a58b2f006e24246df89310ca60f72029c053010111c6293846f845600646df4461954626fc4ba855314dd0d9611883650839116e55287dd12e90d966d285b300150b961b282e487d7146c11843df8e4a264a1dcc3150ad909de13b8d1d17c60e9c68543ad99620fd422140a7814e135a1d0cd29075e3462188c005191e00f45e8427784ee340c1d68bd484ef0ee41d0422b8a520dd41f54127824e09da01dc4bd028a12ec01d849509d60b542748311092608ac28b83df04620bbc0a282d51b6e076c28f43df807605141ef444782120be20fbc4d30d8207da21ec51b039510de36381ea886b119c3d54431975e0ed460a442d885a31641d48c54885b0e341d78c52885710ac351869b189510ae63386a9189910a61d783bb1815109e60683bb182910566868d1f074e2f921d0cbdb07422f8a203c31b034901ae274844b08ca01ac26b44018dbe130a1ffc5050d410ef600783828673065c3c342e584d60312152c3bd054907e61e381f8821f0684172401f8026007c229810e826b0ce409a43f983de0c521f8cd190746341a0fcc3650c2904c62ae8618811b0dac35a81f9005e11b41f2808d02610f8e02083b687bf12f439681dd06bd0f761ee83a90746342a1eecd0305be347211fc4e9047d0f5616f8d10860f14141838464877b11f423d8ca4873f0e7c2cd401d877a00721ddc3bb00390f4e214801c879f12a400e43c7886a00721dcc3b900390f0e1e1801c8783128c00e43b1876200721d7c3af00390eb61d6801c87530ea400e43a7874e00721d1c3a300390e861d0801c876b0f1c00e438d878200721b2c599003909ce32b8272821f142408741a585aa069213dc4f104f5017602e838c824714e409141ad845606b21acc4870c81087e2ae821e82171424085434b84562ab2057c4e1015d03de18c80f681f3177c07c42e9801e0d62077c2e901dd0b8e06682e2864f31ac6ad8230860f13a4282866308962ff42c6846f1b7e003c18140c98292032216fc3b5003909e66f9844b04f10b4e225812f1be604e401742a59a4e325c24b847f0041054e2dc84d6827f32646d6815300ae0f943b8802703fe04fc296415383de1a0c618821107ce054a14ac5210b5a107c24a83e505bd09f6242848b082509ce13989c683e731b40f98ad317d909ee32c8c34846308c41ef801c84d7109c00e422b89da00ea0f9c0e901ce2eb20e5c3dd052a0072031c063003902961b2801c80d7029403540cb89de139c18c87610fda08ac0bb8b05099a1b3201bc037080d007600e8a668133112c3bd401d803a2a4c0e5818501320c9c135830b069a1e244b880cb004207cc13d80d7151109ee1358a9083e7072c1338a90819709ac185809903e614040cc88070196249a04cc09913d507ce0f981cb0dde2a3a121c34d0f0e1ac40c684e70b961e243b087450486265a04cc099152207cc135c6ed0395026635e81cb03e61bbc13d81790131098e1358a0283e72a4c00ec92503e6007419584e71a9626e20f9c2a5152100761528a91003a2914273832b03960b3c2528e6704fa1c5427f8649021200845fe8a88803b0c34492832b0396098c0f9831b04ca14943c387890ff21d843f68415093215544e28b0519520b2401080ab021216f4324817d04ce0a6400e8e57099107ce0f98a2684c707cc1318a3504ab0b4c2fa41f386561b24152825503e625ca12ac2a504c62a5c49283070a060c3c12a89ec854b072c3788a8f04c7098c13dc1cb030a25c204cc2530131098e18582630a060cac29f87870e8a1fe45ca817b06621b7406381250cde17ac11486d71489098e281862713d507ce0c281ca832f140c19b87450ff2398c36d8d33024a19bc3318020826b391c09a401d84c225bc1308185003905f6186832b06961e1c28185f70f121d8438a84e70d9205f202fc2a500bd02de0cb80b711c504ae05980b1138102664b88a9101322a3a07ec0fd0d2904a672b8c448133154c4dc400d8aa6139c2808329061a1ac44cb8093069a1a0414e87330f0e1e242df8745031a1d840bd8555025604a404c8033001a1a1c3858707033207cc1f187630eca18e413d8262876f0e046ed837e874b244448e891f07a624121cdc3410a0d0c0e6b2856709c6119c1f28380842f39c46c5821684db0e6c51a41b1828a1a0c1368df303610ace21e80950565029e0538302856b138415a439b8ca2194c56a4273840602c4139439984b21f7a1c9c37b0bf10e362bb8e0886f70e2c0258bfc839b0df446181cc867f10bc0598bf4866b167c23043158bb21502189c0411c0d0c46382837f0082059a17cc2d308b50b9618d8733053a192425a42c799ce0b1c67a861119dd0b1e67382c70c1e33b2163c60d19cd) (q (ReplayFast.packedGroup 6 0xb1629e80648587198c03242bd86b601920f6c1ed00c90aee1c5806485732ff403242b79bae0192154c50500c90a8e274806485431bc403242938dde0192146c6ed00c906160c28064850f10fc032427388760192138c51900c909ae28a8064845b13b4032422b89d6019210fc3cf14e108061e78a74838f0b7c66c41b38a3601920d1c39b00c9067e339819e833b13dc032415b993a31c40ad8d348307149c1c1417f92961e9c4c9413f807a068c494406387b6018a044c559011102e621e806480d70194282806a816f00dc2d440738d6e0b741694053801e3522022c0731b7900ee070817f091100c6229835e80531bc43778257003e1bdc0248633028a169c04a8e4f07d60c4c014813f036500a60a28049003e1bdc2d3809507d60c4c28c8633039626cc0e382bb005200c46e1828d007500c60a28049003e1bdc31989b30b4e02541f585190626072c0e382bb00520adc15c84830cde18ac31082590a0a0614029804506da030c01880b680a7169c31980950396120c12c848900a60c840c1815280a7169c31980950396120c337825906260e444d980dd022a0f9c05083850a8a014c35280b7816e331c60340b784e602dc3ee840f19f61ce407380b880a718cc10080531a7634b465c84091839014e319860900a60e7c2b786ab19f1014e02986ab1811014e3e682c50f92375413980b7190206742078cc3178a03a402942019a6234fc6508d3717ce0eac60f40298a0a08443318495099e11442298029086a2a9c3cb401f8dea0b5c02486890dfa0cf400f8505028a11244d980950f2e0c4c0e88200834709ac01e8936830f34b41dd8d0a824f32cc1fc404980ca146c024405187162ff41bd85050002049a024c1450092125c02881cf039501c61e183a905be2f3a028c1450092125c337843900a207bc0b28091011601940c28d7f06be068c229802700e204a467d81ff078e061c472891b0ce224ea0ffca35159629ec0798ab4830f0f1c65b415b80720012038c15b19f60e341d482df00e21aa4691415b82b61894296833480e3338410f8cd8809305140248165059501260a28db700e236dc34584831b7e073c02441278e0a0e041158cae80931a2409381870a3208c4345805103de05140ff825905ae07940b380490fbd07fe37a81ff063e1db20ffc25b05ae07941b387de839f18bc094c0371b2501460a2800100ca141428d80510cc604a423286830d1607746df800f037e380c3788e68837f08c4181813d827a2e3c1da8af4827b0f0c1c68af880a3051402884971b6e01c616b82c280a3014436580650de2146c3458e0300e207746df8231001e09ba038c06500a21bc43458e030d061b2c36386ed0a3606140a2835f039613340b081c900e210643358569027a030c25b842d04a60a1c1e7897d0eb224dc485891d0b5e240209ec1cb027a08b40e782bc827b0f3c138812b126e0b94494405180ca146c2828001028a17a43a981bf02c21e74038835f092e0bb418d84cd08a22cf4177843500a207ac06181ff079e04f2138c429084e0ea4609413d825610a4213813d181d07fe49488f50b920f3c49e41bf8bd20b54032851b028a059c7248231037e0bbc24b41c9808209ba0dfc55b1b6e160c16185a90de20bba0d1c2d502c20d2414b82e703921102038c2d504ca04a40c58505097e051413883491ba235540e489bb0586370417986830e062cf402b86f10c0a0b2c03885ba8253141416a8145023e1194165827080771a2c16a8265028a068c01d835d05ea0bdc09f8129023e0c1a094c6f10e0604a40b0862f07d504fe0a2835d05ee0bd4282818505aa18cc4d985a7012a047c10081e50396037c702856b0722188409f403b8d061bc416a8265028a00ec4d985a7012a047c10081c70f560a4a01dc9f504ca068c0df802702da0ae434186f10a0a0b54000803b1c5a029c0ff844b09060cd4381812902c2018a13fc41f0a42107410883e502de0d7a13bc3250b1d098e19c89a2845f00dc25c41fb816602c44df41b78b1e0b3c131893083670e640f2419f89fe0cac6a886e882b700dc30c4153814e054a07ac6b70a1a135a040c4eb06a501461f882df0752340201ec3c707a62a8201bc1d10abe00dc1b0800503c215742ac855b0b461694293805119ca341c6988cd1007a38cc3a5860701021e7414d8bdf18b6389423d815b01e9020601b83610ab201442ae85a503c60202028c36103c200dc2af855d0ab6168c2d283b11b1a0cb436f822f00a206cc0cf81fa8367336c66f81e3074d067e0f18277082a1d2c151857b1bc501462d183b1065a08bc6c686d50dbe157c01b8361000a07842ae855b0b4a149c2a2879d1ab636fc71b831108f2014412981b703661d5c3ad8dd50f0206740cf827f19d23234675857b0c6a0aa433e41b79982334c34e8cd4836706cc0db857b19d60a8464e43b18abe00dc1b0800503c215742ad85a50a4e15141f9879d053636fc71b83110762109423f847b188e31741df8c2e88ff00745e4447b80ba00745f04425998a342402e8c4e87631d5c6ea819f07621d5c6ea8c390406067c0ce827f003a2f3213fc27f165e30621f9c0370aba16940f183088763374c66d41fb83f6078c5e44277800a0c4413b8e3319b6337c1d3c3a717990d862d2851b06c1056e36f8d8c80c3056c03087150eb225f2186c30d17aa) (ReplayFast.packedGroup 6 0xa440d385d3004e328c0c080a6805f0aa4044862b0d8e1bd435b856108960b4c3428dc913ea06d4090802f02e201a40df40898c5600ac049808908ed024e0498a6f0126246c2de862b0126044404c802b0166044c06180e301f1044e60c86a91809038e1548093051a29fc05985bd0c56002c04c80e3143a16ac39c873f0e8a1f740cb87a51cc6114453a83fd024a1c641fd80a4822318ac0498099005633ea04cca6f123610bc53d40898d8e04cc2f38089023e0c6c17d82210521024e00585bd012602642b2832906160d343c487ed160a2a8a04cc093001618ac0c2828d0d8e1b3c04c8aa1055218a43c3845b154a112c36b8333153629244f880f3034a28aa04cc0930aca002a049c0930c5602644948937041e23d42e782a90d8e002c01580e30222044c04384db13661144084839d0e721d843ee87890ed6243a089c157028a0ae4166411183d219bc49d8cb70ce1038e2ed807f00561b1c71d83850b9e1b3c3158469034209a414b805702c2055c1d981cc812718ac04c8929126e024c49d4099851a24a4005832909ca24e429a81b7121212fc489408985520262005c18511ca044c0c28985001606142de828d12ce022410b89788113085c27385cb053a255c25f82e0801706144b3826f022606142de800b11d60a34474845d084225f4088827711ba12fc46f400b84de08ac005862b05520a042ac8299032202241c887550472125415684d706220bd417f8d9903a209741138251098a08240718402855b0f9c0c981db08b108e63158281001609bc2ac829903221d541c880890456044c01581850b7a0aa415881670006135c1f383e5032636f408a82dd03e60b444ad4003800630ea0c8c22b055212441ec8191080a105c1b780cd0472135a14cc2a902ba0f44249428184de002c0898185130a1adc04a82a90462105c1b78413047308e456e426f8552002c315800102e20924136813d082608c2136c2a903ba08d2124c33902ba072a0b8c2a9016e04a4279400b830a112c0b8800b03cd090613b88de83cf0f3c4be4171830a112c4be81130c5616f423b8171130a0a344b38249042e079c4bc4217816609020f3c4e10842079c10b829d0212255c37c82e0849323a4210821704ee042446e86f911bd09063af898282e3179c146899112da25ec107894a8017002c1c7862b08a20c5437a844b0dc232cc24184d1099e12f401582a903d21564201803b04b5002e2298451022618ac0c2809507b2072c20b836f02e2050c0a2848700f6002c2ef86e10ba61bd4085c10b01bd002e225897d099a002c14688eb12da252c112c0ed0675002e37a800b199616d47008181015105c604a8185089625f4228862b0056059c12f81090dc20c5437a843902e21b94474417189c21b944b581711a9625220fcc3250675044e0c28967030a2394089862b030a260c3638981065616f418587270a4a25d43c4878d0bbe1d84389894503f21c846da897c82271b5431586bd0de900ce019811283ff242c46e890d120a0ca406b418788960cd206ec187071a0f5201ac33d006a0b0a02fc1e504ae329a015c62b02be037404380dd02ca08c4015800100be04f4202831f0092070e16c82cc81bb0aa402f822b02be058c0b2818504be078411881cb00c210142b1841706de0e4412080cd004e05b4209848908a2015c10485b50152037c07086f4805707840b1805f045600ac36382b90d9e0a3435a815f02ca061411881cb080a105c16c806104de04f4244834701ba1d4421881d301ca1a6c5f140dd878e07fa030c1cb04621ad4154825f06de0e4418a8ca307c100ae030805f0456057c0b1833d0586112c06e802a80c30b640af805f0dea03640b282c9030a0b5c0f0806081b30aa446240618462105c2b18405039617a4154822b0dea1adc10481c30c3604f46ce848901b23804191806106c209b41e381d398b20ed45dc41c3839608c42b1820904560aa435b84050ee2105c12f839106de015c01380830b6a02a46ce80de81f3079c53e40938656024c49c405f82be058c0b281850552070c11686c70d9e0ae40e6824903a6158c70283850022097c02f871908a207bc24a8643068e03e414c8add0599017e0b2816302be070c124822d0d9e1b1c15c81cd04be158c70281d3051a07842f282d705b214e42d8868f059a0ab4112805f03f6307460c860f1845017e02f8281000a30043078bfe80bf04ac329805e85030a045fc869f17ed0a0622f82811459089621780b3067e00141128c1884bf0fec727424982ca0784118422580722fea0e6c22d039a08c4043c0b70252021a04cc2a30131070e16c85e704a606140b281e10462158c0b1813305720e141a38013113217842da825f019a179c0af82c9003e089416682a915ba0924191806106c209b432781c306a228aa1b0cbef18be03ac5dd41c786c20ea40e3436199b60e8c66f406580ca0e341d78d1a80cb34841d48d2a806300c4032402980520192028c05100c90d7e1f5806484c7098c032427f84fe01921aec72b00c906de0db806481030204032435b86ca01921a4c3e300c90cf66bf806486730d7c032423f847e019219acd6700c90c7e1ff8064860f0c1c0324197832e0192188cda500c90c0e3f0806485ef1c3403242ed86f60192172c3b700c90b2e1c98064855f0abc032421984320192133c26700c9)))) (q (q (ReplayFast.packedGroup 6 0x37c03a8b7301de136c30b81eb027e0c22020c6f5008201844b3897d044a2512020c04111c9010e317802f000e0aa41468051092e12440af84510cca010a028c28d0d6e27d409482d9136600d604a8143006a0f62021c1db052d00d6154848705de0a5c7028069091900be01580070236000c154816102ae0ce424b84bd099a13442288581192a0da4149808707b215740f882e3070a04545b98b2f0a4100ae0038003055201240a282d50872062c1328339092e12f426684d10056058408d83d90aba0b8c1c282950c5e1d3410a86051c8500ae16a81451365001e003862f0015001e003818702c208c2003c02b089609240058293054200bc003815d006900be154815f1be6163413a82d51b85001e015856708d6112c124800b05460aa40b3814302720514247802f000e123402682d302da08fc26b838f07d2015c32e801680230a8c11f813d002218f2017c44b005611ac0b381450016017c124402b88960924005800305760ae415e82ed02c60584015835d06ea012400b402b857205842258249005602141c8813d00a100ae15c8157089609241548df30b1a05840b182ed057a0aec00582a1054600640b68dbf06e2033424483e900ae06c400bc05f04b206a2005c44b05460aa4005801702c2055c08e8df3067a1634015800102e204f40df8489046211bc165402b802e055c19e82a91be6163408e8117023e05840b1800b054606142258003072202140b6802b046214741b880cd03e201ac24486f507d2028416280570bfe0c140f7802f03e6010c55080b3198d010e1548cfb013210bc0de845b0f0d00be02a8936805705b42c682a31c820aec0dc86b5032a016200bc00b0896000c15c83350ace00ac1b980171c8207b419e8581028a01ec0f88274802f112c19a802b06e60ae42b382a3055209241c783cd07220334017816f091e020c0b3846707d2005c013847502960a3413a402f8572112c19a8567005609241c780cd07220f341b9800b0546061415480030586057c03d816d08ce0fa46de80a100b2015c32e863f005e24dc02183ef00ab32dc16340438552358c1198152805f1bd422582a3055200bc6b180e102a6091c190821d03c900be1f78b170b0a039c0748551176218345d9402b88960cd415c800b055200040b88349047e092409e8011001e0154233400b88960aa40058e1905720cd4000817106ee0b4c124858d0f3a06fa005c44b05460aa40b08157023e045c6f9800b1b6a0dac04681b90461002e0ab833d055237cc2c6811d02c2058c2258003009200040b881bf027a36dc14d8231063e0dd41f2805700e6363c37a82c505ce0bac58a82510e9d000e154862b011200bc001844b1b6a358415c800102e2104c0b0813c80070224005862b005600ec14685df0006010647a89371276246c281830b0dae189c48981af11fd000e044803b0bbe002c0018125028a0182001c0430082022401d85d90b9a177c14686b5055208ac005862b005606142de83fb09b626cc04a812706d2114408483910eaa01a424a81150006036c171819303e6028c3ee87390f0e14fc0b989b08147028c53f40438082022401d85df051a002c3158049010e04940218061851a018452d8a7f157207e44e940619cc61d143a487870ffe0cc433a8629147d010e49d89130dae246a020c03b0d9e00bc01580410086072406e80610d52071a030c041005e010c01581dd03d1010e020803b0d6a022401581cb046204f430d827d0625010601d86b50112025472781cb0462018418a839106de328c13e403b808200ec01585590ac608c40b0815d0a4e26cc3ce4041807600bc01585590ac60f5c0e386a907b900ee044862b0dea010c033803b008202f40548de7092e0c440ae836f0262072a054c0890ba218ac04dc5890127094c301404181120aa403386b7005e0104104845113b2024a020c089055208ac03386b7030a379c24884970ee21144085807a80770224154822b0c561bd402180670d6e00bc0c281a31c02037c17880ad08661b8402087710076174c03d81888083022415484cd080a379c11a8583046100ee0218089017a18ac37a8067005e380419181850346037c10682030076002c015831106de010421580c9015207cc49b83a5013607fa054c6a30d522fac1e18d34808700ec044862b0dea1adc19085e31b2a16d405480d901c6012c0eb80431875038e31586f5041a0c840158185068e0364371824b04b60244128816703a2123c12440d98346096a054c2a9011208ac31586f50d6e0f943b8820d0b6a0c8406c824b0682096a01dc2a9011218ac37a86b7005e002c01581850b7a27d40918a6101b203e400c810b029a3654088803b01be0384243809501c500ee31585e30b6a365426884cd015234bc12d82a9011208ac31586f50d6e00ec6b1825103a20f5a088c02f0c5600ac05b8dbf1cc2072a085c0190dc2042c2e940f98c5602240178a610dea048c4fa807b004e03e43708067031103e6015862b011200bc53089f500f61bd435b80d9099a002c2de80bf0622186c00a80e382ce0424071842114fa18a43c4876102e62742071c4211271036604482a9012701a431582a900f6009c249839104da05c430d823080d308ac0b68d80805f0aa4044822b0c5600ac2b086c70dea1adc0178cb30bd2378433289f50636114406c81570286) (q (ReplayFast.packedGroup 6 0x72a047c3b517c500462228010811307b40ce8a6b0a41020e3a8808317e203a45da4087801229ea042c2a91c9e0e4406684d880fb08ac02b86e118f501d613e80fa80a30f640284063845603346d6805700360f94127405f8c5235ec527405d8b0602da026c329011d005e059897a802308c400881ca80130a4c0c2805d12ce005c02e8009009a017c1508a7c80bf017c50a8a730aaa1ce43a187450fee2e845b489e914860c5c6548d7d136e19242038a2480bf139c18c86b10a0219cc19b8237040e34cc20787fd0ffe1d84208874901ee05ea00bc05f00ba005c19b8a7e802f061400b80090c660a844b5845d093a25a202fc05d030a005c004863300be25b4150896b093211743fe87f112d1017e53f80090c660a8433983310ffa29f4065807480bb0a84004805d0616067a02ec30b0012017456680558652015202ec009009a0614185825904ae067c4c98955164e252a004c00900410136149805d00be24a4026831704b223e202fc04d002e0a4c1598084809b017402f818500c60cdc69987f9093a247433c804c80c7238427a88e680bf005c2d38633012a08c41b5892900ba0c5c026405d854224e202ac0d70485012e0b082f6808f015401a402b80ba0ea416f8c0a8047109c1c682df181d0076115841e802f014c004c259003a005c0048287000e395c018822b00060a4c024802306a61484015800f005a057c0238dc700bd011e00b8009050e000c00e8031000e008c290862f049100b6154813a80570124154838300f60f1424a4023808e2cbc51983831c1a02e2004c01d002e0024319800680130df4293837f001e36fc00b801d00fa002405c401d8366007400b8023006201446e38e3700561b140f08166804700c4118401d830e047c151844b08da005c02482a9003a09e40dc863b0b021bac347401d8546112c2368187002e0124154802d004600c435a86eb003a135c0ab8363042100b60c3833d02b2018a011c187023e0a8c225846d047a005c02482a90f3a36fc00e82310032050c0978287005a37242f98488802f18cc00b8007030a0a84149802312ce29d453e8a7f0a060aac1c38a1d0fd60b543fc824d147d008e14980170c66001c16481850542021c0118ab702fa2ae2011c6330542061400b800700960a4c04382c901120ca400182a9159a1384501869713161e1c05580230a421f72044c3290e29021e164897d1306021c1958714810f0b2438a82ab01da0b544ad404b8526012a026c25911e9012e3198017000e0b240c282a100960b543b9878b065601343b4897c809b0cdc6348e67127a03cc486404b8386005a014c97d11d2090447040178b4e00c431981cb0462005c0b381450052021c025804d00bd021e31981cb046215ac02f404b8c66001c1c240298c6600c40e584851c9e08c41548c4906da01ec0668068802f18cc01881cb04620a841548017099a133c2688451090610d40f44017806218cc118804b02ae072c1c88e4f00060aa4014822b06da03340348027022a05ac7178295002d00a601480310c6608c40038e0500be072a042c49d127d020e3a880e701d62ef203ac20714e901ce27384e51545008e5378aa305fa0a1427386d70a6a19bc33989f1149228ac01181aa80e30e84032860b1a2e11f464d401d80e20ed400e8b7a80e32be41dd8aec80d70db415b40619b8a0e5429383bc80bb30441d18c0c80b306cc001805387820082008c01100a6371a008c0590c02000422582a9054604f426b84710702155c007801080b301f41be800906fe149c1e581ca80ab078c028c0710611010e15484cd042216dc2008492808302fc06180a1060500f60d98035807a0e3401a403d807a0ea416f8cfe807b01446824031806206cc02040318366022c29b803d012a0124048815d02ca0584001800100860cf424b833900620e0c72b8d650a42009c14b809f01760f1414686e301f9010e04a8001011614dc048815d02c236fc18381828083000c01e809502ba0aa40f5826d092500f60d98161012a02441728187009205740b2818500aa010401e80590056087c1e78a4b059e010c66d4059830e087c170805919b6010c04382a100b900f60b0809501220b940c38055008201240c2803d0542087c16f838d05c2018402ec3cf00b901860c3802b04b2030c60783cf0255017655486c91459016616880c080ab058404a809105ca05944948059027e0a84494818700920b7c02e85e918d2015466e405d827e000c01582590186017202cc161030e0254024816500b2336c02ac3cf00aa245202ec2df071a343c1fb8c0e80b3010404a8049014a24540ef81e300860156167891c80870eec671404183c60254045804107da00241e980430f2a00d2021c09507da00241e98041011634141d187951a2d010604a83d307da00240018041028e02cc2134041812a0f4c1f6800903b2001402080431b6e00d4028c3a31a2d010e1f683bb018a34ac6678c590186017410181548083341401a81dd0d3e343201ac3af077633f2015c02b005f160c31780b680570aa4015802f006a149c2ae8e3102ca057c1ec8369052602da01ac02f005627d40038003055218bc02180410b0218b413a812906d20d2c16c80348083010c3178185005e00ac00380030552125c2488de7024a057c0ae814308a2010410986f50696134412983450c0a) (ReplayFast.packedGroup 6 0x6c02d80a0811701446e3823080cf068416c877c80af00bc118404b8d6e1ad40144011846204f4051801100ce022c1f280450862074c025873b0b12015a034c36f00d201ea00bc26b01310046135861280130024008400d802e0032034c26b00d102ce0048170816305fc00640af83f60032056c00904d608ba051c3c7001902760cc800c8137002406940838106003204bc98b0019024e187800c8123352c006408b84d638ba042c261001901f651d800c80f30ccc00640778e42003203ac54b001901c63d3800c80db09ac3ee406784d6104a032c0090ea9018e135849480c302c4006405d8166003202dc42f0019015e00485fe809f00242f3404b81ca0032021c009131d00f600489908067002451a402d80122a82014c0090de9009e0048aa106521ab4062401b8b8e0a2a005c0090015003e393800d92360614185800f0146003449484b1069a1e1c3c48761073a239449d80090ff21d1449b86b3031a00ca007c28d001d005632482bc801f24e4004800d125224dc10788f509ca164c3fb87170cce102c0078253001224dc00689290b261fdc38b840b11b614d447d400f84aa094c47e400d801a0a3448d800f030a03a447a4013801214cc05b400f801209ac00686b7002a006c013805d007a003c15880fb090a110c17382f305ea00c41af8e5700ea0a3a007c00f002600c4004800f002a00a40134013804e00540d98326801f009c00d801500c209ac00d80151cae00f4006820d0086004c00780bd06f200b404d84430512103400140438012006c00a8e57004e01746db83830a4e1e740e181e4807b002400a802700361e54007803d0706094c196403d8012009c00a879500da00a602e835e804f09ac004801b002a003414686b7004e00a411780b7040a00dc178853308d231a401a81e3061900d613582f51cae29ac1448413081a000c2404029817200240068015003600a40c283010b0e395c013891b051a24dc0d9815d00620584499829718d2016c15286df00ca18340384029802a00f2013c1b303c2024200dc00d002a006c01383c11265009e13586b705a5006e004801b001706cc005401b801a0a3400a801b039e0fd401e8dc308c609ac00686b700d202e40ae81190116196a00dc1b30012005400681290dc61b7c153801b06ee0dd414f81cb004e113c0c2825301160542013c04b0395006e13582bb075a00d200ac00d002a0a34073401584d6003435b822b002a006c3b886f300ce0db4135801b001a005401386b704561dc4379867f054e09cc01884db0461006e1358027001a0a9c00d82af012e24cc146818500c600a200dc26b002a006c0b5800d04e61adc021853308aa36b47178512808709ac0068015003605ac13986b7008638bc0cd404384d624cc01382a7002a003414681050086149c04b804f06820d0c03b404f802a05ac00686b70445010e13980570dc20db40f54027802a05ac00686b70dce013c01381050445009e1358015003608ac00686b704e61b7c02780431ae20a34373802702d6314471784db0069010e13580090ee204e4021404f84d6003435b828d002a1b7c373802704e60abc332807d128e16241eb81cb009e1484248893300f231a40ae82a480f30574083404f84d605ac006828d0d6e08ac20284130ee20404081810512660a9410d838918d1009e00483ef13b2391c2f440158012246c006828d04e6013c00a8185004e10741578c3b0b7a0e5c1f780cf0076016c4994027830a003400a86df017a02ec013825300f100560c2826b001a1adc0498069009e09cc00a8231013a009c01b8084813b09cc06d80bd00061072049c04f04e6003426681eb0622177405e80bb0136009c6398084809f09ac006836d06de024c027809b01c231cc0428150809f09ac049804f080a0dbc1b6800d0d6e08ac06c8069010a009a049c2530012003436f804f080a1744115860307de16240498dcd01be125c22b80d88137019c39a404f86de0db4139804f030a021401385d3013a0202042c00d010a068c03c408584d6003414682a7012e00a4033893300c7094c006828d00c5013e1b7836d04e6003411586df013614e429885b7170601f405d8027009e01e406c814f08ad01e6006828d171624cc0a080778052018e48d830b0159013e004826b12360034146836d04e60c2c03e80bb06de08ac1e68755010a01dc03c893303ee018c17d804f005202b64cb80550291026e004809b012606141224093801a1b9c13980ad002a09ac00481cb128e024a02dc05b093a24f202dcc6906161afc3fb8717093a1dfa006c18500b6246c49d88e5001a065c13187871212082c057400d801224dc4728939043224cc096800c815f18dc47a408d84d608ac139836b03d6023408b833480b706144728009127624dc07581850a06246c185862711fe11e4129891b11ea082c3c38789101224c447287450ff21d8468a8e630662016c33a80ae81d724c424e893281d3002449b89390aa62392073c0dd127100ce3b3803281c708ac13f40dd84e6117206dc27305d100961518024806b0f5c01a401f8012007a06cc16901e903360048980819708ac6a240c980122ad2062c009139d03060048a56815300244fe40a780122b22052c2a308d9028e051833706522482051c8e1065623aa050c1b3182d027e0048aca813305b4053409182ca))) (q (q (ReplayFast.packedGroup 5 0x1d143fc8a7f0a060cdc03c86dd1cc6345436d89e70bd60494063866f0cea08a451f401984e6002c1b5801101b62f041ad8019017d00560098001000a025418586290f0e006c3c487ed0ec20054146802300c212ac4e4402380be155455b401b8ff21d1419482730a06067c36e8e630db600842f581250cde000c036825f092e114429081eb00ca108c05f836d0581005655c807713a50046139836b011a0d5c13d83148013004c0008005012a09cc012800b06d603745e08357014e2cbc13d83b8800b004c0048027000a002600980af018629bc4d8808701e2006c2f6876113ce0a3400a40058aea0ca400980af02f2003c02f8a9b08c2065c1468aa4800306cc02c80130002001420e8b2f008200fc0454005818602bc015802f0045000602c800100a615740e7802f000e02241be400184e205e402c8001008e002402b80b9051a0f040108007004a395c0518011090614842428b170c2e058c00240258026031404380c900c2017a002c00502b6009434c808e804b31bc64d80391a59005653f87fd0e8e0cc4731866f0cea049411d8a3e8027004c0128329061600b41468073001e2a8c29a8a2b01ae01543998a9b002a0082016c0250652012c0098033006a00b409a800f154a1b5c524402d86160ca40078aa5005a07d44f84035801e28aa019c3290ed60b443c480970ec22a94738826315350096043801314de01f40198a7c80270094043801300670a3453f807904a6279a009c025002609cc53e831909ce037453a83c90dca0aac3fa8109143a1d040bb80ab093a00840018066804b004c1948025006a032401980d7014d00ce0128013006a0324185828d013e140c36b80f30126030401980ff015100d606e80a70bbe0232012c30b0652004c13986290f0e1d1401a80dd06d6002c0278021031e027404a823117820d5c6328037008a113413d8025014a29644ff8dc90381011613984db0dc2032a01ac0350c521e243f687610f0e1fe43a2830b0652011455c828d156e139c086855501aa0424055810e808b140c37486750c4e398c3378a51016a27da01ac6290f121d840098273149e02ac157849d0042000c15b801d010214841b783e500f6018c07182dd18ee00a2009c04b03660114014804700ae00bc0568013006e014402d803480af06cc05c82311b6e0f0401080071cae0f3c1008ab70652079416c86c9145d01160258179008a011e0188052808b31dc2ef828d036608ac023841d003a14841f2805701720114008816f0106027c33986750042012406040578166014a023c1b30132015c023409998ee185c02dc00b00a5013e092815716b2061c010401b809e) (ReplayFast.packedGroup 4 0x344c9834b01c6148420e86b500d10046000800b003211e4339801512da005c3c48761061602144bd8029002225f4738802712b5002e005800112cd002e000801b0136000400d85eb00160b6c19580ed00261e243b0807512f600944c48031028a01241398029000e000c12f81fd12fa06b4011400b800200bc00b8789001e1d844bd80251312002c4ad803312fa01dc01640338002099c03f89928017000400b802513121e243b08e71001625f2017c53f0f0e1fe436d84af012200b60008253128900ae00080cc8037006c00bc7a30027000419182db065603b42eb834f05ae04dc168801312b6262413282bf03aa2794015897d06b2009c39c87430ff21fdc2b883df045a1ad418e8017065d00ae000802b0079006e02687870ff21b6400d402b823e0d5417c80b0804f0004270807702ea111c4a5402580020f040148011093a25f2011ce7112b5006e000898480270cac00d85d6802300440b08012803b000400e81c512d5007600e8325059e0ad200ec00112c6187c2b8401b800225b416782d112ca06ec4ad40198032001c0294019800206140f34015800201bc141401384e60dac709843708e500263c48761010900160018081003a148403d83e505ba018a000c0130002001404a8009003200544d88a7500e201dc53e8739051a)) (q (ReplayFast.packedGroup 3 0x1406e8982800b0004001800904e60a344be800b00760014055801f00390016139806b056e0dbc002400b800225f424e8020801306cc00c4007800225e4107800f1292094c06840038002259c001800704e6002419587a30006001c13987890ec202140008974801300044b6897b0012005a003c001130a000400586750ce60084024895e800700044b3800100220084003897d001a0cac0098003000201744ba40038002003419580110042001c4be80030032002c337801301561484040841d00c60dbc03d40138616138420d400d80020064008802112da005c00380030f1225f43b087ed1ce2293c1c3895b0156) (ReplayFast.packedGroup 1 0xc2800112ce00141468002800b00040038005005601f44ba4007800200140038042800b00040018009051a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24009 : (runProg 6 (evenMask 217) (s24009,get4 s24009 0) p24009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h72 h76 h80 h84 h88 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R (R Z5565 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1950,Z6955,Z1950,Z1950⟩,Z2835⟩,⟨⟨(R Z163 u12 12),(R (R Z4558 u39 39) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1327,(R Z5736 u96 96),Z1327,Z1327⟩,⟨Z2209,Z7326,Z2209,Z2209⟩,Z3038⟩,⟨⟨(R u65 Z441 65),(R Z4819 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),Z6016,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z7736,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3318⟩,⟨⟨(R u80 Z758 80),(R (R Z5288 u39 39) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1761,Z6564,Z1761,Z1761⟩,(R u113 Z2603 113),Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),(R Z5603 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1975,Z7029,Z1975,Z1975⟩,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z4623 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,(R (R Z5792 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7389,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,(R u60 Z3061 60)⟩,⟨⟨Z505,(R (R Z4858 u72 72) u96 96),Z505,Z505⟩,⟨(R (R Z1552 u78 78) u96 96),Z6184,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2494 49),Z7783,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3359⟩,⟨⟨(R u84 Z920 84),(R (R Z5435 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1819,Z6674,Z1819,Z1819⟩,(R u84 Z2664 84),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R Z5658 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2073,Z7105,Z2073,Z2073⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4652,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1409,(R (R Z5827 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z7580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z546 76),(R Z4903 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1594 93),Z6380,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z7844,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩,⟨⟨Z979,Z5474,Z979,Z979⟩,⟨(R u44 Z1835 44),Z6770,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2743,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4454,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1266 29),Z5700,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2156,Z7150,Z2156,Z2156⟩,Z2990⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4773 u72 72) u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1474 29),Z5958,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7699,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5252,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6444,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2553 113),Z3517⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5524 u39 39) u103 103),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1871,Z6859,Z1871,Z1871⟩,Z2781,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4017 u39 39) u72 72) u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z5579,Z1114,Z1114⟩,⟨Z1960,Z6989,Z1960,Z1960⟩,Z2840⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4570,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1342,(R (R Z5761 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2232,Z7330,Z2232,Z2232⟩,Z3044⟩,⟨⟨Z459,(R (R (R Z4830 u39 39) u72 72) u103 103),Z459,Z459⟩,⟨(R u29 Z1502 29),Z6060,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z7744,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z6580,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2613 113),Z3615⟩⟩,⟨⟨⟨Z35,(R (R Z4224 u39 39) u103 103),Z35,Z35⟩,⟨Z1138,Z5611,Z1138,Z1138⟩,⟨Z2043,Z7057,Z2043,Z2043⟩,(R u128 Z2880 128)⟩,⟨⟨Z244,(R (R Z4628 u39 39) u103 103),Z244,Z244⟩,⟨Z1380,Z5800,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7514,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z525,(R (R (R Z4868 u39 39) u72 72) u103 103),Z525,Z525⟩,⟨(R u29 Z1556 29),Z6228,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z7803,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨Z934,Z5448,Z934,Z934⟩,⟨(R u44 Z1823 44),Z6684,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2675 u124 124),Z3679⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4386,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1184 88),(R (R Z5672 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7122,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2946⟩,⟨⟨Z308,Z4660,Z308,Z308⟩,⟨Z1413,(R (R Z5833 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z7597,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3196 128)⟩,⟨⟨Z551,Z5220,Z551,Z551⟩,⟨(R (R Z1628 u24 24) u64 64),Z6392,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2524 49),Z3465⟩,⟨⟨(R u84 Z1018 84),(R (R Z5481 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1845,Z6810,Z1845,Z1845⟩,Z2754,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4483 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z5710 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,Z7175,Z2180,Z2180⟩,(R Z2995 u124 124)⟩,⟨⟨Z360,(R Z4782 u72 72),Z360,Z360⟩,⟨(R u93 Z1485 93),Z5980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z7709,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5261 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,Z6514,Z1736,Z1736⟩,(R u113 Z2557 113),Z3528⟩,⟨⟨(R u29 Z1044 29),(R Z5541 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z6876,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2786,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z5589,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1964,Z7001,Z1964,Z1964⟩,Z2852⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4596,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1354,(R (R Z5766 u39 39) u103 103),Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z7351,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u14 Z478 14),(R (R Z4838 u72 72) u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6082,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7756,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5309,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z6608,Z1800,Z1800⟩,(R u113 Z2617 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,(R (R Z5626 u39 39) u103 103),Z1160,Z1160⟩,⟨Z2047,Z7062,Z2047,Z2047⟩,(R u88 Z2885 88)⟩,⟨⟨(R u14 Z261 14),(R (R Z4634 u39 39) u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1390,(R (R Z5817 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z7541,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4876 u39 39) u72 72) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1566 29),Z6252,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z7809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3413⟩,⟨⟨Z955,(R (R (R Z5456 u39 39) u96 96) u103 103),Z955,Z955⟩,⟨(R u44 Z1827 44),Z6726,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2708 113),Z3735⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1200,(R (R Z5680 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z7131,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z322 u39 39),Z4692,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u60 Z1426 60),Z5843,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),Z7607,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3200 128)⟩,⟨⟨Z557,Z5230,Z557,Z557⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6414,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2529 49),Z3493⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5486 u39 39) u103 103),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1854,Z6840,Z1854,Z1854⟩,Z2770,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R Z5718 u96 96),Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z7270,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u60 Z3003 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4803 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),Z5994,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),Z7720,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u14 Z689 14),(R (R Z5269 u39 39) u103 103),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1752,Z6528,Z1752,Z1752⟩,(R u49 Z2578 49),Z3538⟩,⟨⟨(R u29 Z1057 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,Z6899,Z1936,Z1936⟩,Z2796,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,Z5597,Z1127,Z1127⟩,⟨Z1971,Z7013,Z1971,Z1971⟩,(R u128 Z2871 128)⟩,⟨⟨(R u1 Z195 1),Z4603,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,Z5788,Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z7368,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u60 Z3054 60)⟩,⟨⟨Z495,(R (R Z4850 u72 72) u96 96),Z495,Z495⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6128,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7771,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3351⟩,⟨⟨Z883,Z5429,Z883,Z883⟩,⟨(R Z1814 u103 103),Z6656,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u60 Z2645 60),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u24 24),(R (R Z5631 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2051 u39 39),Z7097,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u49 Z2913 49)⟩,⟨⟨Z270,(R (R Z4643 u39 39) u103 103),Z270,Z270⟩,⟨Z1404,(R (R Z5822 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7554,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1590 93),Z6352,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7835,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨(R Z960 u20 20),(R (R Z5465 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,Z6740,Z1831,Z1831⟩,(R u113 Z2726 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5685 u39 39) u103 103),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2136,Z7146,Z2136,Z2136⟩,Z2978⟩,⟨⟨(R Z347 u72 72),(R Z4769 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5868,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2331 45),Z7688,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z593 76),(R (R Z5239 u39 39) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6430,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2549 113),Z3501⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5501,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z1866 u108 108),Z6850,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2777,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1315,Z1315⟩,⟨Z2189,Z7321,Z2189,Z2189⟩,Z3012⟩,⟨⟨(R u1 Z414 1),(R Z4812 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1493 93),Z6006,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z7727,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z724,Z5283,Z724,Z724⟩,⟨Z1757,Z6540,Z1757,Z1757⟩,(R u49 Z2589 49),Z3572⟩,⟨⟨(R u93 Z1077 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z6915,Z1943,Z1943⟩,Z2822,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z5567,Z1095,Z1095⟩,⟨Z1951,Z6963,Z1951,Z1951⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z164 u20 20),(R (R Z4559 u39 39) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1329,(R Z5743 u96 96),Z1329,Z1329⟩,⟨Z2229,Z7327,Z2229,Z2229⟩,Z3041⟩,⟨⟨(R u65 Z447 65),(R Z4824 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),Z6024,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z7738,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3319⟩,⟨⟨Z776,(R (R Z5290 u39 39) u103 103),Z776,Z776⟩,⟨Z1762,Z6570,Z1762,Z1762⟩,(R u113 Z2604 113),Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4220,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1135 88),(R Z5606 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1976,Z7031,Z1976,Z1976⟩,(R u88 Z2876 88)⟩,⟨⟨(R u65 Z232 65),(R (R Z4624 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z5794 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7390,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R Z510 u78 78),(R Z4859 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z7784,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3372⟩,⟨⟨(R u84 Z923 84),Z5438,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1820 44),Z6678,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u84 Z2667 84),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4354,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1177 88),(R Z5662 u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7118,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4653,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1410,(R (R Z5828 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z7588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z547 76),Z5213,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1595 93),Z6382,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),Z7846,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩,⟨⟨Z980,Z5475,Z980,Z980⟩,⟨(R u44 Z1836 44),Z6798,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2748,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4462,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1278,Z5701,Z1278,Z1278⟩,⟨Z2170,Z7161,Z2170,Z2170⟩,Z2991⟩,⟨⟨(R Z352 u103 103),(R Z4775 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1477 29),Z5960,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z7706,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5256,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1712,Z6496,Z1712,Z1712⟩,(R u113 Z2554 113),Z3524⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5526,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1894 u39 39),Z6860,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2782,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1116 u24 24),Z5580,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1961,Z6992,Z1961,Z1961⟩,Z2841⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R Z4590 u39 39) u103 103),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1349,(R (R Z5762 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2233,Z7344,Z2233,Z2233⟩,Z3045⟩,⟨⟨(R u14 Z465 14),(R Z4831 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6070,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),Z7745,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5305,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z6582,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2614 113),Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4226,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,(R (R Z5617 u39 39) u103 103),Z1139,Z1139⟩,⟨Z2044,Z7058,Z2044,Z2044⟩,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨Z247,(R (R Z4630 u39 39) u103 103),Z247,Z247⟩,⟨Z1381,Z5802,Z1381,Z1381⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7523,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z530,(R Z4869 u72 72),Z530,Z530⟩,⟨(R u29 Z1557 29),Z6242,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z7804,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3393⟩,⟨⟨Z936,Z5449,Z936,Z936⟩,⟨Z1824,Z6704,Z1824,Z1824⟩,(R u49 Z2682 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4390 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,Z5673,Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z7125,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z2947 60)⟩,⟨⟨Z314,Z4666,Z314,Z314⟩,⟨Z1414,(R (R Z5834 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z7599,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3197 128)⟩,⟨⟨Z554,Z5221,Z554,Z554⟩,⟨(R (R Z1629 u16 16) u64 64),Z6396,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2525 49),Z3488⟩,⟨⟨(R u84 Z1019 84),(R (R Z5482 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6829,Z1847,Z1847⟩,Z2757,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4490,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),(R Z5711 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z7207,Z2182,Z2182⟩,(R Z2996 u124 124)⟩,⟨⟨Z366,(R Z4783 u72 72),Z366,Z366⟩,⟨(R u93 Z1486 93),Z5988,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z7710,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5266 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,Z6516,Z1749,Z1749⟩,(R u113 Z2558 113),Z3531⟩,⟨⟨(R u29 Z1050 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),Z6881,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2787,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1122 88),(R (R Z5590 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1967,Z7003,Z1967,Z1967⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u76 Z182 76),Z4600,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1355,(R (R Z5767 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z7362,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4841 u39 39) u72 72) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1507 29),Z6096,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2470 80),Z7760,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,Z6610,Z1811,Z1811⟩,Z2626,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1161,(R (R Z5627 u39 39) u103 103),Z1161,Z1161⟩,⟨Z2048,Z7087,Z2048,Z2048⟩,(R u128 (R u88 Z2886 88) 128)⟩,⟨⟨(R u14 Z262 14),(R (R Z4635 u39 39) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1395,(R (R Z5818 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2300 45),Z7542,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4877 u39 39) u72 72) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1567 29),Z6272,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7810,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩,⟨⟨(R Z957 u20 20),(R Z5459 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1828,Z6727,Z1828,Z1828⟩,(R u113 Z2713 113),Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4438 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5681 u39 39) u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u109 Z2122 109),Z7137,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z323 u39 39),Z4694,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1441 84),Z5846,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),Z7609,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩,⟨⟨Z558,Z5233,Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6416,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2530 49),Z3495⟩,⟨⟨(R u84 Z1024 84),(R (R Z5487 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1856,Z6842,Z1856,Z1856⟩,Z2774,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4518 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z5724 u96 96),Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z7285,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u60 Z3005 60)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4804 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1490 93),Z5996,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z7721,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5275,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1753,Z6534,Z1753,Z1753⟩,(R u49 Z2579 49),Z3559⟩,⟨⟨Z1065,Z5553,Z1065,Z1065⟩,⟨Z1937,Z6907,Z1937,Z1937⟩,Z2802,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z5598 u96 96),Z1128,Z1128⟩,⟨Z1972,Z7014,Z1972,Z1972⟩,Z2872⟩,⟨⟨(R u1 Z200 1),Z4604,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1359,(R (R Z5789 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u44 Z2243 44),Z7371,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1531 93),Z6138,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7772,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3352⟩,⟨⟨(R Z904 u20 20),Z5430,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1815,Z6660,Z1815,Z1815⟩,(R Z2651 u20 20),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4338 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),Z5643,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2067,Z7098,Z2067,Z2067⟩,(R u113 Z2921 113)⟩,⟨⟨Z283,(R (R Z4644 u39 39) u103 103),Z283,Z283⟩,⟨Z1406,(R (R Z5823 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z7559,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1591 93),Z6368,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z7837,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩,⟨⟨(R u84 Z967 84),Z5468,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1832 44),Z6745,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2731,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4448,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R Z5686 u39 39) u103 103),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u44 Z2150 44),Z7147,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2979⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4770 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),Z5935,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z7689,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z594 76),Z5246,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2550 113),Z3503⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5502,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1868 u108 108),Z6853,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2778,Z3829⟩⟩,⟨⟨⟨Z141,(R Z4538 u96 96),Z141,Z141⟩,⟨Z1317,(R (R (R Z5728 u39 39) u96 96) u103 103),Z1317,Z1317⟩,⟨(R u44 Z2197 44),Z7322,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3018⟩,⟨⟨(R u1 Z415 1),(R Z4813 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1494 93),Z6008,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z7730,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5284,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1758,Z6546,Z1758,Z1758⟩,(R u49 Z2590 49),Z3575⟩,⟨⟨(R u93 Z1082 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z6924,Z1946,Z1946⟩,Z2828,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,Z5573,Z1101,Z1101⟩,⟨Z1956,Z6984,Z1956,Z1956⟩,(R Z2837 u103 103)⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4560 u39 39) u103 103),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1330,(R Z5746 u96 96),Z1330,Z1330⟩,⟨Z2230,Z7328,Z2230,Z2230⟩,Z3042⟩,⟨⟨(R u65 Z452 65),(R (R Z4827 u72 72) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z7742,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5291 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1763,Z6572,Z1763,Z1763⟩,(R u113 Z2605 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4222 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1136 88),(R Z5607 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2030,Z7047,Z2030,Z2030⟩,(R u128 Z2877 128)⟩,⟨⟨(R u65 Z233 65),(R (R Z4626 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,(R (R Z5795 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u44 Z2253 44),Z7395,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z512,(R (R (R Z4860 u39 39) u72 72) u103 103),Z512,Z512⟩,⟨(R u29 Z1554 29),Z6212,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7789,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3373⟩,⟨⟨(R u84 Z924 84),Z5441,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1821,Z6682,Z1821,Z1821⟩,(R u84 Z2670 84),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4366,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1180 88),(R (R Z5664 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7119,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4655,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1411,(R (R Z5830 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z7589,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3183⟩,⟨⟨(R u76 Z548 76),(R (R Z5214 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1604 u96 96),Z6384,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2522,Z3460⟩,⟨⟨Z988,Z5476,Z988,Z988⟩,⟨Z1837,Z6803,Z1837,Z1837⟩,Z2749,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4466,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R Z5708 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z7165,Z2171,Z2171⟩,(R Z2993 u124 124)⟩,⟨⟨Z354,(R (R (R Z4776 u39 39) u72 72) u103 103),Z354,Z354⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5968,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7707,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5257,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1723,Z6500,Z1723,Z1723⟩,(R u113 Z2555 113),Z3525⟩,⟨⟨(R u84 Z1039 84),Z5527,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),Z6861,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2783,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4019 u39 39) u72 72) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),(R Z5587 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1962,Z6993,Z1962,Z1962⟩,Z2843⟩,⟨⟨(R u76 Z176 76),(R (R Z4591 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1352,(R (R Z5763 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2234,Z7345,Z2234,Z2234⟩,(R Z3046 u124 124)⟩,⟨⟨(R u14 Z466 14),(R Z4836 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1504 29),Z6072,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),Z7746,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5306,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z6596,Z1789,Z1789⟩,(R u113 Z2615 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4238,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,Z5618,Z1146,Z1146⟩,⟨Z2045,Z7059,Z2045,Z2045⟩,(R u128 Z2883 128)⟩,⟨⟨(R u14 Z249 14),(R (R Z4631 u39 39) u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1382,Z5807,Z1382,Z1382⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7531,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z531,(R Z4874 u72 72),Z531,Z531⟩,⟨(R u29 Z1564 29),Z6244,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7805,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨Z953,(R Z5454 u96 96),Z953,Z953⟩,⟨Z1825,Z6720,Z1825,Z1825⟩,(R u49 Z2688 49),Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4404,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5674,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z7126,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2953⟩,⟨⟨Z317,Z4686,Z317,Z317⟩,⟨(R u60 Z1417 60),(R (R Z5837 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),Z7603,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z555,(R (R Z5227 u39 39) u103 103),Z555,Z555⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6408,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2526 49),Z3489⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5483 u39 39) u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1848,Z6831,Z1848,Z1848⟩,Z2768,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),(R Z5716 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),Z7219,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4800 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5990,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z7718,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5267 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1750,Z6520,Z1750,Z1750⟩,Z2575,Z3534⟩,⟨⟨(R u29 Z1051 29),Z5549,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,Z6890,Z1924,Z1924⟩,Z2791,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1124 88),Z5593,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1968,Z7010,Z1968,Z1968⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4601,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1356,Z5769,Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z7364,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u76 Z488 76),(R Z4842 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6118,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7761,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5423 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),Z6654,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2628,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1165,(R (R Z5628 u39 39) u103 103),Z1165,Z1165⟩,⟨Z2049,Z7089,Z2049,Z2049⟩,(R u49 Z2895 49)⟩,⟨⟨Z263,(R (R Z4636 u39 39) u103 103),Z263,Z263⟩,⟨Z1396,(R (R Z5819 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z7543,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4878 u39 39) u72 72) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1568 29),Z6274,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z7815,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3422⟩,⟨⟨(R Z958 u20 20),(R Z5462 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1829 44),Z6729,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2714 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4439 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1231 88),(R (R Z5682 u39 39) u103 103),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 Z2128 109),Z7139,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2964⟩,⟨⟨Z340,Z4696,Z340,Z340⟩,⟨(R u76 Z1442 76),Z5848,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2326 109),Z7610,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨Z564,Z5234,Z564,Z564⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2531 49),Z3498⟩,⟨⟨(R u84 Z1025 84),Z5489,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1860,Z6845,Z1860,Z1860⟩,Z2775,Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1309,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1309,Z1309⟩,⟨Z2187,Z7307,Z2187,Z2187⟩,(R u60 Z3006 60)⟩,⟨⟨Z406,(R (R (R Z4805 u39 39) u72 72) u103 103),Z406,Z406⟩,⟨(R u93 Z1491 93),Z5998,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u78 78),Z7723,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5277 u39 39) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1755,Z6536,Z1755,Z1755⟩,(R u49 Z2587 49),Z3564⟩,⟨⟨(R u93 Z1070 93),Z5554,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1939,Z6909,Z1939,Z1939⟩,Z2809,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4194,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1973,Z7024,Z1973,Z1973⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z221 65),Z4606,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z5790 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7375,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u76 Z500 76),(R (R Z4852 u72 72) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1533 93),Z6148,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z7773,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3355⟩,⟨⟨(R Z906 u20 20),(R Z5432 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),Z6664,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2660,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4346,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1171 u24 24),(R Z5653 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2068,Z7099,Z2068,Z2068⟩,(R u113 Z2927 113)⟩,⟨⟨Z292,(R (R Z4646 u39 39) u103 103),Z292,Z292⟩,⟨Z1407,(R (R Z5824 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z7578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158⟩,⟨⟨(R u76 Z544 76),(R Z4887 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1592 93),Z6370,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z7840,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩,⟨⟨(R u84 Z969 84),Z5472,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1833 44),Z6746,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2734,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4450,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5688,Z1254,Z1254⟩,⟨(R u44 Z2151 44),Z7148,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2982⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4771 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z5954,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7694,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5249,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2551 113),Z3505⟩,⟨⟨(R u84 Z1030 84),(R (R Z5513 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1869 u108 108),Z6857,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2779,Z3830⟩⟩,⟨⟨⟨Z148,(R Z4550 u96 96),Z148,Z148⟩,⟨Z1321,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1321,Z1321⟩,⟨(R u44 Z2198 44),Z7323,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3025⟩,⟨⟨(R u65 Z434 65),(R Z4814 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z6010,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z7733,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5285 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1759,Z6548,Z1759,Z1759⟩,(R u49 Z2591 49),Z3589⟩,⟨⟨(R u93 Z1083 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z6951,Z1947,Z1947⟩,Z2831,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4009 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1112,Z5576,Z1112,Z1112⟩,⟨Z1957,Z6986,Z1957,Z1957⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4562,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1341,Z5756,Z1341,Z1341⟩,⟨Z2231,Z7329,Z2231,Z2231⟩,Z3043⟩,⟨⟨Z455,(R Z4829 u72 72),Z455,Z455⟩,⟨(R u29 Z1501 29),Z6052,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z7743,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3321⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z5293,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,(R u113 Z2612 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4223 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1137 88),(R (R Z5609 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2042,Z7055,Z2042,Z2042⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z239 65),(R (R Z4627 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1378,Z5797,Z1378,Z1378⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7493,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,(R u60 Z3067 60)⟩,⟨⟨Z524,(R Z4866 u72 72),Z524,Z524⟩,⟨(R u29 Z1555 29),Z6214,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z7794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨Z926,Z5442,Z926,Z926⟩,⟨Z1822,Z6683,Z1822,Z1822⟩,(R u84 Z2673 84),Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4370,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1181 88),Z5671,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7120,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2942⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨Z1412,(R (R Z5831 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7591,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z550,Z5217,Z550,Z550⟩,⟨(R (R Z1627 u16 16) u24 24),Z6388,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2523 49),Z3462⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5480,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u44 Z1838 44),Z6809,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2750,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4482 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,Z7170,Z2179,Z2179⟩,(R Z2994 u124 124)⟩,⟨⟨Z357,(R Z4777 u72 72),Z357,Z357⟩,⟨(R u93 Z1484 93),Z5976,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7708,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5260 u39 39) u96 96) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,(R u113 Z2556 113),Z3527⟩,⟨⟨Z1042,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z6875,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2784,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),Z5588,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1963,Z6995,Z1963,Z1963⟩,Z2846⟩,⟨⟨(R u84 Z177 84),(R (R Z4592 u39 39) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1353,(R (R Z5764 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2235,Z7347,Z2235,Z2235⟩,(R Z3047 u124 124)⟩,⟨⟨(R u14 Z476 14),(R Z4837 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1505 29),Z6080,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7754,Z2435,Z2435⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5308,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z6606,Z1799,Z1799⟩,(R u113 Z2616 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4250,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z5625 u39 39) u103 103),Z1148,Z1148⟩,⟨Z2046,Z7060,Z2046,Z2046⟩,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨(R u14 Z255 14),(R (R Z4632 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1383,Z5810,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z7540,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3105⟩,⟨⟨(R Z534 u12 12),(R Z4875 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1565 29),Z6251,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z7806,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3397⟩,⟨⟨Z954,(R Z5455 u96 96),Z954,Z954⟩,⟨(R u44 Z1826 44),Z6723,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u49 Z2694 49),Z3733⟩⟩,⟨⟨⟨Z87,Z4418,Z87,Z87⟩,⟨Z1194,Z5675,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z7129,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z321,Z4688,Z321,Z321⟩,⟨(R u60 Z1420 60),Z5838,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z7606,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3199 128)⟩,⟨⟨Z556,Z5229,Z556,Z556⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6412,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2527 49),Z3491⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5484 u39 39) u103 103),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1850,Z6839,Z1850,Z1850⟩,Z2769,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u108 108),Z7266,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2999⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4802 u72 72) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),Z5992,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z7719,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u14 Z688 14),Z5268,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1751,Z6524,Z1751,Z1751⟩,(R u49 Z2576 49),Z3536⟩,⟨⟨(R u29 Z1056 29),Z5550,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,Z2794,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1125 88),Z5596,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1969,Z7011,Z1969,Z1969⟩,Z2867⟩,⟨⟨Z194,Z4602,Z194,Z194⟩,⟨Z1357,Z5784,Z1357,Z1357⟩,⟨(R Z2239 u108 108),Z7367,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3051⟩,⟨⟨(R u76 Z489 76),(R (R Z4849 u72 72) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1509 29),Z6120,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z7770,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5426,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),Z6655,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u60 Z2639 60),Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4326 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5630 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2050,Z7096,Z2050,Z2050⟩,(R u49 Z2908 49)⟩,⟨⟨(R u14 Z267 14),(R (R Z4642 u39 39) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1401,(R (R Z5821 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u45 Z2304 45),Z7544,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4879 u39 39) u72 72) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1569 29),Z6288,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z7834,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3427⟩,⟨⟨(R Z959 u20 20),(R Z5463 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,Z6737,Z1830,Z1830⟩,(R u113 Z2719 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4442,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5683 u39 39) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2133,Z7143,Z2133,Z2133⟩,Z2965⟩,⟨⟨Z343,Z4730,Z343,Z343⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5855,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2328 109),Z7625,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3229⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5238,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6428,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2532 49),Z3500⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5494,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1865 u108 108),Z6848,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2776,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1310,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1310,Z1310⟩,⟨(R Z2188 u108 108),Z7312,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u1 Z408 1),(R Z4806 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),Z6000,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z7725,Z2382,Z2382⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5279,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1756,Z6538,Z1756,Z1756⟩,(R u49 Z2588 49),Z3566⟩,⟨⟨(R u93 Z1076 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z6911,Z1940,Z1940⟩,(R Z2810 u39 39),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),(R Z5601 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1974,Z7028,Z1974,Z1974⟩,(R u128 Z2874 128)⟩,⟨⟨(R u65 Z226 65),Z4618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1362,(R (R Z5791 u39 39) u103 103),Z1362,Z1362⟩,⟨(R u44 Z2247 44),Z7386,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u76 Z501 76),(R (R Z4857 u72 72) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1535 93),Z6150,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z7774,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3357⟩,⟨⟨(R Z907 u20 20),Z5434,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,(R u84 Z2661 84),Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5655 u39 39) u96 96) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2070,Z7101,Z2070,Z2070⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4647 u39 39) u103 103),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1408,(R (R Z5826 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z7579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z545 76),(R Z4888 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1593 93),Z6372,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z7843,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3455⟩,⟨⟨(R u84 Z970 84),(R (R Z5473 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,Z6766,Z1834,Z1834⟩,Z2736,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z5698,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z7149,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2989⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4772 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1473 29),Z5956,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z7697,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5250 u39 39) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2552 113),Z3506⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5516,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1870 u108 108),Z6858,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2780,Z3854⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4554,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1322,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1322,Z1322⟩,⟨(R u44 Z2199 44),Z7324,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3037⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z6012,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z7735,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩,⟨⟨(R u80 Z755 80),(R (R Z5286 u39 39) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1760,Z6550,Z1760,Z1760⟩,(R u113 Z2602 113),Z3591⟩,⟨⟨(R u93 Z1088 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,Z6953,Z1948,Z1948⟩,(R Z2834 u103 103),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24009 ok24009)
