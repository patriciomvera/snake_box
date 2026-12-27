import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s42261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 675618011847245838) (lf 57349)) (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 8264961094718503436332) (lf 5436416009) (lf 5436416009)) (node (lf 68726792429645) (lf 140746616168456) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 92918464454791) (lf 3342709) (lf 1062940778772611108) (lf 92918464454791)) (node (lf 3154468879) (lf 9298023783451228373008) (lf 3154468879) (lf 3154468879)) (node (lf 16309199059) (lf 9371900848231422787630) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 91269867290660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973577) (lf 10603749406) (lf 9002947964452679057476) (lf 1140973577)) (node (lf 34638441930775) (lf 8264961087021922041886) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956932425629850) (lf 117659958689846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200461544) (lf 140750642700356) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 100615985488007) (lf 12080021539) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980123837) (lf 7084369471799921393704) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 117661435084876) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 1153012773199069192) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3293509) (lf 1153051256509267982) (lf 1335431)) (node (lf 3825541157) (lf 86871082516496) (lf 3825541157) (lf 3825541157)) (node (lf 100344237589254090412032012) (lf 1144008871808401452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1130533258238197772) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1098992666072973348) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 123154966773776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 100067638165556) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162455) (lf 138005084799012) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14026940557) (lf 11275624488) (lf 1153056758496673872) (lf 14026940557)) (node (lf 1107986125593821334) (lf 1144001175227007006) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353237) (lf 7822338327135587500096) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653501) (lf 1130538761970434152) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1279072875734794252) (lf 12215148598) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575607) (lf 9371810772940340330536) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 9298276022413756923988) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 9076734907762302648328) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9002947938064399990804) (lf 9463472261)) (node (lf 15570641032) (lf 9150359758868735950864) (lf 15570641032) (lf 15570641032)) (node (lf 130306960629901) (lf 9371909854331165917228) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 1130531059349127182) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 918823943845543952) (lf 8560172046994641551398) (lf 112711552835717)) (node (lf 1369129474045837328) (lf 9150341752166807830558) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1108007568553951382) (lf 9150503893848021368884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310421719) (lf 1130538757541249062) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5704425477) (lf 11543085091) (lf 5704425477) (lf 5704425477)) (node (lf 1007677) (lf 9371954882630858309662) (lf 1007677) (lf 1007677)) (node (lf 2089183) (lf 9371909865326282195008) (lf 2089183) (lf 2089183)) (node (lf 9445881521099734106334) (lf 140753998405750) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1581201) (lf 1144019869408149568) (lf 1581201) (lf 1581201)) (node (lf 17248559293) (lf 9150548923247225389096) (lf 17248559293) (lf 17248559293)) (node (lf 16577847527) (lf 138555109113976) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 7674512144379207122956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122439) (lf 3309929) (lf 140747555143702) (lf 1122439)) (node (lf 59926403964941) (lf 9371756716550672252944) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958111) (lf 7896026214343152943150) (lf 1958111) (lf 1958111)) (node (lf 112434676557187077582258228) (lf 1130531059751780372) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 96216999387275) (lf 774708756708950046) (lf 1062963868517138488) (lf 96216999387275)) (node (lf 33538930286613) (lf 783713201413275678) (lf 33538930286613) (lf 33538930286613)) (node (lf 761931) (lf 7896071254737473241142) (lf 761931) (lf 761931)) (node (lf 66528440393785) (lf 138005219033144) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10256777031044682629126) (lf 1008901980485435427) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056363) (lf 7527055300772736909352) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 1135023662652096584) (lf 827459) (lf 827459)) (node (lf 1157564759124410560) (lf 1153002877594271752) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88253503491431971867082756) (lf 1144026466477916236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125358554316997) (lf 95669054717996) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108541542568) (lf 74775045537800) (lf 128108541542568) (lf 128108541542568)) (node (lf 3195179) (lf 1153012773467504652) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 1044913185855143950) (lf 155655)) (node (lf 8486322024707295297670) (lf 16644333688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 864785691287486508) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 666609718919331852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520453) (lf 3277175) (lf 114354578456612) (lf 11342520453)) (node (lf 7449468943) (lf 9664266256) (lf 7449468943) (lf 7449468943)) (node (lf 1089988771796639890) (lf 9371909855430677545006) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618513108) (lf 138001863180324) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361882121) (lf 1144003926154002462) (lf 1153049061109858372) (lf 44531361882121)) (node (lf 65424767508503) (lf 7527136360068471586846) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 9371954895824997842998) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 1062963871671484496) (lf 2089211) (lf 2089211))) (node (node (lf 1237141) (lf 1135006073083625524) (lf 1237141) (lf 1237141)) (node (lf 1135012671898681516) (lf 8264961092519480180776) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315726437) (lf 9298167931624653324364) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 1062924286098341896) (lf 3260681) (lf 3260681)))) (node (node (node (lf 729663413244969092) (lf 3178833) (lf 747678904554389524) (lf 729663413244969092)) (node (lf 57728185999397) (lf 756683907067609104) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 112161729380396) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740300103726) (lf 140747891376140) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 5167489035) (lf 3539327) (lf 1108013059601661988) (lf 5167489035)) (node (lf 3154485289) (lf 138548129792016) (lf 3154485289) (lf 3154485289)) (node (lf 1098995421161226388) (lf 7896071253637961613364) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971786519461942) (lf 17181925412) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 9076897090125446414440) (lf 1543675923)) (node (lf 31339772813353) (lf 9150503881753393463326) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 9150503900445091135552) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 1071986464089030764) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1288063580368977934) (lf 105564055601216) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819292335) (lf 1116985074618269736) (lf 12819292335) (lf 12819292335)) (node (lf 1099008067021611204) (lf 9298167937122211463254) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227927) (lf 1153049057083326472) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 1153049057888632852) (lf 13221601413)) (node (lf 7181017131) (lf 7822203192758487072784) (lf 7181017131) (lf 7181017131)) (node (lf 8707854109071898132620) (lf 9371954890327439704108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 1107970730014720014) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828891648401546) (lf 963859940119330832) (lf 8707908129171172032550) (lf 918828891648401546)) (node (lf 12282405043) (lf 6641602572536254922782) (lf 12282405043) (lf 12282405043)) (node (lf 6510272585) (lf 8265105214304626065460) (lf 6510272585) (lf 6510272585)) (node (lf 140204310323383) (lf 107762541953080) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14295408787) (lf 1135001675037114412) (lf 14295408787) (lf 14295408787)) (node (lf 1548467) (lf 9298275992726942973982) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 9371954901322555981888) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 7674476113383164837896) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123158188507280) (lf 1335368) (lf 123158188507280) (lf 123158188507280)) (node (lf 680003) (lf 9298167911833444024360) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 698134917183275016) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 8707538819708075819020) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 9002947939163911618582) (lf 11208417415)) (node (lf 7315234829) (lf 7822239221555506102288) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 8265006131814288850990) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 1130537656821645332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938927759) (lf 819744752982736926) (lf 1099005860212703288) (lf 96217938927759)) (node (lf 64324987297813) (lf 9150368773764572102686) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 9298023804341949300790) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 936856485035114564) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671546515) (lf 11677491246) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 9150368779262130241576) (lf 4362575925) (lf 4362575925)) (node (lf 876611) (lf 15033172040) (lf 876611) (lf 876611)) (node (lf 1157563659344150720) (lf 747672307484622856) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 810742495758942252) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925227) (lf 936833943771676680) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 1098955282677432332) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 936826793187803150) (lf 548883)) (node (lf 22542605918217) (lf 17046683683) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663115) (lf 105564659515436) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 747682759690207244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 3219847) (lf 135247849521188) (lf 1006739467)) (node (lf 61026049777679) (lf 112159850332176) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 9371954891426951331886) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 127553751547940) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 79724190736521) (lf 810740295393411107) (lf 1153055658179723332) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 105563719991326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761941) (lf 9298276005921082507318) (lf 761941) (lf 761941)) (node (lf 68727329366109) (lf 1130537660848177232) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10067542152) (lf 864791194952532022) (lf 10067542152) (lf 10067542152)) (node (lf 4362592287) (lf 864783492264230952) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 117661971955796) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7674728314962298044424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 747678905762365460) (lf 2483101701)) (node (lf 7046766601) (lf 6420241635954756255760) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323589) (lf 8265096202707324796972) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 137998239039502) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167751181) (lf 774698305241579536) (lf 140753326932004) (lf 5167751181)) (node (lf 3154452497) (lf 9372080975723843518480) (lf 3154452497) (lf 3154452497)) (node (lf 7986667543) (lf 918833285130944564) (lf 7986667543) (lf 7986667543)) (node (lf 136905775538391) (lf 936839992360697894) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 1153052362329145452) (lf 14161191059)) (node (lf 35737953542185) (lf 9371900839435329765406) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 116561118134336) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529118) (lf 140754334613612) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777367054) (lf 954868685058244672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325167) (lf 112161460944936) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 139652339056726) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 1153052355618258952) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 82467130474518) (lf 1006706695)) (node (lf 15772000427) (lf 9371729694952907980816) (lf 15772000427) (lf 15772000427)) (node (lf 14027415695) (lf 9298276000423524368428) (lf 14027415695) (lf 14027415695)) (node (lf 68727329415221) (lf 137998641692692) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 17043571204107) (lf 10939924496) (lf 1153052357631524902) (lf 17043571204107)) (node (lf 16308953267) (lf 7822194193255813709854) (lf 16308953267) (lf 16308953267)) (node (lf 8120967253) (lf 9150593965840568942644) (lf 8120967253) (lf 8120967253)) (node (lf 9372063017957968363702) (lf 127553751547960) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136283269) (lf 819750800632234030) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 6641602578033813061672) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 9372062987713613070400) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358969569) (lf 7674485120582419595272) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 417827) (lf 138546787188803) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 139649252048936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 1130484879457419272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309861) (lf 882782497342259212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3285391) (lf 1153049058022850582) (lf 40134926016521)) (node (lf 103365704237196) (lf 9297978747454954586128) (lf 103365704237196) (lf 103365704237196)) (node (lf 53331750363153) (lf 963865983540854830) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 137998776074262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480967) (lf 86866250981406) (lf 1108015258624950328) (lf 10671480967)) (node (lf 103366241173652) (lf 7822230222052832739358) (lf 103366241173652) (lf 103366241173652)) (node (lf 1827019) (lf 1116992771199664182) (lf 1827019) (lf 1827019)) (node (lf 141303956300021) (lf 1062957274601717828) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12282224791) (lf 819754099167117364) (lf 12282224791) (lf 12282224791)) (node (lf 4094074925) (lf 7084360464600666636328) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 17046683720) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1044909887320260616) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1144030862041055299) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15436791942) (lf 8264952087519248678956) (lf 15436791942) (lf 15436791942)) (node (lf 16040960235) (lf 1062934733338279944) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 8707800028486463782924) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8560226076996030562318) (lf 1204357)) (node (lf 7046766631) (lf 1144052854756982908) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162629) (lf 954857684640268332) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598572) (lf 936833944040112140) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 3441021) (lf 140750642249764) (lf 9597722763)) (node (lf 131404458746023) (lf 9150539902853831098384) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470319253) (lf 9298276001523035996206) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511223) (lf 130852286480420) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114908697059465) (lf 864783491727163427) (lf 1153049061915164752) (lf 114908697059465)) (node (lf 135801968320663) (lf 963857187447832606) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 12885491776) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 1062977065811017832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 156134677839884) (lf 954863187500105782) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341879) (lf 8265006128515753967656) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 9298167936022699835476) (lf 7852564517) (lf 7852564517)) (node (lf 3260687) (lf 1153029265873731592) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 140747420925972) (lf 4630618117)) (node (lf 15570641062) (lf 7527046280379342618640) (lf 15570641062) (lf 15570641062)) (node (lf 130306155323533) (lf 9371900847131911159852) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 882790748645785614) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835723) (lf 819744752043212816) (lf 1044926379994841126) (lf 112711552835723)) (node (lf 4362444817) (lf 7822176178857304195102) (lf 4362444817) (lf 4362444817)) (node (lf 14430134423) (lf 1116991671688036404) (lf 14430134423) (lf 14430134423)) (node (lf 140204444672183) (lf 1071947981182058534) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1220629) (lf 963864884028997667) (lf 9076897093423981297774) (lf 1220629)) (node (lf 11511308765289750364200) (lf 9371909846634584522782) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17114603743) (lf 8265105220901695832128) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 140754334629998) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140077751713934) (lf 1008911876090232867) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 116559507521576) (lf 4362592313) (lf 4362592313)) (node (lf 16040927463) (lf 139653010145376) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 7674485122781442850828) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 1071939182068531222) (lf 2617368583)) (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 16040730767) (lf 98967723868206) (lf 16040730767) (lf 16040730767)) (node (lf 68727329300565) (lf 882790749048438804) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 25840603750407) (lf 1134996725959720976) (lf 1062957271447273528) (lf 25840603750407)) (node (lf 31339638579221) (lf 9297933719155262193694) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248956272724) (lf 139650057355316) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9372058511608756486326) (lf 130852286480440) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47830836371475) (lf 918829992434565166) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 8264916056523206393896) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 1117004865827602504) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751809) (lf 666607514057605128) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 29140078370853) (lf 13690830883) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 6641611587432091074604) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 137997836386312) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 1107962482066227212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152082650513412) (lf 3178869) (lf 91263223513124) (lf 9740205152082650513412)) (node (lf 1062952877763674252) (lf 7822284257551779889168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 1144009971320029230) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028021) (lf 1130537656955863062) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187857) (lf 963859941058854942) (lf 140753863868472) (lf 1187857)) (node (lf 1098981675319574676) (lf 9150395795362336374814) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 8265096208204882935862) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 1098986071620747332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 918833285130903604) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 98967321215016) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 8265096220299510841420) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7231871349203642138632) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 1135024762163740739) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028805) (lf 9371756731943835041836) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 1130537656016338952) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 1153049057351761932) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 1153003977508569102) (lf 155653)) (node (lf 127005875364007) (lf 1135030259721961507) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 100067101294636) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 140754333794312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342520455) (lf 3162487) (lf 1107976775717404708) (lf 11342520455)) (node (lf 7449468971) (lf 9371810759746200797200) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8265105211006091182126) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 10402332708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898505) (lf 1116979577060089886) (lf 9076734940747651481668) (lf 44531361898505)) (node (lf 65425170178103) (lf 100066161770526) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810525) (lf 123157516910646) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 140754334285892) (lf 1024123) (lf 1024123))) (node (node (lf 118209782210711) (lf 12080930868) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 819747495990444072) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 9371909871923351961676) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 882780298319167496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1153052356020912142) (lf 1204363)) (node (lf 2751766537) (lf 9150296708473952649232) (lf 2751766537) (lf 2751766537)) (node (lf 100344827885064449117683724) (lf 7822338316140471222316) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324271) (lf 1071941932861472780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 3408255) (lf 1107999865461932068) (lf 1155085)) (node (lf 1071961176664260750) (lf 9150593946049359642640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364932) (lf 864790089333997620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975162423) (lf 135250333057060) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14026940553) (lf 1116985077504344104) (lf 8781713156148537688168) (lf 14026940553)) (node (lf 1107989974220062870) (lf 7896125284738862252062) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353229) (lf 7896125303430559924288) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 140753058881640) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 954855485617012776) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 9372062998708729348180) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 1153035862943596552) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 9076734914359372414996) (lf 10000343173)) (node (lf 1400875) (lf 9297933711458680799248) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 123156845821996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 1062934733740933134) (lf 16443662515) (lf 16443662515))) (node (node (lf 774698310208405636) (lf 918813493921603600) (lf 1153029267886997542) (lf 774698310208405636)) (node (lf 1466419) (lf 9297915704756752678942) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 8265096207105371308084) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421687) (lf 140748629696550) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704687637) (lf 11544059948) (lf 5704687637) (lf 5704687637)) (node (lf 1007679) (lf 136350046027806) (lf 1007679) (lf 1007679)) (node (lf 1826975) (lf 123158187999296) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106302) (lf 140753998143606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1843345) (lf 116553870278723) (lf 1843345) (lf 1843345)) (node (lf 140750441922748) (lf 9298122875837170237480) (lf 140750441922748) (lf 140750441922748)) (node (lf 1958119) (lf 139654620758136) (lf 1958119) (lf 1958119)) (node (lf 3473695) (lf 8707529812508821061644) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 7674728322658879438870) (lf 10134610055)) (node (lf 3020201997) (lf 7084369458605781860368) (lf 3020201997) (lf 3020201997)) (node (lf 1826959) (lf 8264961095818015064110) (lf 1826959) (lf 1826959)) (node (lf 112434528969722038816768052) (lf 1062934734143586324) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 783715955963707422) (lf 1098992666072973368) (lf 9731956875)) (node (lf 31339638464533) (lf 7822203200455068467230) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844770111562) (lf 8265006136212335362102) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8121147497) (lf 17181139000) (lf 8121147497) (lf 8121147497))) (node (node (lf 10256777044239291965458) (lf 1008901984982138926) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056347) (lf 7895990182247599030312) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 1144030862041055304) (lf 827427) (lf 827427)) (node (lf 9482770506747171569856) (lf 7674521149379438624776) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88255274378863047984037892) (lf 963886874261880899) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 116561924366468) (lf 9150368781461153497132) (lf 116561924366468) (lf 116561924366468)) (node (lf 1117020816129425576) (lf 137997836550152) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309867) (lf 882782497342423052) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 1107963581577854990) (lf 548871)) (node (lf 1384489) (lf 16643981379) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 7527136367765052981292) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 698140415009931276) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342585993) (lf 3342711) (lf 127550328602660) (lf 11342585993)) (node (lf 25841409253391) (lf 1116971880478736400) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 123156980039726) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 114359611818020) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5435957261) (lf 774711505823563816) (lf 9076861041537218084932) (lf 5435957261)) (node (lf 65424633258007) (lf 7822284265248361283614) (lf 65424633258007) (lf 65424633258007)) (node (lf 794717) (lf 136351656640566) (lf 794717) (lf 794717)) (node (lf 2056435) (lf 1130533262801600592) (lf 2056435) (lf 2056435))) (node (node (lf 10134659209) (lf 1135006070465912884) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 100066832859176) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 136353133035596) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 1071931485487300616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3244369) (lf 81367618846740) (lf 1089541)) (node (lf 57727112224777) (lf 7822176171160722800656) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 9150503889449974857772) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 140754333827084) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020038157) (lf 734173610343907344) (lf 140753058463780) (lf 3020038157)) (node (lf 4362461229) (lf 139647641436176) (lf 4362461229) (lf 4362461229)) (node (lf 9003002017000365523092) (lf 8265006135112823734324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113038991888536552793096246) (lf 91269867438118) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3422740499) (lf 810742501865848876) (lf 1153055660595642472) (lf 3422740499)) (node (lf 66524279136309) (lf 116558836432926) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 9371864829330008408128) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 1130537662727225452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1288081172555022350) (lf 918839888039215168) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819292319) (lf 1134999473396187176) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 9371954913417183887446) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 9003074032256896827400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 9076861015148939018260) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8264925050528321617936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 136350985551916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 140747891392526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 963849490866397200) (lf 1153049059096592422) (lf 918828891447050372)) (node (lf 12148170899) (lf 7084324430306089467934) (lf 12148170899) (lf 12148170899)) (node (lf 8120967255) (lf 117659824472116) (lf 8120967255) (lf 8120967255)) (node (lf 140204310192311) (lf 138001863180344) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147925125) (lf 1144008874291871788) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 9372062969021915398174) (lf 1548459) (lf 1548459)) (node (lf 141302345490641) (lf 136352327729216) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304359002361) (lf 8707493781512778776584) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 303139) (lf 589891) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9371954888128416448552) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 1130480481410842632) (lf 1892519) (lf 1892519)) (node (lf 3195173) (lf 1153003977374351372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3342701) (lf 9076734915458884042774) (lf 1237127)) (node (lf 59926403915789) (lf 8264961079325340647440) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 105564793733166) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320661) (lf 1107970730417373204) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 864780749256523806) (lf 1108013059601662008) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 9297942726354516951070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 9371810780636921724982) (lf 2056413) (lf 2056413)) (node (lf 66528306077753) (lf 1130517868833275972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 9297942731852075089960) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 1117015860944044104) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 74770549080072) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 1117009263874179139) (lf 30239724216359) (lf 30239724216359)) (node (lf 1892567) (lf 7527082324569524437036) (lf 1892567) (lf 1892567)) (node (lf 7449976939) (lf 1130517864806744072) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 140746884055052) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 140747018272782) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 9150449846254446313516) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 85221546852364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885787659) (lf 3375485) (lf 17180327972) (lf 2885787659)) (node (lf 96218744414351) (lf 9150503874056812068880) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 136351119769646) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 138004279394340) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9731956877) (lf 810740302842593320) (lf 1153056757691367492) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 9150449838557864919070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 918839882200711232) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 140751448268880) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 100066497462326) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 7527136365566029725736) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 9371909876321398472788) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 8560172030501967134728) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 57728185999369) (lf 6641602564839673528336) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724033677) (lf 116559775957036) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 747682759824424974) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017446539126980612) (lf 783715955024183312) (lf 140753461166116) (lf 81000834017446539126980612)) (node (lf 4362461201) (lf 6641584558137745408030) (lf 4362461201) (lf 4362461201)) (node (lf 65426781003799) (lf 954862082686779444) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 1044926383417786406) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14161207443) (lf 94568939323436) (lf 9076897092324469669996) (lf 14161207443)) (node (lf 66524816023605) (lf 8265105202209998159902) (lf 66524816023605) (lf 66524816023605)) (node (lf 8523603999) (lf 9150539929242110165056) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902529086) (lf 1099009161364930670) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671546511) (lf 954868679756505152) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 9298077839840896450600) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 9372062999808240975958) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 1153055654153191432) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 882787994900398102) (lf 1543577607)) (node (lf 11745452171) (lf 810727102596153360) (lf 11745452171) (lf 11745452171)) (node (lf 1827025) (lf 7822230230848925761582) (lf 1827025) (lf 1827025)) (node (lf 68727597867093) (lf 747682760227078164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17043571204103) (lf 9664225296) (lf 9076897053841562697766) (lf 17043571204103)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 8120868937) (lf 9298167918430513791028) (lf 8120868937) (lf 8120868937)) (node (lf 9372063017957968232630) (lf 138004279394360) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 954862087049461892) (lf 864786796906020910) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 774711499716657192) (lf 1564843) (lf 1564843)) (node (lf 15101305041) (lf 9372081002112122585152) (lf 15101305041) (lf 15101305041)) (node (lf 141304358969537) (lf 8559928836122088685576) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1368227) (lf 139646433034307) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 9298275998224501112872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 698140414741495816) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326245) (lf 936825693676011532) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9076861016248450646038) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 9371765723749927010320) (lf 129754989961386) (lf 129754989961386)) (node (lf 1513254010118275088) (lf 11677532206) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 134706483601589) (lf 936833944711200790) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222791) (lf 918821190502998046) (lf 140753326932024) (lf 11745222791)) (node (lf 134153036538034) (lf 7896017198347805163550) (lf 134153036538034) (lf 134153036538034)) (node (lf 2056415) (lf 1144014369366540342) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 1130533261996294212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429708439) (lf 819754092724666420) (lf 14429708439) (lf 14429708439)) (node (lf 499765) (lf 810740296735686696) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 1135043453861691464) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 1062924286098178056) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 14362001443) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 98967589650476) (lf 5436416069) (lf 5436416069)) (node (lf 15906726091) (lf 1130533257969762312) (lf 15906726091) (lf 15906726091)) (node (lf 3391797) (lf 9002947933666353479692) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1153035863346249742) (lf 1335429)) (node (lf 31338833174537) (lf 6346391609265000529936) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 11543314476) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 1044920335097200652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 3506557) (lf 1044949469739221028) (lf 11476770955)) (node (lf 131403384938639) (lf 9298113855443775946768) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 9372080992216517935150) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 138004682096676) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14026940559) (lf 864783498371137576) (lf 9076861048134287851600) (lf 14026940559)) (node (lf 855784546461073558) (lf 10603790366) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 1116998268757803072) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719069) (lf 1130533264412213352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 156136825323532) (lf 963870386754863158) (lf 156136825323532) (lf 156136825323532)) (node (lf 4228243487) (lf 105564391079976) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 136353669906516) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 8560226073697495678984) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 7674728321559367811092) (lf 2483200005)) (node (lf 127554691580040) (lf 7822194185559232315408) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629957) (lf 8265105209906579554348) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1130511268139532302) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 1062940778772758566) (lf 95117487743109)) (node (lf 4362412049) (lf 7895963155152276619294) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164759) (lf 1135006070465953844) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 1098969578946330662) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3556941843) (lf 1008900880973791267) (lf 1153055660998295662) (lf 3556941843)) (node (lf 11511308769138242404392) (lf 123155906297886) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827031) (lf 117660629778496) (lf 1827031) (lf 1827031)) (node (lf 141304358953199) (lf 140753864188020) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302673) (lf 12885426211) (lf 1302673) (lf 1302673)) (node (lf 4362575929) (lf 9371900844932887904296) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 1152999579327774732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 1107967979624366102) (lf 2617434119)) (node (lf 3020251173) (lf 98965710602256) (lf 3020251173) (lf 3020251173)) (node (lf 1958091) (lf 9371756733043346669614) (lf 1958091) (lf 1958091)) (node (lf 68727329300533) (lf 1130511268542185492) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 81604190059559036492267526) (lf 1134986279256612880) (lf 1098986069003108408) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 9371720695450234617886) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549304248285167688) (lf 864791188845625398) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2039929) (lf 138004682096696) (lf 2039929) (lf 2039929))) (node (node (lf 30238650327047) (lf 918829986596020270) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466523) (lf 94569274638376) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1135019264605519944) (lf 843877) (lf 843877)) (node (lf 141304224555201) (lf 6124985639985762959368) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 29139809902597) (lf 13691543628) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111747289221) (lf 7527055302971760164908) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899561) (lf 747682759421771784) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260711) (lf 140746883891212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205152083120300038) (lf 3195253) (lf 882796790993436708) (lf 9740205152083120300038)) (node (lf 129754989961356) (lf 8265006115321614434320) (lf 129754989961356) (lf 129754989961356)) (node (lf 123159329734800) (lf 112161863598126) (lf 123159329734800) (lf 123159329734800)) (node (lf 136905641205973) (lf 1130538756467507222) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 140753998102584) (lf 9346855575561)) (node (lf 134153036538004) (lf 9297969747952281223198) (lf 134153036538004) (lf 134153036538004)) (node (lf 1728667) (lf 116560447045686) (lf 1728667) (lf 1728667)) (node (lf 140754200477940) (lf 1130537660042870852) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615985488019) (lf 963869282075697204) (lf 100615985488019) (lf 100615985488019)) (node (lf 1024061) (lf 9150395800859894513704) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 116561923440716) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 1144031961552699459) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899512329) (lf 819749695013699628) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 1107970729612066824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178809) (lf 9076861010750892507148) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 747675606019506190) (lf 548869)) (node (lf 8486285992611741450374) (lf 1135030262339436640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028745) (lf 9150404810258172526636) (lf 7047028745) (lf 7047028745)) (node (lf 13429788191944845590572) (lf 698136016963354636) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731907717) (lf 3211639) (lf 140748628738084) (lf 9731907717)) (node (lf 3154436111) (lf 918813493921644560) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 117659421818926) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 16844783652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5435957263) (lf 1134996726899245086) (lf 1153035866970128452) (lf 5435957263)) (node (lf 31339772698647) (lf 9150404802561591132190) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 9150593966940080570422) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1044949473161969744) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145159) (lf 12080144436) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 7822239234749645635624) (lf 16980091061) (lf 16980091061)) (node (lf 1089999768121016482) (lf 123158993305676) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3211529) (lf 936823494652919816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3293515) (lf 1153055654555844622) (lf 1335435)) (node (lf 7046766629) (lf 6346436645261274316816) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 7896125292435443646508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 1098963530625744908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140957195) (lf 3441023) (lf 140751447654436) (lf 1140957195)) (node (lf 1071961176664227982) (lf 9298167898639304491024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990909030104334484) (lf 7527136372163099492404) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 17181138980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 936828446616682632) (lf 1134999476013858856) (lf 9003074085033454960744) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232471756) (lf 8265060184905422045248) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445872513900345131228) (lf 140753058619496) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696838159) (lf 1135007172595253302) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 963862685005971496) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 123159664394326) (lf 15906676933) (lf 15906676933)) (node (lf 3162391) (lf 8707908112678497615880) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 1153035863748902932) (lf 13221568645)) (node (lf 3154485291) (lf 9371720687753653223440) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 9150593961442522431532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 1071941932995690510) (lf 16577880275) (lf 16577880275))) (node (node (lf 918813498284261508) (lf 954852740864573456) (lf 8560226090190170095654) (lf 918813498284261508)) (node (lf 3691421747) (lf 9371702681051725103134) (lf 3691421747) (lf 3691421747)) (node (lf 5839167561) (lf 116560312827956) (lf 5839167561) (lf 5839167561)) (node (lf 135805995245751) (lf 140748629434406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645083369476) (lf 1116987273641295907) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751533025017898) (lf 138549069316126) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587295) (lf 9150593972437638709312) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 140754334695542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843393) (lf 117653516124227) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 123156577386536) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 139654889193596) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 1153002877862707212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 1153029266813255702) (lf 11208351879)) (node (lf 7315234853) (lf 819734301850910736) (lf 7315234853) (lf 7315234853)) (node (lf 1958031) (lf 100067235512366) (lf 1958031) (lf 1958031)) (node (lf 112434676543674628493180980) (lf 1071941933398343700) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 96216999387271) (lf 810737553727979550) (lf 1107999865461932088) (lf 96216999387271)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 105565330604086) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 17180876856) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10256777044238822162438) (lf 11677319203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 8264925063722461151272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 14362001480) (lf 942183) (lf 942183)) (node (lf 1157564759124213952) (lf 8707538817509052563464) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88255274414891845003001860) (lf 14227767331) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358017388676) (lf 9297942734051098345516) (lf 125358017388676) (lf 125358017388676)) (node (lf 136355080093864) (lf 882790748243132424) (lf 136355080093864) (lf 136355080093864)) (node (lf 3326251) (lf 936825693676175372) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 140747018108942) (lf 155659)) (node (lf 2751782949) (lf 16912769148) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 7822284272944942678060) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 85221546688524) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 756683911430455428) (lf 3449251) (lf 129749620293668) (lf 756683911430455428)) (node (lf 61026049810471) (lf 1134986279256653840) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433477) (lf 9150593962542034059310) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618382004) (lf 114357464334372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5435957257) (lf 774711499381112872) (lf 1153051260133146692) (lf 5435957257)) (node (lf 65424633159703) (lf 7896071241543333707806) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 138550679928886) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 1071971070926241872) (lf 2056427) (lf 2056427))) (node (node (lf 1237129) (lf 1144013272338382900) (lf 1237129) (lf 1237129)) (node (lf 4362592311) (lf 9150404808059149271080) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 138552156323916) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 1098953083654176776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3293521) (lf 936830091722522644) (lf 872488965)) (node (lf 3825541129) (lf 8264898028930557345808) (lf 3825541129) (lf 3825541129)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 698139315632504846) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5167521805) (lf 756694357259911184) (lf 1099008059235991588) (lf 5167521805)) (node (lf 3154485265) (lf 9298275985030361579536) (lf 3154485265) (lf 3154485265)) (node (lf 1098999269653250196) (lf 105565196386356) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113039213253971785714155574) (lf 137999849816102) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10134659219) (lf 810742495423397932) (lf 1153056760107286632) (lf 10134659219)) (node (lf 35737953558569) (lf 9150539910550412492830) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 7896161332227578953792) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 1108015261108060268) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288081174635470870) (lf 918839882200670272) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325175) (lf 1144006672785145896) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 136353804124246) (lf 7449944167) (lf 7449944167)) (node (lf 3293463) (lf 9076861008551869251592) (lf 3293463) (lf 3293463)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 1153055654958497812) (lf 882786900221427845)) (node (lf 11745468587) (lf 95667175669776) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 138550008840236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 140754333843470) (lf 2007157) (lf 2007157))) (node (node (lf 918828891648401540) (lf 1008895936393117712) (lf 9076861025044543668262) (lf 918828891648401540)) (node (lf 16308936883) (lf 774706002158518302) (lf 16308936883) (lf 16308936883)) (node (lf 8120885321) (lf 9371909858729212428340) (lf 8120885321) (lf 8120885321)) (node (lf 135805189939383) (lf 114359611818040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295408773) (lf 810743601377476654) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 9372080983420424912926) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 138551351017536) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002337) (lf 1152998479547695112) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 319523) (lf 136350381572168) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 136350717116456) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 698136016694919176) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 747674506507878412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3162479) (lf 1153035863883120662) (lf 1368199)) (node (lf 130303739125901) (lf 100065222246416) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388905489) (lf 9150449847353957941294) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320629) (lf 140754333892628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671480971) (lf 864777994370547742) (lf 140753058463800) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 9371729702649489375262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 963870381587365942) (lf 1810587) (lf 1810587)) (node (lf 8121131065) (lf 1044942876092203076) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 14429642899) (lf 14429642899)) (node (lf 532541) (lf 9371729708147047514152) (lf 532541) (lf 532541)) (node (lf 548899) (lf 16643981384) (lf 548899) (lf 548899)) (node (lf 3187075) (lf 882780298319003656) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 1135023662652096579) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1761415) (lf 7822230229749414133804) (lf 1761415) (lf 1761415)) (node (lf 7315742763) (lf 1044920334828765192) (lf 7315742763) (lf 7315742763)) (node (lf 3309873) (lf 7674728317161321299980) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 7674728318260832927758) (lf 1106053)) (node (lf 3825541159) (lf 17046683715) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 9371810775139363586092) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 137998104985612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2885804043) (lf 3391869) (lf 936856480001851428) (lf 2885804043)) (node (lf 131403384971431) (lf 9371864802941729341456) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 138550143057966) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 129752774836260) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 810740296400142376) (lf 8707908152260916215888) (lf 114908697059469)) (node (lf 135801968418983) (lf 9298023791147809767454) (lf 135801968418983) (lf 135801968418983)) (node (lf 761933) (lf 954868679756546112) (lf 761933) (lf 761933)) (node (lf 14020088513050138345532) (lf 140751448006736) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 918834390481076278) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 7822284270745919422504) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 123159530176596) (lf 7315693605) (lf 7315693605)) (node (lf 3211535) (lf 8707745983091911983112) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 882786895388934164) (lf 1409392645)) (node (lf 128104447402121) (lf 7084324422609508073488) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960662733) (lf 9150539918246993887276) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 85221681070094) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 140753863868452) (lf 95117487743115)) (node (lf 4362444841) (lf 7084306415907579953182) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856248672278) (lf 963869282075738164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204444672231) (lf 1130531060959739942) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14161436819) (lf 918828887084392492) (lf 1153055660864077932) (lf 14161436819)) (node (lf 66524279119913) (lf 117658348077086) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321431) (lf 9298113881832055013440) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 1108016360619688046) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095695) (lf 963875884313002048) (lf 12819095695) (lf 12819095695)) (node (lf 9371810785588483047582) (lf 7896161319033439420456) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927719) (lf 136354475212896) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 1153056753664835592) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 936831191234150422) (lf 2617319431)) (node (lf 15772016811) (lf 7527082309176361648144) (lf 15772016811) (lf 15772016811)) (node (lf 1958097) (lf 7896017207143898185774) (lf 1958097) (lf 1958097)) (node (lf 68727597867061) (lf 85222083723284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 1116982327450206224) (lf 1153055656166457382) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967241) (lf 136351522422836) (lf 8120967241) (lf 8120967241)) (node (lf 9150697582724241866934) (lf 129752774836280) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 95662343831587) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 7527046293573482151976) (lf 1564827) (lf 1564827)) (node (lf 17248821469) (lf 954875276826345544) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 8707502788712033533960) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1400995) (lf 954875282128011340) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 9372062974519473537064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757367775272) (lf 1130485978969063432) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3162407) (lf 1044912086343516172) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 1153052356557783062) (lf 9740205138888510980100)) (node (lf 129753983303820) (lf 864770298124697616) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206733) (lf 1116988373153153070) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028069) (lf 1130531059885998102) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745353871) (lf 954852741804097566) (lf 140753461166136) (lf 11745353871)) (node (lf 1098981675319574676) (lf 8264952079822667284510) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 8265060179407863906358) (lf 1826971) (lf 1826971)) (node (lf 141303956300009) (lf 1071964473856475204) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159239) (lf 864790088998453300) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 7822230227550390878248) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1144050653250650184) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 140746615455752) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952352403462) (lf 14362001475) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 9150395803058917769260) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1071941932593037320) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 1153035863212032012) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 8707908115977032499214) (lf 1138823)) (node (lf 57728185999399) (lf 7084261372214724771856) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 1116987273641525292) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930401964) (lf 1130531059214909452) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624254603) (lf 3539325) (lf 1062963868517138468) (lf 13624254603)) (node (lf 855780147877691534) (lf 9371900831738748370960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 819754093060210740) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975260759) (lf 134150821412900) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9731940489) (lf 864783491928686632) (lf 9076897076931306881104) (lf 9731940489)) (node (lf 1107989974220161190) (lf 1116979577060130846) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980386013) (lf 1135012667535720512) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 1071984265065775208) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 156136825651220) (lf 963870381587324982) (lf 156136825651220) (lf 156136825651220)) (node (lf 8523341871) (lf 9150449844055423057960) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 138552693194836) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 8707800026287440527368) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 1153029266679037972) (lf 4630683653)) (node (lf 127554691580040) (lf 8264916043329066860560) (lf 127554691580040) (lf 127554691580040)) (node (lf 121509793800333) (lf 117659287601196) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 936833944174329870) (lf 7986913395) (lf 7986913395))) (node (node (lf 112709673787525) (lf 89619861930000) (lf 140748628885542) (lf 112709673787525)) (node (lf 11215908652483279650832) (lf 8264898036627138740254) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16577716439) (lf 1144013269854912564) (lf 16577716439) (lf 16577716439)) (node (lf 136905775440055) (lf 1130537658029604902) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704425491) (lf 1008900885470511148) (lf 1153056760509939822) (lf 5704425491)) (node (lf 516157) (lf 9150593953745941037086) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 9150548936441364922432) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 140753863925876) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1581215) (lf 12886237248) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 8265105207707556298792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908967) (lf 9372063005305799114848) (lf 1908967) (lf 1908967)) (node (lf 3359007) (lf 666609713080860684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 140747554979862) (lf 9597689991)) (node (lf 3020251149) (lf 9150395787665754980368) (lf 3020251149) (lf 3020251149)) (node (lf 1663119) (lf 7084369475098456277038) (lf 1663119) (lf 1663119)) (node (lf 68727329169461) (lf 936833944576983060) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961448974183116652550) (lf 1144003925214478352) (lf 140750642249784) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 6641611579735509680158) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549304248956272712) (lf 7527136373262611120182) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 66528440393833) (lf 134150821412920) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47830836371463) (lf 954858789453594670) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056371) (lf 6715398561528040243240) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 14227767368) (lf 876645) (lf 876645)) (node (lf 141303956119745) (lf 666607515399782408) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 29140078338053) (lf 13690830915) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311429) (lf 7822203208151649861676) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 1130494775062216712) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309863) (lf 7674593209172499939340) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152083120300036) (lf 3228021) (lf 936839987327189028) (lf 9740205152083120300036)) (node (lf 1433647) (lf 105562780467216) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 116559910174766) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 140747891458070) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1140973581) (lf 10603487262) (lf 8560226106682844512324) (lf 1140973581)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 9371900852629469298742) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 1107993270875504708) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118208171532435) (lf 1008905279020367907) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 9297969753449839362088) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 9150539935839179931724) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 8560036922513145774088) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 15033172003) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 7822239236948668891180) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130538755527983112) (lf 1941613) (lf 1941613)) (node (lf 3211577) (lf 1153055654421626892) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 936826793187639310) (lf 90119)) (node (lf 8486322021408760414342) (lf 1144037461594194016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328511995280900106) (lf 9297978762848117375020) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13429720636300764741676) (lf 698139315498287116) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92918464454789) (lf 3252619) (lf 107756703383588) (lf 92918464454789)) (node (lf 7449468967) (lf 954842291477479440) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 9150548926545760272430) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 107762541953060) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1140957193) (lf 1134993975838007326) (lf 9003056050843736145988) (lf 1140957193)) (node (lf 65424767508519) (lf 9371765731446508404766) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 9298167919530025418806) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 1130531063778312272) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551422750854) (lf 1116991674574110772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 7896026211044618059816) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 9150593979034708475980) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1044909887320424456) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1153056754067488782) (lf 1335443)) (node (lf 31338833158153) (lf 6420223621556246741008) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 8265060173910305767468) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318318) (lf 1107970729880502284) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3020005387) (lf 3506559) (lf 1062977062656868388) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 136349106503696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 7822284277342989189172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971786519593046) (lf 17180876836) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1204243) (lf 1144006675268616232) (lf 9076861061328427384936) (lf 1204243)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 112163071557696) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 140754334580840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882882575) (lf 1144014371850010678) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 11274879016) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 9150593984532266614870) (lf 16443547845) (lf 16443547845)) (node (lf 3211543) (lf 9003056017858387312648) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8707908119275567382548) (lf 10000375941)) (node (lf 3020251147) (lf 783705504831881232) (lf 3020251147) (lf 3020251147)) (node (lf 8707800064226900869260) (lf 9298167914032467279916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 1130534357884059662) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046280383705464964) (lf 954842291477438480) (lf 1153035864956862502) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 6420241643651337650206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120885333) (lf 9150539922645040398388) (lf 8120885333) (lf 8120885333)) (node (lf 140204310323415) (lf 140754334040102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12147925139) (lf 1116987276527599660) (lf 12147925139) (lf 12147925139)) (node (lf 1564861) (lf 139648580960286) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 5239505895649074839560) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15101075601) (lf 589859) (lf 15101075601) (lf 15101075601)) (node (lf 614467) (lf 9150593959243499175976) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 17181139067) (lf 2023655) (lf 2023655)) (node (lf 3522847) (lf 7674521151578461880332) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3244397) (lf 8560226081394077073430) (lf 1171591)) (node (lf 7315365933) (lf 7527091316375616405520) (lf 7315365933) (lf 7315365933)) (node (lf 1071978771065159822) (lf 864786790799114286) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 112434676557187076642734132) (lf 1098963531162615828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956871) (lf 810734798842003486) (lf 140751447654456) (lf 9731956871)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 9150449851752004452406) (lf 1810643) (lf 1810643)) (node (lf 8121147449) (lf 17181925432) (lf 8121147449) (lf 8121147449))) (node (node (lf 10256777044239291965446) (lf 11678277678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 95668786282536) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 1117010363385823304) (lf 843843) (lf 843843)) (node (lf 1157564758855778496) (lf 1153003977105915912) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88255274414894044026257412) (lf 14228414548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125358554259588) (lf 9371729710346070769708) (lf 125358554259588) (lf 125358554259588)) (node (lf 136355080077480) (lf 1130511267736879112) (lf 136355080077480) (lf 136355080077480)) (node (lf 3178801) (lf 1062926485121597452) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 1153012773601722382) (lf 548875)) (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 8265006130714777223212) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 137998104821772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1138699) (lf 3187075) (lf 134148203675684) (lf 1138699)) (node (lf 61026049810447) (lf 1143993478645612560) (lf 61026049810447) (lf 61026049810447)) (node (lf 5704818709) (lf 9298167915131978907694) (lf 5704818709) (lf 5704818709)) (node (lf 9150688575524852891828) (lf 138002668584996) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10035389073414974177288) (lf 783718705078321192) (lf 1153052359644790852) (lf 10035389073414974177288)) (node (lf 93694038668630720082395158) (lf 8265006123018195828766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 139650191573046) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1098992668690514000) (lf 2072701) (lf 2072701))) (node (node (lf 1220745) (lf 1144013269854871604) (lf 1220745) (lf 1220745)) (node (lf 4362592303) (lf 9297978760649094119464) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 139651667968076) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 140746615619592) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1062930883167944724) (lf 1409359877)) (node (lf 7046897705) (lf 92368640737296) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 9371864818334892130348) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 85221680906254) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167489029) (lf 774708755769425936) (lf 1108015258624950308) (lf 5167489029)) (node (lf 4362461225) (lf 9372062961325334003728) (lf 4362461225) (lf 4362461225)) (node (lf 1761367) (lf 9371810779537410097204) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 882796796832153638) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 9076870070726705397868) (lf 12013707411)) (node (lf 66524816023607) (lf 9298113863140357341214) (lf 66524816023607) (lf 66524816023607)) (node (lf 8523604055) (lf 8265096213702441074752) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 1130538762238869612) (lf 2089087) (lf 2089087))) (node (node (lf 1288081174635470862) (lf 954868679756480547) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819226783) (lf 8265060171711282511912) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 138552827412566) (lf 7986815079) (lf 7986815079)) (node (lf 3326231) (lf 1153051256106614792) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3162467) (lf 747680004066017302) (lf 1105927)) (node (lf 11611234443) (lf 9150368766067990708240) (lf 11611234443) (lf 11611234443)) (node (lf 1712331) (lf 139649520484396) (lf 1712331) (lf 1712331)) (node (lf 68727329415253) (lf 85222083559444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 9663963152) (lf 1153051258119880742) (lf 1171471)) (node (lf 12282388627) (lf 7527046288075924013086) (lf 12282388627) (lf 12282388627)) (node (lf 6510256201) (lf 123157382692916) (lf 6510256201) (lf 6510256201)) (node (lf 9372063017957968363734) (lf 138002668585016) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295670933) (lf 810743594935025710) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 6420241649148895789096) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 139650862661696) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002305) (lf 7231763262812585050120) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 352291) (lf 136347495497795) (lf 352291) (lf 352291)) (node (lf 42336097181701) (lf 138549740404776) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282196222757368004648) (lf 698139315229851656) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260709) (lf 76969572335628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8707908120375079010326) (lf 1122313)) (node (lf 130304812884109) (lf 9150404794865009737744) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395921) (lf 9298023799943902789678) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576213) (lf 85222217777174) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 89620801454110) (lf 1099008059235991608) (lf 11745222795)) (node (lf 134702859460757) (lf 7084360459103108497438) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 12214403126) (lf 1827027) (lf 1827027)) (node (lf 8121032761) (lf 1130531062973005892) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671546503) (lf 1144009973803499566) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 6715425583125804515368) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 16912449608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 936823494652755976) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 1144030864524427348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1892487) (lf 7896017206044386557996) (lf 1892487) (lf 1892487)) (node (lf 7449960523) (lf 1130531058946473992) (lf 7449960523) (lf 7449960523)) (node (lf 3195187) (lf 1153029266142167052) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1153029266276384782) (lf 1138821)) (node (lf 2751782921) (lf 1135043453861691459) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 918828887084433452) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413930598604) (lf 882790748511567884) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5033287691) (lf 3416479) (lf 1044942872669356068) (lf 5033287691)) (node (lf 105015105872015) (lf 116557896908816) (lf 105015105872015) (lf 105015105872015)) (node (lf 117112149942421) (lf 139649654702126) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511255) (lf 138004547862564) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9731956873) (lf 819747502097350696) (lf 9003056057440805912656) (lf 9731956873)) (node (lf 135802505322663) (lf 9371810767442782191646) (lf 135802505322663) (lf 135802505322663)) (node (lf 1024093) (lf 963875879145504832) (lf 1024093) (lf 1024093)) (node (lf 114852565098911132447113276) (lf 140754334384208) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 918834384642531382) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 7896071247040891846696) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 9150593983432754987092) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 9002893888271801679880) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3293529) (lf 936830091722686484) (lf 2483134469)) (node (lf 11342758024) (lf 774698305577123856) (lf 11342758024) (lf 11342758024)) (node (lf 121510062301325) (lf 9298113870836938735660) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 137998239203342) (lf 17114718383) (lf 17114718383))) (node (node (lf 112709673787531) (lf 810727102260609040) (lf 882796790993584166) (lf 112709673787531)) (node (lf 3020234769) (lf 756691603649003550) (lf 3020234769) (lf 3020234769)) (node (lf 16577650899) (lf 12080185396) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672215) (lf 1062940781927301158) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7748434236364146507923) (lf 954857689941966892) (lf 1153056760375722092) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9150548917749667250206) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 9371900858127027437632) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 140753461534830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579343) (lf 963875879145463872) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 138553498501216) (lf 7986798631) (lf 7986798631)) (node (lf 3473693) (lf 639588115316588556) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1044917583901655062) (lf 1543626759)) (node (lf 15771984011) (lf 7822230214356251344912) (lf 15771984011) (lf 15771984011)) (node (lf 1712271) (lf 8264952088618760306734) (lf 1712271) (lf 1712271)) (node (lf 66528305913909) (lf 137998641856532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25840603750411) (lf 1116971880478695440) (lf 936856480001851448) (lf 25840603750411)) (node (lf 1482805) (lf 9150359766565317345310) (lf 1482805) (lf 1482805)) (node (lf 12691900407449786155080) (lf 138550545711156) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9372063017957162926262) (lf 138004547862584) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30238650327059) (lf 95668450951214) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 7822194198753371848744) (lf 2056383) (lf 2056383)) (node (lf 17248821457) (lf 13690830920) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751841) (lf 1152999579059339272) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1466531) (lf 1008918477656555596) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 9372080988917983051816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757233557544) (lf 85221278253064) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211559) (lf 1062926485121433612) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 1153055655092715542) (lf 79791760605864921497911300)) (node (lf 1062952877763674252) (lf 7527136352371890192400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027432081) (lf 1135002771931070510) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 1062934734277804054) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6420178585566483398790) (lf 954849988058832926) (lf 1108019656671526968) (lf 6420178585566483398790)) (node (lf 134152566751380) (lf 98966650126366) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728715) (lf 112162400469046) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 1130534361507938372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 98966985834548) (lf 14429642887) (lf 14429642887)) (node (lf 499757) (lf 8264952085320225423400) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1144052852273938504) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 747672308692598792) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 1117010363385823299) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 9297969755648862617644) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1098963530357309448) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 8707908114877520871436) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 9076861011850404134926) (lf 1204359)) (node (lf 57727112241161) (lf 711647910793822224) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 1135001672419442732) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 1062934733606715404) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476787339) (lf 3359103) (lf 1071971067906097188) (lf 11476787339)) (node (lf 1071961176664260774) (lf 117657408552976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 8264961099116549947444) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975260727) (lf 134148673929252) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 114908697043081) (lf 918826693899681832) (lf 1153055658985029712) (lf 114908697043081)) (node (lf 1107989974220161174) (lf 1134993975838048286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 1144019866924679232) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653533) (lf 1130537662458789992) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 156136825651212) (lf 1008906383028650038) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523341855) (lf 9298023796645367906344) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 139652204838996) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 9002947931467330224136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8560226080294565445652) (lf 4630814725)) (node (lf 127554691580040) (lf 94567664025616) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886822541) (lf 9298122878036193493036) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1044920335231418382) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552868493) (lf 79169669586960) (lf 7674728331454972461094) (lf 112711552868493)) (node (lf 1369119578441187344) (lf 92369580261406) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16577650839) (lf 112162266251316) (lf 16577650839) (lf 16577650839)) (node (lf 136905775308983) (lf 1107976778201088038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3556941829) (lf 1008900880973979692) (lf 1153056760912593012) (lf 3556941829)) (node (lf 499763) (lf 9298167906335885885470) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 9298122889031309770816) (lf 14967038111) (lf 14967038111)) (node (lf 141304358953151) (lf 140754334679156) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1843359) (lf 12885450816) (lf 1843359) (lf 1843359)) (node (lf 17248559295) (lf 117659019165736) (lf 17248559295) (lf 17248559295)) (node (lf 15638257831) (lf 9372081019704308629600) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 666609714423037964) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 936831191234314262) (lf 11208302727)) (node (lf 7315234859) (lf 9297969740255699828752) (lf 7315234859) (lf 7315234859)) (node (lf 16040681615) (lf 7822239238048180518958) (lf 16040681615) (lf 16040681615)) (node (lf 112434676557187077582389332) (lf 1044920335634071572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9961448981879765196806) (lf 756694358199435294) (lf 1044949469739221048) (lf 9961448981879765196806)) (node (lf 64324987412501) (lf 6715398556030482104350) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956256328) (lf 7822284278442500816950) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147509) (lf 138005084799032) (lf 8121147509) (lf 8121147509))) (node (node (lf 47832447049751) (lf 963865983540641827) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 783718698971414568) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1117009263874179144) (lf 942181) (lf 942181)) (node (lf 1157564759124410592) (lf 8707529810309797806088) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 55528894341157) (lf 1135019264605519939) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8264925065921484406828) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425576) (lf 85221278416904) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326247) (lf 8707610877302113878028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9731907719) (lf 3277173) (lf 1044926379994693668) (lf 9731907719)) (node (lf 3154468903) (lf 9150449830861283524624) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 9298113871936450363438) (lf 14430150867) (lf 14430150867)) (node (lf 136905641074869) (lf 140754333909014) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 10940039198) (lf 8707800059272789360708) (lf 44531361898509)) (node (lf 31339772796951) (lf 7084369466302363254814) (lf 31339772796951) (lf 31339772796951)) (node (lf 1663131) (lf 8265105215404137693238) (lf 1663131) (lf 1663131)) (node (lf 140754200477928) (lf 140750642962500) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 118209782145171) (lf 1008905283517022260) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 9371756729744811786280) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 8265105227498765598796) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 8707610875103090622472) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 15033720928) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094345) (lf 7896026213243641315372) (lf 7047094345) (lf 7047094345)) (node (lf 68726792478797) (lf 140747891343368) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277113) (lf 7674512145478718750734) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p42261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ac1c9921aa59714ec7b790a309821b9c23f83e70b4e168484d86fd046610141208ba8a43f063c03685cb07e24284816818d0a7612bc02290a320aa422490f909b0b420f9c963c47f0981487e2d786dd025218f417383090d56220c445888f10161fec3d7833902ca082c02b808d01d6401a418c0610b960fc425781d30416173437792c709b620cc41a8831112221c4447887b10be1e94908909f08ca18bc803818f205a487c82a80570252059418490a3259242842c582e70cc615942e952c98c7e169c2c252c78112122c1f385a721421244962c18f20594b0e24783d4a583011c93f52bf806200b47e952bd90861e2a95dc5c7064701841f8432186420d4419140c78082044406352b988fe12a2920c1cb24814ade34482cd0c3d4ad60e692aaa5671f643cbc8870f2d4ac60e6821b255f07c4956d26500f14aae2d8805b03e54aa60e68129060a07cc0b292a78fb60bee43887aa85ef0bec1a482f6a54b45340d651b180da46c28e1c1730a7e1302349c3b123851a362d085dc8c3f1a4c2ba868c8c3b187c2b9861ca547125c280529f8132030a94ec3a906354a5e94b929d253d4a862b885730c714a7e94b90dea53b1bb488b529b9016218a94cc5a52325078e0e5803704d6078a94bc6ef0dd2438a94ac63f25054a4e04c80f6818f026406352918e121c1c3b146d78c7e1a3a369c6d30af61b5a947c1d30b920822946c3a323914a2e28c851b07d14a264548809868a205c404528786264a1645287f9911a1fe2941c5c10e761b42940c27304f6093c062527f8132031293ec197018949ee240864aa4f3224443d527783aa093c01452758e7618e2939c30703e549c60108584a4df012c25350f78dd21bbc87b46658b32079c332926d8f9e21fe438887ea4d70b241b2526983a617142c2526783e6499640a8782a4c7017491c4a5fa4c6297c3298a56a4c7195432b8a9aa4c301dc3e5c7cb11221e123f5c8870fd5497e2e8925d83e2496e40a885a905b210c4165259911e1f9a92bc24d0539495676f82e31cd1494e02283e6a4a3012c1f3524f80261f24447876aa49b0f141e9524b89da13fc22252498396078a921c70b2485491e1e2858d07ea0f4a922c7910f99490e3208500a4830b8c2c7803b03c948fe2c683f90ba548f60e6805b060a07c491dc3390faa223c3fd5239849a027c07b52378d0a1ca291ac1730a7e06e2066c54507661d1a064c0c9002e0332919c7090a7a1b2c3a252318d0219bc2c2522f86f2180c38a522b9092212c409472b8e120e9c29c87550e8a17041c0851d0e5613862f89220884b14e4915442388461384212522d8e0e148433b872ca4571c243aa9229874e1d1a913c49103394896291872aa447103c38685410c561d1c1a985faa4431c1c394872b0c7e168c2c2477180960f8a3b7c0130ee21dba90fc18d0481487638486af0e8a13bc325521b8a921cdc90cc89f1089477e005800123bd485e1d891f6a42b16841f0521380fa136c8d58788a42316b42ea520f8b1e078a906c3ad0e85482e18f84c1059211fc0a95209892a126c28052078a8e0722902c5bf040d1dde04f829301ed1db63fd87ff0eda1ddc441885f24071aac2af85d2a4030b441b251ff8a3e11228fec5bd07e147ee164831ca3f3478c3fe51f78e121d228fac8710ffd47ce23f8500a3e30f941f391ef8a3e14023cfc8910f3d47b6447886ca3d70df40e451e9889e114c25c85009c8f391c7228500a3cf210c41051a3891e468a8f2c83323c722443e547d3895e136a097c12f06c91dee3bd87d2a3c3065c05051a3815a468a8efc4db233e0f528d5c8711069331e1738cc68f7b46ac3de51dd8a36102423a8444a3b7115c8ea51cfa39e1ef28ecc62105451e063de878123af21142a451d588aa0a8a8e9c0a1005147460e98208a39f228442251cd8292053401451cb81ea472612682a2a38f147c25251c5a35a15228e1c7090a8218dc3a351c183a6172c1044791910e1e428dfcd850e9a36328dec8710f41219e4438866a37718fc34451b99b6e185462151b78a3611128dac7070e5546ce448881aa363172c103482f914220ba8d7d16f108d46b644a8846a357228444951a99042210c3e851a78a46112a8d2c37f22fd468e005800107a2468626d919f90362244419519d8fea22343da519b849a45b23a1c7090e85466640d889110b9465e1c9839d18cd465632a83750e25464e2f8861891331fd44468898a323093414f518f8b7617728c6c24d0c2609ca2f3c5710da117962f285710bcd462e3be889aa313028c2fe917ea30f05441ed84aca30b227c449517586e645d2192c32523070d64153518183aa075c1b2517f849a09da8beca890572306a8bdc40d0a0145e615d8a88a2ef1c1c1c386150e59456e381915aa2eb1c0c28b86550e2545ce8ae83bca2e3203c8b7c8970f6545b61c182708fe7225c3f9516b917a00a28b4c0c104f1459e1ed8028a2cb04e432684a6a2c70b248b0c24d07060d928afc5170339457644a880ea2b7145c38951598b4e0f9a8abc7c9102b223c3ea477f8efe2052427c76d109e15ba8aac12d0051454e23f84a6912b225c44a5151901a453e45087bca29b229c3e2c84b0f89227e450889ea297028c13b5149870609ca8a3c89f114220323bec77d0f714516285836d0339450e2968391035945062fd835f0a01) (q (ReplayFast.packedGroup 6 0x3f4c0809007013206dc36d80f91d1e3a2c0d9846308ba4c340e490950312151c1e9902d23bf206c24788911066137a410c1b70fa64b748519089020e3f4c08090070db603e494981b320aa014c184930f00f21e2c421880106760acc5b347d3a14a01bc11b81d3036e17642ed81071fa6040480380990db63a3c74586f721421f4c22e846310664c3444892fd21291ece0838fd28f4317ac3034749a05a0b860948164836f4bac07c8e8f1d1606dc85192ad00aa014c028810720fa41548038fd303a6026484481b325260a5c14d845d08c61d24986909507a6208440d881f10862244438880110661e84170902d0607011c8aa42e18dce0024000848f23be051426f82e10a8e142c0e4819f076e1ecc19d889706061a943df81a916954ab60db90a325fe41f495792bf255a16dc0e681f3060e4222957d30b261e06dc85192ff20fa16dc0e680f9262241540d9929304fa4aba988d30f0b6e073418692ad03e54bfe0838fd325fe4c3e2de8e8f1d1600ac019802f212a40b42d083e507ce10f421683f1092e4c0297fd30b020e3f4c0e98e8f1d16026422e846325fe4c362d0804907ca0f9c21e802909061402985c101200d4c0e04c85bd07a64254024802907e2118c24384c08c5315f401441b78c524c240db93028eef1674220c049087e0f920dbc6292612041c7e98101200e16ec07c8e8f1d1606dc84a83d3103622443c2844120aa1b4e02980788883074c18c84bf0366082422e84630daa1b4c3bb82970c7e191c322869303120d9428084a90e4215542208524836f06dc9775309820e3f4c019802f212a40b421f92f8a60f10f421685008c5316ec7478e8b0202041c8038fd30c5200cc0179095205a4be41f8843d085a118c982c4b70a0118a63149303a0fa0154037823725de4bfe03c92ff21294c0629d85008c5342742dd81d30c52081c9778319212a4154019805300f24bfe3c2889125fb206c1e9462983a616ec07c8e8f1d16040408390071fa606dc84a803307a6208440d8843112221cc3c2807900a6415418c84bf04121194369827d213e1cbc2f5862887a700cc1e281071fa60f4c1ea8415091e4be481641b78b4206da97cc04701f2040493f90068e7b011c06241b78132074c02483e507ce00a421e842d0906140429d81b7252615040fb86d2824f426c09392eb0e79499e2df85de8e7b158c2ad92f921461cf483e908900aa0c1c933473da5ee01ec3c6880b107216fc36d85870e794bee85290950dee165c85052f9a5ba4bda18bc6af0b090c5618a831706c94bde2c383ba824f4bac09352f59016222a428c89110a215ba979c1d3040d4bc64478882a5df16f4976c5a10bc54bae11690888007000c0b252d38046032a093d09b25a6049a3e9c3f10d5a1f4a969c07b0f1a202c41c92d30db616f42ce873d87e212bc39e84daa5d31bdc85246ad89161ab296bd09f08ca401a939c5b724e501f62f8861a80f701ec000807ca5a716f42ce85dca5974b5c38c824d22da187a941c2590c35127e969861685df18fc38c8688824f426c84e82ef20fa422402a85bd00f61e2c42187dd024e127c928c305060e41548519213897e0fc224fc1cd03e616dc96e90a2824f127c909812720aa33c418390a3097e47f2093c05500f61e14448881b0f16210c9098783111e1e94400878d101620e4182833905ae049a24fd2130b7a127a909c6db0dda42846b5c59f077517e625f9054877716f42ee42efa112074c84e85bd05de46c48e085f90776176c1f884af1ad60004015803300f642543c683e71016122c41c84da9ad7484c39ec48b214a1bdc85086ad891a124484a925120590eee356905505de47042de806f07e22a2c0b980eb163a049405181c10386346c6b583bb2286142c0cf871ba2de1efa356c1d305de4704037815500a601ec3c1888f0f264294356830921461bd438d471d84aa0d9238dc27d1516064407581c1200e049468d80dd008e0c9c0478029028e32e2356c05300f61e2c42190a50f06223c3d288010f1a202c41c87851122206c0aa85bd00de0ce416b81270dea1bdc1f890a1095e4b2c26d848d212917e62de8e8f0db61b9c37690a5214642842cf863f2506161412a840f0bf50bbe2de82ef093f127c82a817907e1127e17e805300f61e143c6878b0f0622444058843111e206c41c888b10021e9419d833905ae049c24f90a30962136c26e81670a0a14b41c885f921491aa635685650d5117e674686f7214218f435586a90b66486a24fc5bd0d7e0fc224cc03325a1049e029806f093e42541e2803307aa0f4c24c848b091e107c851902d1fa612c4023812702c9127e0aa85bd07e212bc0c884db02ca012c2458127824e054a24cc03307aa4b4424590a10b3e1b5a177c2fd03a616f436d86e70dda429485190a106320c5418b859f0c7e41542c2805300f61e0c44787a505de4ba40b242ef8c7e3a3c7458127025240b424f8499096e12f428085f906ca0bbc38e868a893318fc367873d081e140424c8488893f127c38d8688a5d316f425783f0a5cf07341829267a4ce01ea972c28503e14b7637a90a4a56b16c418286ef256a496c96e52e3911e1e0c03c52e18b821cec94192df8afe18e296ec5890ba54b6e0c4902ca5b30a1c0f852d78e324b5630c92d38afe1a22968c3c50b2e12341ea52cba5964b3e0258190a59b) (ReplayFast.packedGroup 6 0x16b42e84cc78be6140252ac04b03a63a3c7458101020e401c7e9806501324be4014843d085a04c498048898be21c6430b4883a5361e3243dc637242d1ece25e93048f471f5444785f98f0601ca231c4630a010a4e03592128413040403942078bfe197a050d089040e41f410a820720fa17e485185b704121b6c844909b0b7a028403083f107a612bc0e690a50dee428431e86ab111221c43ed82928f27016c95446ad8a3e129a2fcd31104110eee0bc8320852707cc0f78059050e4b5a104d08904124284376909b01420a4c1dd400d801a0372149c5a1198d08266b5909a8143081c83e90890142426c7b7805504360a4c00a806b20aa0c142fc90a30b6e12c41fd820925524254850902d0b4212841f345f9a1364b7497742939ede081c83e9089213616f40508e8f1d160fc425783d30a760a4c8508209214612fc25b83fb212a16840c8804b07ce0f9424e930e8527426c97492ee8413086c02a85b70dc2357a103d089213616f40e9806d07e21ecc36d8209046a081410386bf21460a4c850863d031e40b4173921f205a428484a930b110205e440590550f464962149d2e9213508263d986db213616f4050806d07e212bc0e990891d1a3dbc2fc83fb212a168498a90a10d5a4c5c851863d05261884232845b200e08b4028810100e61e143c6878b0f0622444058843111e21ec41c888b10021e4c26c888301ba09f410482fd0d561aa42ad85090cbd220e84d85bd00da0fc429d81d31d1e3a2c047809126251aa635492cd06751d26295921a85274c5c8518f6f262a426c05083fb212a16843d986db0b7a01b41f8853b21121d241849055097249bc84d90890f661b6c7b79315262e1d2417e85bd014201b41f890a30612415425c853b03a6082490b86fb07f642542d090a10d5a3a3c745845d052603bc0758501261a3f4c0838a971ede3f4c08390a12112127429085190a3e40b417b876505ce0f0452a8271016228ca3a4d0a3213e16cc850863d213602841fd90950b4201b42de83f1095e1aac445880b0f5e220c23f84b907ce415402580530e91220e851909f0b66426c2de806d07e212bc850863d0d56220c44787fb0a761304116833905ce4b6a98bd09b25ba1eca98ad09b25d21eca989d30d1fa51ece84d85bd21124bbc3d982350bc6167c85086ed198f063c66352efa13602847b783fb25dd49be23384e908120f94937921487770eec84d486591222192988d2dd21354c3e2048500a617165c2498662a477086c183923b0fa54c0e447879290df221c43752ff84d2164c20f87a0a5fb494415f52f7a5524b1243ac7df101621d2401c8a110060d12972c7ab10e21e22050d2e501414bbe95c9094a5cb01b4033900700c23dbc035804f25c94bae2ed8584a5cb41f4844821b20aa0c1495852b98b7a1a32958c1cd02020a1403d926503d94966094848f007a05128f8c38305f1468e0e6821725c912b629b8558824f18fc367407d8b3a01f2050d09b024e3dbc050818d0b7a0fc4257905523e2422407c808d095a01140218041212a40b47e983c52562468c36d85e30b3e49628f8d08920aa16f41f88235011241f41e9818f23e2273467751f1846a41f402d908907a6082c29d84af1d1e3a2c816925925724aa42cf90a30ab6159c2da84b70ac6427c84a845b23e14ae6105823520fa016c2db92a8a5634ac436d92f6998f4254816848f2112428417b84a9198d12b617e830509594ac697b85630b0e4baa92cd02d2112428417b86ed24b102860938f6f213616f41f880a1257242240bc91d320fa0f4c10a8b82a3a7074c8d840a1a57202842de818f07e242248e9907d139a0f4c9588a64a3a70fc4816853b1d16074c10291b107521afc18f84c106b20b3c27b847f23a602345438045091e42528e9c085023a045c8e952b9a11202842de83f1046a41f41e9818d25714afe95980dca57308d44e69205811629926afc7d30c7a1aac97a87de939b1afc19040a1a11216f41f89205097e428c3738a8b01424bbc2f190950b3e42842468d5f03164ae2050c5bd07e212fc85186e7139a3a2c11a808720fa0c1c678817f023a045c014900708220a14050825318e9481684490550b7a481483e8305257e022c54586ed2142167c2ee5205a11216f41f882350f66178c84a859f21421bb42468d5f031e4ae2256d07d03a64812254c4a909ce12b297dc37f04e14bde094848f02ca136c3d7880b10714bb60b2812925894bae37390a30b76177a95fd089256202345148a8b14ca010c19a833714a629d4164837d05e14ac683e9089022e401c10a828517062d7c94e83a9255f0d6414e525985ce32e2928d2590fa91ece2df823525d9158e01e848f02520f540b28819036f223c3d24127a136049c3d99089045a17e42de81b70ac6156c957907d00aa01e43c588430fba49440f952afa55e06dc0e9930b1d1e3a2c04c846308ba4c3497d52afa5ee06da956c3090d5549ce2b1855b060a07ca0dbd2eb036d208620484668fa7073493945f9a61e4afa1e9c307060a17e485141b78fa6041c7e98101200e02640db86db1d1e3a2c84492dd2146208413e85bd261e4abc83e81d3040e4ab417e83b706761ff4448881b07a6118c22e930d21294abe02a85b725614ab60db92dd03a6041c7e9930f0202401c956905500a601e43c2889110364c0a956c1d3020e))) (q (ReplayFast.packedGroup 6 0x1bc417747c7902e1f1a3ddc8170f751fc642587f09017212c424477590161dd23c6c80b0f19101e42184068ef3210c3bc4837908620da3d6c8430f591e6e421879a904f21dc413479d90ee1e723fac88d0fe91fbe44b87ee8fcb225c3f24805914220123fbc8a10fed20ae443882a8fc722443f147e191221f823c7c8910f1d1dae447876a8adf21642b7483b90ae15ba412c8550add201e429856e89c7210427148059076138a3f8c83f09c51fbe41e84e2880f20942034345900e0d123f2c80506890b1e3f882c68fc71fbc163424b8fc6092a3f0c7e104951dd63f2824a80271dd400947738ee6004a3b5c76b00251de63bc801290db1c642d192d490c715fc30c48398e1649ea0f1c59503c520d60c9923490671c1c912481b84524902400c709245104de0ca81368c971c2c32547418e121d023a2c7090e891d1e3848746840b074c10245fb8e1a17ea394c7070e511c9e38387268e4b1c1c39242d583ae0b520dcc19303711cb6383872c8fff0dec8ad47df8a8221ea149c5c705251ebe1d69232819b1c2406647ab80da47023d2c52322ed1e6621983e48edb0d641a9831c877305a401443018b9e09ee2ae862683e71d9c33b876481430cec0c680a082c316c40e68bd503e5028613d905502c2015c80387df0b960cec02f8465213e0fc429d908901421bbc2d6822f1d160cec7478301212a17a4850858b0b9e217c43887ff06720b9c962430181420fe484e427b8142422482a81610fbe172c19d805f07e20c2485186ef096e015c8038465213e16b429d822f001200047458e8f04f61ebc1fc902d212a17a441990a10b9e1244173885d0f3e051213dc0a1211241540b087df0676017c18490a30dde015c80382fd238203d40ad881b163909d613a834b04f5069e274846682c30cec9628e8f06763a2c1dc87df0b96017c1f8853b01420fe484a85e92142069c8038161008a422437784af20aa0b8417387ab0f5a21c4421879910020c0410583388bd301142d3925307ca126c24a930e8603172c19d805f03a60814046827d01f2047452a41a786764b1405087df0b960cec02f83b908ca427c2d6816107f2425402290890dde0fc429d84af20aa0b843d587ad022e21c4421808d10be2004105833905ce42842e785a7106611fc929416186764b141dc87df0b960cec02f83f10a7602841fc90952112415418490a3096e0bf48e0830103a63a2c7478e8d02721db480381610b5a427c22d86370c5e0a6428092c90372140c85082f709220b9c57b8cc519b2069c28c921b199d058609c876d200e415409483b90fbe172c19d805f07e214ec05083f9212a422418490a3096e20cc17e91d3238209f41058301008a1bbc25781d31d163a3c74685cf10b6217c44788710f4a21b441a8161034e17a484f845b0c6e18bc28092c90a06428417b849105ce136490d8cd88bd3188431384670bd213a420492c9094e0f8a419c33b008a3a2c747858710664c3c1f2476d8fbe0cec17e91d30b96017c1dc83f12112415418490a3096e470413e820b01420fe484a80450dde14ec0e98e8b1d1e0a6c22e80ef213e140401485ad026e191c41985cf10b6223c43686270bd217ac3b6858490670cec05085870b16494c24d90a089bf4b448cf84de9063016c0e682e1254e4aaa3efc33b20aa41f402d80a10b62422410e92f710620cea1dcd0550676028484486ef077241f40e685b1043a0c1495587df101620e4431923f0ba642542c392530916136c418c4af09624aec85147af831e0cea1dcc5cb20aa422405086ef0676018411783f1095e4a8c40d90a306120ee440587af25d9206e2e5833b00c20fc425780a121121afc8e991c11062425484480a10dde0cec85286f12142123426d88331122206c3ea92c4a54702843778d6ca13b028411786ef067616b484e92c48fab00f43ea51b1843246c292fc5f10c2d11062d28440a2c70ea48b147b98f720d144258806a4bb202c3ef521f881a1122908c219039a4844143925ca407102422451b1839a0a1c92f51998a7a485a84ec03d247e46643ea4fd3a5ea1eba7b7c21d0dca1f4c5ead25b0ba5295606e80911fa51f561e2858d25851e2e09885008edb169484e46a9893a4a8a1dcc5af077114160e6829103e10f561e283d489bb07340f943d381f601da177c5a305dd0ee6431888b24050cee7b7921f095e028420282310b9a3a3484482410676415425f90a309ba474c83e805507a61f4c3ef880b07711376844833b02f241521dcc6ef0b5e1db441c88631116136c26e92110a0a1aa219dc0a1080a08c4029833b20fa07342d883d3256a4b9c0f9909d0faa4c24971433b80a612bc05084050462074c8d882fd259a40b419d807b00f22954019909486770bf402980a10dde12bc20282311d1a1e343c587831016210c447883910c6222c40087a509b61374908833b02ce14141dc852d0d52486c85186bf0d962f52966c053259a4b9417052cd805e01e2954c0ef0051487e7b7908901421bbc2e68241080a08c45d292a920aa01ac0c483f1205a172c017907d00aa487a954c0a1080a08c425880532146171c1f8806d00ce41f480385b102024b9a94dc1cd25b1487e050823100f21e343c5880b1086218c3ee9211243e427c937c5c307e1487e050806d00ce41f484d9006a427074c18c91b0a13716c48d14d5f8b1a) (q (ReplayFast.packedGroup 6 0x42ba912c2192112496c91f490da482175a3edd1e310ba1742180c301022e1f6c93d48b188fe4c023edc301023a407c02b81cb06023fec13a803704c602440c7904b0252022c878822105c624349274793807e166c2ae82e30b9f208c3bd81e48abb123c1ea4301831a41cc4588ffb0082173c80f805700c20c048938ced23fa023486684af04160a14878830503da1f6c17d82e125550c0603085cf203e3cbc79685cd060216c42d690cd225e4b0c87886ef111e14ec22a911b07fe04142eb8a8b0aba1bf42f4910a860341cc2e7901f00ae1e4c18092732199157642e91b3254d0c062578061203e0a1410c81f124de1f6440a912f10de216c91283010aba13344384793a0e649cc8668219031e412c3c990f0a4e701844588ffb0082223c046853b21e242bc260847f259642bc2c790f10dde082c02092730ba6442c1ff83e30866446a953c7d5255549ce105923f24831bbc87845cf91623fec020805d0b9e02326b5c2cf063d173e4588ffb21e2173c36d86ef0dda449c6b5913290bf16e42ee45cf808241cc857820b254e1ff43fd91f523c6205442f85cf2482449c11a90cd00b607b41439272a4834b1485745cf80ba0bf418290cd19da4904893912f0b1e16b42e752a7a15e082c95382fd25aa0c14893823521994b56857820b00ba17342c78239248244bc2d685cf259721748f192c590364aaa953c33905c64aaa458d0731162407c95392cb0416028c8578275006e098c51b92c5221643c4022818f215e412c09482e31466078417b87cf0b4e46f41f3848b02894a9e08592a6a59b166c92491a907a94b2e02e80a3011a011488590af04ea098c9628b53044243c2962c3f3254d4b0e11790f0916322c495552bf86a609da458d073025203f4048805721e242bc01a80a30396088413182e304ea22c4927d24f03c14ad601e83c50252224492c52b38a762082958c06101194aae0c7904aa54f115c88d52a3a37a1f3a5c3c321060a2e1a063c03f0b1e174442e91b323c64934924841504b2031a93dc18d20e549ce232912ea13b16c484e444d8b62087c0f84447888e13a422643d1807a0f42920c29b0b8a474291dc6690b0948de2ae9224a46b0b24178523385a220e2917c2550b0948a627784f708cd489e25886aaa44b0a24313521b8af2185a908c5430371483e7b7841b103948162dc859d0bbd429610c90a4a3bf1064923481d903a11ca814c48f20510f4624783d090db1bdc43651c18812110a8d8c51d0e49468e40287b0a33f477c3ea51958a32129284ed09d20f9429683e88152149461e8d9917790ba175a8adc58d0dde05827b7c0391edd42a62cb83d48f2b1e5406e509b8a860eac0dc5089850a07c2841d1f50025416e01a85ab8b56037282bc045200f16841f240dfa00e037a450c2851141414e95f81ec8ac7018444791fd0ac6010408e823901194146233904f8812402e04e80c4a003123c844479f8f3e1e9a676c23500be0232093c5bb0de6049a44bca6d02be2a7a42cc1d30b8a4bcc01482cf026d1dce44b908b043241e22d5c7970ee5158e2d5818d01422164676902d0ac53f46204844490af123c543481d905620722b1c0a10b5621640c680612576223c0c7832110ae015c805856301fe3f447e78fd920023f32805d0a920fe0c348ad4563a016421c815909120f20f142c6830d0ac5402e805907b2052420c1e2858d0612158e2588562a0170c1410e92051705215e82b905120a6416c827858d00b2215a800c58d10ad216603091fd213516ae0c688590b5633b680080612576223c8059005061a12c41908cec90b340b442c515b896233b28a0c3e507c6169c25350a590b6175e2eb855b0ba9428e048876ea0b316949014e8b8942456242cc06124de01141f8857107ca102423385370a86150427783e70a3e223c95d85ab031a063c2538239064202340e090a310b23a2c82c8b1c9d173a2c84886e3211541666b3815f19e1216682c905720a2413c7458858a14707cc37f502d80c247f22d5c0610b5540262dc85e08b5747f42d54fb78a8a06e22d5c061008a3edc04680f901420fc444785ab205a402444b821921153f5620691e0864b0ea41924fb781423f547db810b21453f567ea90a384160fc444785ab20113f5607f8fd4a143106c926509f8b3a178284ed25b20a9426e1ff83f3212d425640683bca11341542c6803d10ba46cc1ea5009a01240b402c828503e21f643cb80dd01223f561ff8fd4a0fb016414285b103e141562c685d090b3016442c500987fe4022816c3ff20fd401e95981ec9edf106c9234e8f8e0218fc37f4e8d8b4a0f92745c6e70dde42a25eac3a90639295620880289143037495981f0912f08bc10a907e8b1316242e74891a37a004a447c5cb07e122362d192ca910f142c913487b842e4ac243bc21b25cd19960e5866490e316c48d848598b62484242bc5b11edd215602a923a90a71c348a0484b80a2426a424c0552345210e02d92729083072c907483f8e0648ba395c707246d10963958424907b147c8c347178e061c5a0f3c1cb03cd07860e581e083cb072c0f243d1878a0f421ebc3c507ad07d60e681f483db07340f641f1839a07c20f7c1cd03dd1cce38287328e731c1439c47358e0a1cd2398c7050e61205e38191948e271c0c38947158e061c5239bc7050e6d1f561fc87d485df) (ReplayFast.packedGroup 6 0x33c8ec53858d721d129c1c34b068e0d240fb829f0e760c72286c52b0a1920fe289883e9133197444c538183f200a29bfc75726fb19e4394537b8822038c8f0537984024a729a4c52f26914dde32687fea6eb0e4c39a53738be2168c30b5371913a4c9a9b7c3750cba1c4a9b6c2cb05e14d3628e83870a721d341d691b50e8a1d1c305934ca6cf02ec9b35369849a03ac31b9368a6d709349b4c3b105454d9e05a8028a6cb0b2417a53638cee4d629b0c5a507cd4d7e34a815506414d7629992dca6b7129c27b8448a6b30e1c3ab93578a3a1ca29aac14f094d4d4e0f4831091330dd444c8712a6a31fe43e0534f8b4e0f929a6c5c124414d2e2418136a6931a5c39a534786f6145c2fe8714a68b0bcc942c71904e507ae34c82c503d61cd49428310a6870fac2c253418c9a0bd299fc1eb06214cf60328028a677194c32a8cb295c30e741cf8ae0a6730e7c39a9337a29a06ba99ac0a304e14cce05185fd04ed226644c82eca663228c44a8816a65f0d64139532d88fe128a995c35304e54ca628786530e254c9e32987fea6474614389531d8fe2229a98bc6a50e694b761cc850d8d321cd216ec2dd1005108696e842083430dc428680b10286068296ec8270f6d47e613891a184a2185a899c4a7224f128c88dc04b1d19442e2d1868b0afe185a878c1550d2a0c7a3e1c1f705391e763ce87c2a19b166c96550a984423fea01ec48f007a46841ea507384424b2a825c5a10bc1407e97482e523f121ee2cf887a841301441044ffb807e4ba48d492d09f5b043403d43018062041c9309310825b0c04232812c921b16c42c785d090f716e437b85de8b1714e43a2449d892642a2180d0f1093a0c047d6901f00a22434866858b20e60c1443d458b8312412a24ec49d263a442a24ec58b09393cbe3c1881510953a2e3c6807a8b17243486683011f5a086c878449d893a3fec80f83011f5a3a2c89393052236040c96e858a9d170c047d6901f080a04042c5d317121a43341808fad203e1e0c40a858b1096449a2c5c49d1ff6412c025812d1e5e3cb42d083e507ce10b423086a8893b412c025890d219a407c1808fad093a449c10f85b11d1644cc2c584050dd20f4c44185d2893b1684825804b07ca102482585a100960f9c24e83e5025a028c22a8448a26f00bc1fd855ca097412c1808fad21e22434866821b005e407c02891370ab64c8c88d810300e61e0c40a9088a64b0b8c0f05137a26e446c991c455025944de1808fad209600bc48690cd21e2086c80f8051020601cc3c291b3025a44dc89385b90802157488593218b424c7e11b85e0a26f412c48690cd06023eb410f802f203e014408087a320f942be111859905d201cc3e581e4921b2434893901f025a17148789137215d4b4e9698152a63b0c041fd8fac8c87190c16a513786023eb4116803102020144039878523c64ba489992f5226d4c4e3c491f50671243680f931306023eb4118810100f64af4430890ca6374af4039531980920f8a98bc30100f63eb2988c58f25954b5e95e924190c2175a91bc7eb057d44be0c4831e8d1f15fc2b9868e8fb7163c2d687db25950f4e016805107a5175602a929a825b48dc95e8861262244bc09691270b5a4b5c92085d4a46f4c4491b8ffb25ae0c047d69315820e01ea989c301080a3eb2988c3011f5a04b42029126a46f04b489383011f5a101491b52a3a546079297bc415249948de97b92d706023eb4988901f00a201e4988901f225e04b489385ad25ae1e0c95e91ed10c248dc2e853118226115c88d83011f5a043454452f786024bdc7d6530b8ba24bbe43092bd00f504b61808fad025a043488d845725dd4c162d083028f33012c745430380921e62096d2ef25ae0c047d68457223604b4000805300aa41cc866840100f61e1498291b3221642bc22b911b06023eb420081d300ce42849858ffb20960264181412da5de115c88d83011f5a1004096530d84c60afa096d2d706023eb4096904b005e01cc3c291b325de4c1488590af26170c047d6802f2613166c2ae53058f0e20ac3c291e308ae446c0338f2f1e5a16848fe845d08e6105490a83e5116242bc024849b1ff644cc2cc92ca825b4bbc22b911b06023eb496e92f7225e4bbc22b911b00ce4b5c1808fad00ee1e143c18787236620543f5882b253643340e993091ff602640239305005204b48395309a612012c85790a122154c2623984150836401c885530582aa44bc96b929b219a074c97784572236019c2de8099008e4c148e88029059e0c7c1a3835304e611cc20a80ca88c71174231529b8b6a4a6a982c04725de4b5c13e82bf04b2044c94f52efa03e4bbc87852f988e620ac3c352ef86023eb497792f7806242ba977c3011f5a0404897805125ae4bbc3c2878323c6205497b90cd0b7e44dc85792f525d244ca97bc5b510914ba617292e8a5eb167c37b85dca5df0c040398faca5db166c92652e98b320792850c59b21414b9e0a782f4a5cb102c2fd52e385920c7a8fcd1f906714a8e9518144a5bb0c042008faca5b7024414880dca5b3172c10252d7a1e20c041168faca5ab11a420d844716a94aae02c92aaa59700dc1319248a58b00f417181e4a587016c18284dca557024407e88a0a54f0b241d4831ea4f713942605273870645fa92dc5bd0bc1493e0a79152a47f05b409b43018602)))) (q (q (ReplayFast.packedGroup 6 0x4742303c22d005608220f1c6db045a041c134802b05fa39bc3c287890f1e47d4059841f1d0e012c727833905ce3a9437b8e9c8237078c08d82c1844608b4741411b83c64fcc160811b07962f6c2c9c2211bbd046e1608dc904d20d341af827706aa046c15184ff09da112c6f2841f01d620ac51c42c186be0d5408d82a3022e4fcc02281e30582164c5ed82211d91164e1af835502364fcc9f384ed09fe0114225804303c600ac1a682770b26383420f8a390216476c05045938442164c20f8e128bab124c1748bec8b27164c2f5860710d221ac8f3877b07ae079c0a18e5485833a641108ed883c70d7c08d827d27e600ac1a682770582078c2ea8bdb04ca165492487cd10ce49446fa80451de949465ed859504ca0d7c1aa85eb0c0e20ac02291db27dd20ae1af835524a117561a6835f04ee09f40f18355054613fc27683cb0896175441592519b92042c8ed8de8905713b427f83cb08964f9c4158e0c8bab164c015826524921f3443385d51c4637d4415c41f01122d522eac593079617ac2ea860683c700ac41581e31b92011470b93e71c1a164c15f924910cb478c3f441e384d20afc3f4886523c64bfc0f18bdb9d0e01146eb482b89fe13b47118df504d201142258ef5083e2d540438a3885830d7c1aa811b054609f49f9802b27ce0b042ca92490f9a1fac15f835f06aa043408391db1c31181622b8f0c8bab115c9f742c180564f9c7068107057e1fa43f6878f257a01cc00380b3083a115c050411ba7e60d341af827727ce50045ed85d50582375c083860502364944740411b97b60b0430285d51bae041c1a6835f04ee4fcca0093e7032e064c2e591d11cde1e1c3f5882b280a38bc07b811b0142107420084729cdf041c015807300a639bc0bc888e8c0b375c10593ed046208142df8e9085832f6c160820b27da088c11282050b7e37b2160c5950baa2f6c1a6835f04ee4fcca0085eb27ce065c0c981e30f9a219c3f58607280a10741608de90c763732160c5d5069a0d7c13b93f3280217ac9f3859503c61f344338607083a1faca0286050fa2041c15f82c1050e4ff408393e727e600aca0487ab257a223c0bc807300a639caa04c34d06be09dc51f811b076e1c3c1aa835b08f2223c3d593a70eca392a9fec197032638cc758863b823603da2eacbdb069a0d7c13b93f328024f9c27684f509fe13ec429802b1c1a37242ca822324921f2440a863b0baa384231dc5eb1c1a1654015822324921f34433860723c621743e892bd0f924ff470d85bf23a218ec9f293eea80f0824702463b9c2638340e5801b069a0d6c02585a11c0e0bc42c282e30c7624b45ec884f0b66189471386c317f14ff62d684050ba12f6e1a6835f04ee4fcca0093e717b638349fe820b044a083470d93ff1c214ff62ca80450bd600ac92487cd10ce181c9f781191c0a0a240448b4e8233065c0c9811897b713b427f93f3008a112c1a6835f04ee50042f593e7032e064c9fe8bdb0b2a078c3e688670fd64bfc30393ef280a046471c5405851203f415f4bdb808a065c0c98e87083e2f6c5aa8289010e03dc71753fd808a50149fe8e86a80b082c0228225041a501420f8eed27fe3abaa02cbdb0562500e0428a38a8034f9c27f84ed1c463a64a0194051bea01142258ef5083e2d54112820d28015016a018e230056041c1118a2503c61f343e88791257a388c0839405023608247225405a80e388aa01c5951c4600ac10581e30f9a1f443c892bd23ce50140228df5020e500ca03cf0d083a501aa01c20b09fe13d427684fb0412500aa03c0b3000e01caa02ce23005613fc276819308963bd420f8bdb159e4934a0280891be9501627f84f509da13ec08383f701663c3406b940388ae391aa00ceb91e3a4ffe2df8204a7fb107c6145251850e16d402a82bf24a207c29fdc0771107220c82a53f3869a0d7c13b93e7032a065c9f953e7a7f64f9c70f53fb84c609a474a53f9a7f20a241428eb8a7f313fc27a84ed09f638cc1438e46a7ef065c0c9847701ed4fd675782851c714fce4a18028a7e30e441de53efa7de107420c8e16a7df386420f8ee8a7db4fb410682231bb54fb674082171bad4fae9f5822504323a029f5ce91041a3aca08cc11901ed4fa60ca8197125200a29f3c2651c194f9610484571c091cae29083850e554f8e058819ea7c307dc11f53df829e06429eec4cf09a22a2a9edca49099e291a9ecc5a50b46128a9ebc53f0d7e060c26048118ff220429eac70d27a717dc28053d183aa074c14e53cf8a561c1428587eea79b094c15153cb8ce21a0c2c253c98a164f0a286c3990a194f1e28593c3278b46bc2a444f189ee13c426053c386ee02ac0cf53c1874a0ecc3b353bf8812112a9dec3f707ea3ea29ddd1051f32100c88453b99ee6429c10f9080a76f07e411b53b583fa08da9d9c63705414ec61d882a58d6e14f43a242a1854a0d4c15053af8a764eb60b684c0a7571adc3ef53a983ee0c829d3c6cb272132769d38cb9065e32729d3c333064e33c29d2c1f727471db414f53a187621d1a9cfc6550cae35829cec509102d4e6e2438136a733010c0465397870246d29cac4e709814e4e149888f06394e460bc831ea71f0e7c2998736a71b14f4400538b882247829a0c13926814b7e2bd92dea5131c1434c82c525121cd29c4c64509114e1e12d82eaa3b3) (q (ReplayFast.packedGroup 6 0x37ee016805500ee1e143c191e3102a4a6c74c90cd1de9220e3c485bd26411e260a881e306be0d3470d8ded1d66041c10b88831e3a09c4748823b04c61e24512484990923a8a441c055042e041c143929b0fb21fac15f878784c63a42346c4571c7d05460f181511bda0d7c22a835508ae0a8c3468e1b1c7e024478e828900a2041c01680dd0f2e1e1c104468d8416085c96c8eb282a30d7c1a6827102a118ee01680331c2d0546003868d02a218ec22b88828c7711541af83550c76115c151463b88aa001c346863b0b3a0d341aa84ed09f64fdc6fd8eab1e664fe42de83c308ea4bd452584a327b53cce1a6835506b616fc8e885dd07861bd418f817923f93aae23b863a9c8b085c1168eaa9bf718ec23b8bd9949a29f451cc2ab147d18ee1a6863b000e1a340cb81950b3a186c2c080290c3a13b4394857908aa0d7c1aa85e10bba08dc37a845705460d541ad91d1225e013231dc0070c3a1c640cb81950b3a186c2c08029005615e4346845506be0d541ad85e10bba082c379863b009a115c151912f23a122368be8d188c77001c346815108aa0d7c1aa819703260a7c31d888314723cd475c8e450b6e223251cc8831d8616d4725888d80a2212444687dd01224af470b83fb00ed223602888a08d1b167427684fb0862446c1f0861b0c3a15e451c868c8ccb08546ef415188aa001c6e486650c3a2f646f28dfb032e0654003859d0c321604014857f009a37fc37b888d02a21a2a6fdc41500724fdc6e68dd71bbe024407e82630b3641cc92280b297b337d41af835508ae373415182891bee0d341ad8dd71bbe0bcc13182e517b119963328de498a7124c1738c52905706540cb80288ccb375c41582630e1e00e41a6835b1bbe37fc38c8dfb1bee0bcc1728665079a2fa26fdcddf1bae0d341ad87191bee0bcc31e82e51bf61bd43768bf49c93455c0f8482b8b3620ac13180390f9a1e4472a8e489d47119471f41e39d4611540f14edd9dba0ff42018ee89dbb37a41fa8de49d473a8c0f1c1e3080a0ffc6f44ea383c610146e48df51bae098c11293110f9a1faca028e4988ae373271ac41b1aad389e08681071c31220e08081071c09181e112931083c7001c1af834d0c0e078c6e48de50b4a09c46eb822526221f6c8f18df510ba17c444186e91bee37fc38c86189107375c11285d683c7078c1188e271c1a00c42eb8861257a220a713c23125ae4c52441d3e511110c068f1917683c7001c1af834d0dde1ba43718ec904e20c040f18edc860308c47138ea306021f6c0288f3508ca39220f1c23103c60bbc7148ea506021f6c02a8f3683c708c44418e2903c63a92441c7191105222603d9315021a3862441c5a5032a065c30c861d0b02459a303cf410dde377c11880071e821bbc4418e35236621746af8fad0c0d220e37186e90f0a4af48d988611abe220c2d880330b1a0f54245924d082a3ccc4448f6f1c493d0697f823125ae4bfc1188f41230e38d2303d3ed1c323c341e98606a7db115422b8e2307a6391271ac2311c260f4c7b78e3508ae3b3297fcddf1e8308bc8bb822f23c6175c43092bd1e8237248668dd69e8300cc03d9315021a4f9470c4f338066126492683d5082a122c4448f3308aa3c3a444c5a31e6e3cd44448f409e6f168c31f82ef1e6e3b0c96ac5f124d149462d291f48ba716bc37185d2a3eb10c41f24629832a065c3144ed9860e2dba51cc677094d1756085841b1471046e51b80ad182d001e003834d06be09dc9f9811b1de24f9c27684ff0896387c2ea84551e12106c737c3f3182d21a622b8e428bab001c9f985d51be23a541a6835f04ee046c7788e1f1cde43343e6879100564f9c0218e631e5221a41aa84ed09f63b64784845723b6390c1448e55094a0f345ee4ed981124b52737c2211da921a624792cc8bab001c9f9811b1de200ac70f8e95044643343e892bd262a08241fb85d48237387c015804500964f9c74a8df11cc6088c08d886890d7014c0394869a62a082420085d59c86115c784411b84461e148f193251da9001e9f9834d06be09dc08d800710d213ec27680450086129427f844b0baa09a4737841f182e308c43583f308aa3972435c34d06b621aa737c04504d2115477493ef0216500a434c34d06be09dc9f9811b000e175422a88689cab024407e80b290d309a41a6835f04ee13fc276886890d7050c1788bea90d311246f4841d185120ae8398dde8bab00ac6e480450086385c9f38e0d1056386c2ea85b925ea38a22eace071c1a385c1a684ed06b613ec71282f909561752415c22510821f448f391df08aa3862003c00702364fcc0158e0d0b2a088c41587d1257a1194a03482ba7ce4924706400782361154003811b27e600ac415841d1e0a08c405093110fa24af423282091c7920ae27f84ed0892041c134806f02360d341af827714721e26232812483c74c443e892bd2629001e08d93f303c61e24111859525961f4495e87cd0f22041c134802b00e6001c02880b3083a181a3c4c4550235181e2328e3c83c7078c303806f046d181e0f1826900de0d341af827727da2d6a0f1ce83023616e4083826927e600ac27684fb08ca38bc0f180910c0e1e143c780b3082a107c743804b0b421a3490a92690cd6129a0f1ce83023616e4083826927e600ac71780910c0e1e143c780b3083e3a1c34681e30c5e) (ReplayFast.packedGroup 6 0x1e1c2558f05046a1992255c787014e021c2ea803703a639cc77480070be213fc276844506be0d3427d82711c4e028411281e316aa010c5a983cd0c362d5c2d184aa8f0f00dc05381d3032a065c3c38dfb811200a240ed1a924991e1e40e8007014e00dc0e98e73010e19943c3810b06be0d341388dfb241e22247558b529bf70fd44448eab16b5207600380a709fe13b401b81d31ce6111404386650f0e0d7c1a68eed083609c474882631cdd1e1e0538087000e17543c386651c351e1e05385d5006e074c7398e1707ea06540cb80291c1a08940218e071c1a0d341ad8e1305e20b8c5b945d5806e029c0e980891055021e01b80a703a639cc0ca8dfb103a082c72280871c1a386c7118e171c2600fc2c783f51abe21748d991e307aa079440d848b05ae381c0218152810f00dc05381d31ce637ec40e820b1c8a0d341af827109fe13b4222810b03a639cc27f819509ea065c0c98029010e2a1423380f704fa3ccc2ea83f50f0d391670c8ee91e1a3c1405083f90fb520766fd84ff09da00dc05381d31ce611141af834d103a391470c8f0525b209f413880a1044a181c5aa87cd015a48da722c037014e37ec40e84ff09da074c739844506be0d341aa82711056010c96c827d054639140858f3301d61752799ceed1d0e3aac7a088650c0d391670d8e1707ea3912755ceed044a3a1a40ece2703a639cc444881d07ea1e1c70d481d83a639cc4448195032e00a401580431c8a042c131841b1d2220749234e459c1a386c7118e07044a38d62d690009bf700dc05380070b3a08d42df8dfb25e5389e70c8263014122264448e169bf70d541ad902d0bc61e6e0bc81b18d7e0c7a053c0a704f6029c08b8036814f0d341af8271036200dc0038355053a37ec05393f90f3628c41318e250c0e1f448f38e271ede4fd2713c9431ce5389671f82851d6528c674082851c5d1e6e2f8834d09da167403e85b92496186431c92531c4a4ae2053c1b11bf6042c1aa835f053a0d341388037000e13fc27a84ed146215dc2be85811252098c05880a71d0238bc4ac80592496494c23380dd0f361f747138e8127d641f47484a31836237ec085835506be0a741a68271006e001c27f819509da065c73984451c6a00a472293eb1462098c74383f51d2128c65188087169d391627f84f51c8939ce0ca8197008a00a271ac1b11bf6042c1aa835f053a0d341388037000e13fc0ca84f509da065c22280291c6a4fac722c07d08cd38d6542808716bd37ee1af834d04e206c401b800709fe065427a84ed032e38447028e0d041a119c71a8029008a111470b8dfb00fa427470d4e35806e06c41aa835f053a3834708820d1c0a0414142890f011622ca713d2b90c3218e4712c6771c171d2c3944dfb89fe13b42228e1700fa0fd470d4a85950a02c451b4c2181162342444c2631d0d06c60d88eb11c3200dc1af834d06aa09c40508263041a045c14e8e3d050a2d3c04393e88363386413d8e3d01fa06c213dc35f06aa065c0c980f708ca0a7a0f1c195032e242c01441b19d6238641af834d06aa0a7471e828504e202841318a3082a30b945a8403782a2078c0ca8197006e074c014802b0362386c6f68f0504f6012c7488e5f0446098c20088890f0a478c9928ed084f7078c0a881b11bda3bb470d8f0508360fdc7138ed1045a09ea0d8c03702a2001c1af834d06b613ec2ce81b10be249a4138861b0c32492c95c888f0d621e8e334864a8ccb16742f892690b9613fc276835b09f6474c82592050d66111432586690c2d06c60d881510cca1e8c441c3fb08023ba2332c4ff02a213b40d884450cca37246f48e351bc919960a88037111e06c40cb819503a600a4015800706be0d34138804d03120b0471384f509fe119c27d88830cca38347058e131c2e014c2cd80790f0a46cc8f183d525d2122c71284c105de38a2332c2630cc9220e067819306aa0d6c51b8acd01d61eac18f86cb0d2a30843c4c533267119961608e2701423a1c20d827ba5f222220d8c197032a00dc0e9802902a213fc1af834d09ea012c138846704f6389c33281b1052606420d8c2c11bf60d341ad82f1111e13d41aa84fb23ee13040aa87890326033c07581f7143e28dc5298a8f14ca0dcc1628705073e14cc44181b09bf74b640758a2891071efc3f2825b04ba3832332c151006e0d341af827104f6389c33284011c31199627a84ff08ce223c0cb819503a600a4025802b069a0d6c20080a11cba098c33282f11d9a0b8c51980eb0f1305e43d54665844639cc435878523c64c94766463b8f5605e40c8427b832e06540e9802900960f2c6e48bdb04c6373c1a6835b1bbe0bc41718bf2806f054431d8dc91bd2376c08586650f1237d414385b51bae00dc13182bf0fd21f9c8f191ed04f649223d1cde907e637923c4c1510f123ccc441924a8ccb18ec3328dda8c7739140a88e270f12001c2ce84ff06be0d3427687a31c2201546fd8883088a18ec03b8783102a4a6c7558e229bf71e8c0a88e1907ee220c70b47a39bf61e24441802d02a2389c27f84ed088a3ccc79a87a31e6d3d069868e869e6f3ac41fb8eae8f4701543d1929a9e6b3c341fb8ef49e67001c2ce835f069a3aaa6fdc1511c4e1e24003859d09fe0d7c1a684ed110611146fd8eab8be23a8e138861a9bf700b46fd8eb11d5e3a0486691a92141))) (q (ReplayFast.packedGroup 6 0x2d8a160cb4f0582164c6eb400d801a05925a7c20b0cca4ac4434c11d00fe00da332c015008200da102c43924f907c60ca81970cc902060908868800f001c0408e0481b7166417492a28103001c6fd8081040a37c40188e9481032f6c77881f11e12020407c8869023102065a78007010607c47848bdb1de202044348e1f01222d3c1058e071d6e001c0278df11b921e0c6e980da9b93001c027807281032d3c1058e071d6e2f6c7788007009e07c478480811be2372470f85f981220a1406d85f89b934c1411d4b4f800e37245ed8ef103e23c245a780f901f621a470f4dd38522374a5a7c0cf1c0e3adc0f88f0906be0d341aa829d042e0a14513812104ee4f9c5a74e0780da001a702c0671c8537ee0358e769ba711547944dc980c237c25edc00700da3adc1028df1042e00cc5ed8007009e07c4784835f06aa019c0358e43053a39dc142810100ee291c3c1812101b6024470f4bdb840a0fec6f84933842e0a14182820924ca07b2102c061000f001c0f88f090242081478c81f11e1221a4778858d08aa3ca4499802b008237c474a83fd04562f6c926841507ed2f6e0f88f0910d23bc48d9885d1abd24ce1028f1903e23c2422a8f290b5a21a4778858d032e030c5ab845704b23adc7218e9500b20a4401f821312652d768ab924890d30124219927c87ef0d7c1a68273019108160f88f09040a0fdc6f84205800e21a41028eb7042e07c478493051de20d7c1aa845708aa390c79482a705220fec5af420590d207c4784835f06aa16fc8ed820490d307c47848007260a3bc4019820b16ba398c74a859b1daa4b143e892bd041221a25aec1f11e120d7c1a6804704e6065c06184770195228608f84bf808202321fbc35f069a065c01b8273023e010406141f187ee07c470f846906be0d34139811d097d0fde74a8df104462284721840103e2387c1af83f700920d545ab8eb7053a08dc1428b5e96af06540cb81d300da00a25aac04701950fde74a8ef10b3600fc23484ed09fe110c4508e4303e2387c0cb8b5501f22d746f883f700a22d5c03b8a250f0a09648d980cb008e44dc7314b5d86be0d340cb804104e6032a5abc2231d292d5623481f11c3e0d7c1a68a2b84e612fa512c59b007e498492449339c924922450c1f11c3e11a41af834d04e6044c25fc4ff09da065c06480c30092110a1e9c23300f507c60f88e430146019c00341f183e237c40518061000d07c605181f100da00da0f8ceb7042e028c0f8846909fe13b4224840307ee3c6477885a107ca005400341f1812203fc0288eb703e239dc01683d30f060a1406d41f19d6e01440f8840107a61e0c450881509ba0bf425f48a18b6e0a4c79644bf80a206540c9806b030e12fc09687d31da907c610b8eb681b70734981881503e207b406d856702ae1daa448c533035d222676e93fb1dd1219628b837b0e29215e8a883bc8fbb01b496c47cd8f9a1f7407d80ff1bd11f766e481031c311f366e68e05021238f23d6c19303911e1e1db81c88c0f219415f41e3806e078c0338dcc8bab0a1c97e929a83c700dc036806b06aa033c1af829d1bb60a140f18dd31bb60d541ad8ddf063608541828b5c83eb22440a241e3841600dc0368ddb00d637240488119009e377c1428dd3060a414a08cc039023203f40808dc8823300dc08c80671c09046601c81071b9a019c01b40878f5a1f7426e82b103e900e60308037869a0d7c1388007006e021c25581e3032a065c08c80391112048c4578dfa80731e1c01c8037010e001c25581e30232082c2ea88570c0e105486682630f9a1e4472a88a08c0f082c22b8e2f07f20244748823508aa3a0474c85b50c0d215e0ca84fb032e048c8b58a370086222413191c710ae393a08cc787000e00dc04384ab03c606540cb80fd144a046413189331bf504661af819506aa065c717811908b20a7c0e98dfa903b00fc2cd881d219928963c380fd114300dc04380070956078c22b8e390112063c0038037010e12ac27d85d5238e0fe4415848f0d1a001c01b80870956078c11a835f032a0d540cb845508ae00a414f93f912b920ae22b8e2c8f0f17540038037010e12ac0f1834d09ea0d5427d81931c2e3834091878707f2386c2ce85bd205a177423a81c9031a0f0c37a84c08f0f385c105818f1c261e4c70345d5810e001c01b85d5095602240f145d5832a065c2ea86658aee00a22eac195032e1754014460780b222822eac00706be0d342c08ea28957169402291f483c712ac043803706be0d341aa81e303a609c49f5890b0baa098c303811908b20a7a303c1d31c220d549e88e05050a243a2eace0d016202ac48f84771159078e2ea834d06be00dc415827103c6021c33280430056048c3c38e071cb2098c30383f9144a1f4405691e725d91e1e27d84ed008612943c3888907f2123c5d14787869a0d6c5ab814305e22d42332c04300de13b427d8bdb1c1a393c09184a5091e2d5c0558a2a8bab078c11782251d05078e01b81e31ce617520f1c4ab1c360d7c1a6801b03a609c474893eb04c6078a2eac4ab1dda175470d8037010e116471f80fd09da13ec091818f094a397c2478a968bab12ac70d8087006e175422b835f06aa0a8c96c45d59e3a0d7c1aa8eb3053e0a1c08c8e3f01fa175410a8ed08bab048c51344ab800e029e2ce925a810f00dc00380a7010e) (q (ReplayFast.packedGroup 6 0x12941788c531bed0cee14d804f040a078c16080071bda11546fa85ad16ae16bc0238de51b9e0fe4800429b809e081413d8dcd000e376c02c8ddb03c616bc22a8de51bea0a6c19d8dec853716341fc887084f7019c2e7827b08ae173c14d8205009e37d40f182c1000e13b427d8de916ae00ac02480471bca373c2528dd707e6123c2cd92cd07aa127412c91b31bee21746af8ded10da37fa2e7c04f040a044c0f1420590d200e4332820500c218a2102c665040a01840468b5704710816332927d000e065c061860d0c2608142ee866519da13fc1af84f506aa13ec03083f104f60a7423386390d6e164e0c684c08abb02fc30b455b824211ea24ec49d05d2173a102c11f0409113601f859b2491013e0278b570899128601085bd0b3a17c431c85850942177214dc19703260a6c03280f6894313d41aa835b09f61abc3a292f50c9504562de8015006e0d7c1aa83d108ca0a72027c04f00de001c08a81e906750f4600d859d069a13b42f885850c7237241e5c6170182186208ac04f0b7a0054003859d06be13d41aa84fb089a04548fe91db0bba1eac35f81790981045608a8015006e011c02482c10796043425043cb809e005401b8115009200ac16083cb00f61e148d991e307a23b249848e8287a3005401b8049008e0d341ad82f109f613b4252802b000e156c743849d07a23a7420a8ea50dee1c64885455b8582001c2ad932525d2096477c886d1dfd156e2cd92c48797045400a8037008e393c0248e590b3600ac02782c1000e13fc27a807b0f0a46cc8f192ed2492105412c807d07960322250cee91cba02843c98ecc889b013c037833b000d0f2e0898466867716f411b909e822b0fec00a803700923abc00a803700923a1c0238e59009e16f401580070b3a0b041af83551106115c8ed8ec90bba38e43d582e30db6082417e9312809f013c202804f0b26001c22083fb1dd901de0908204809f013c7488593089a013c75982c100aa04547768033079601dc3c291b30b360cec023855d1cbd11360278593022a3bb41608b57008e397c748859b079601ec3c291b3226d0f2e08681010d1a3c1219dc1151dda166c01982c1000e065c19d8077144a1e1412c91b325ee032a19dc0f9021a081478241158582001c0cb8049087e032c93e82591d2204545ab8eb2822b00c407c805500ee1e143c191e3102a492494d855b10923c72027c59300de001c250804f006600c474385af0675013e25085930796013c3ea8b5700921154774404f8b2612841e582c1009e2d5c0248ee90ba2040422b8e38809f164c25083cb009e0b0400381150b5e02847868eb10b1e181208aceaf022a015471c8101089a01da2d7c5a5060511369fc844c809f001c6f882c1002a013c036806724fa1b5c07c925100ee3abc7978e38879712842c982c1000e065c1e585d50b5e005402780670dae10e422a8205019603e412c8077144a28c422646d78dae3ac22d7c5d5094216bc3eac4551d620154160845508ca1b5e71e81011ba516be2ea858d079612842c982c1022a4fe42d78051089a040403b444d8f064af440a8861089a2d3a2d7ce330b5e181602a8870822b01bc067827b0b5e03e408a85ad1d62015444445d58942164c5ab80470baa0404302882b1cb9181630282c1020238d42d7460588ca11540808e3c8bab164c5ab804709420b0497785d51cba357c22a8e648bab0b042c992ef0942001c03d87852366478c5ed849d0baa17c422a80a11e1e21042d192828bab01bc1af83550baa0a8c12087dc8bab033c6af85af89fe13d427684fb0c0a391a250c593058212842ea8049008e212c08685af08ca17449778d5f1cca37ec3ea45d19d0e163c77a85ad261516be024810d008e0b0400386d71d0e396471c858f00a201dc3c292bd23c621840f285d105d216bc2d68ef91dfa243477a46d7821a011c16086d71bf73a2c41146d7858237ec16092ef23c616341ea848b0582001c82a85d70b5e1b6c3ea8e4f1cd6079416b86571cce168c36b490d8be218fc2d1926890970434160807b0b26175402380490036128416092bd10c2212c48692bd10c21e148d982c1000e3abc5a78e530be2170c24e90551d7616bc2d18ebf0c7e1612486c2c1257a2184486484b9d0e3a042c685b10ba1175625085930582001c5ab85d5082a10fc086884b1c0a01dc3c291b3248e3a1a702c0551d01212e2c984a10baa04345ab806f058208ec702807700a2212c03b4e05800e10fc20a82c10f0a4af48d98861248e2434757484b832a065c0278055005238cc08988ac8bab2d5c25085930582065c065927d04b203e42ea88410fa24af403b805500a2044c71945d5a4fa03e40cb80cb04b22d5c1608e8100aa175403b8e990f0620544258e048943164c1608007032e00040158033006200bc5ab810d1d0e169421f83e9019609647278e810942175474e8e990dd24294702c4651c5d2f6e20a8bdb1be137ee3c2807a9be310e421f8ee89ba73cbc03b4dc99b922d8c9104dc989ea0d541ad84fb0c961c643a24bdb8b1a49325b1c5f124e9164e01b806d00de08fc2c94b4f9d663ae46af8eae944f471438a4593806e019c036811900de0b042c98e2527f2289c0338455024a28a2513d3f90806115475882851c79164e1aa803700ce0d7c036829d023201bc513812508f20fb45af8b650992) (ReplayFast.packedGroup 6 0x4bfe0c48d5ea5fb14440ce52f98592458c1d4870d1ca54bde29d888ea5db19fc96cc14f05ed4b5e84484ff05ed4b4e1c18e4905e14b3607d8f8ea58b1d2c34952c18c66485a954c72d27964a8e12a8edca507103c31585faa4eb0e149a25273991a2cf47d68da6a4cb1f7c76485c9053d45ae8b58e98a48f0ec4319829f0b923a428b5cf0d22d6491c07c92611d0e3a546dc8e0d0c1618441d887ad1da149868b58db6a49b310c6e68d94a48f1c243838dbea48b07dc424523782960bc2917c36d0b5d48ae2d78d86a2d745ac74c52259c6a00a2907d1990391481673588a8a25f44bc6004b4f86a20d645a751f5a54a3792878cde521e206b28eac4e709ee112a8e2c1d71da945ae786824d06de45aa87bc39321ed46a60c58236a33f4e3c8ec8890a33305cc6af51879e6a07228bbc41f21ad45ae74a916d0bfa145c0518664a2cf22548b785170dae1c5405185fd24e53bb631b8eeca2b722548b783830a2e377c36b871506b24cca8a8c70d04a20d9289bc3830cfa0bca897cc4526ba2b4a758c5331d6143de449889d219b372473543b982de0ee2211c5fd084542be02e808ca14b1ae478450a19caa310a78ccf19191542760c782f6a13719b417a50898cfa0bda787c0f11e1d41f607c81c8a0e7145c38a50598586200a737ce6f144941561cd81aea0a703cc954504f832a0b2c8b0504b8a2e0dec7b7819ca003052c17b4fb7a18e41b418290e69f5b03541cd8e669edf462c3ff4f419ede3d045e34f6f866e0cb46824cf58b5e33d27a0c32f17113cde1ac829e9e6b05c46af4f3382aa0642797c38f07222b92796c5f104e53ca61c18f1d86b209c278cc0d516753c3e07680289e1b0acc6454f098a821d1277ec35906960d7c75f4ef986b20d2c1794ef5859a192a778c9ff0b093bb61d891ca9dd31adc8cc4edd881e17ea76ac2cb00513b461c1916123020b342c2462986f2145c3148e549d9b0adc5cc4e838d923a0a764c29f1d720a8a322c709242e14042e38645096e1b5275fd181245e0d9275dc391071a2c0275cc06525e53ade15d82b916b131a663482b117313ace1668364905b20b44394eb181aa06ba6bcc5af1af13abe72482f8975f16bc5d74eab85760acc5b24e9d8c8a161274cc2b918853a561c182b31c86322a748c545076647da745c6330b093a1e15d8bc49d071b0c2c24e818902128a73bc25125c939be35c87de9cd71dfc1de4e678a6206ba732c391035d398e31692e49cbf057c72ec531035939660a784a89cab145c9e14e538b0a391c101831c9c9f0b247194e4986b209e2723c6b30d7a1612722c53b08cd390e12682729c7f00ec8574e3d8b62489206fc05901bd1d263828748926701544994bdb87f2467a102c3f9040921de02a887696af10245ed429b96ae0a6a0b0c59902c128e61598a389c730eb49d34e35890e4eba435c083276900be017886a9c670e0c1794e2f80764c923edc2250fb538b6023904e9c4f00fc9664e2580b24222163c1d1058d1f8e0e887e28497073c1254775839e1dd23f0c1cf0fc1101e1e384069c470ddc7034de58a6637926ebc3991bad373e29b8dce921b14dc4864841870a210236bc37b0dad1ad62a086b48d1b146c34648a180c222825b1c5c116c5387e287936e9c3716f4825449987f6126270cc21920f9385e14485eb0c4d384e37190f69abf150c6af488f80da223a708c39f229e227c2998de5035a1a540aa84c09c1b0ec431981fb2321381e28a93e29c0b14541de917127c537ee22082709bef155c23d4df58a66224c8a7889f035e37c6144938e9bcb0e7c39a4ddf86f6145c8b78895033a4d043ff4ddb83ee4a726ebc52f262d374e29c83ad0e89373e204847508cd373628893c29b9314cc8a7889f035a0c2439a45af8a2a16ba6afc3af01ea06e2629c5c7096e0fc25edd05908892d3e16587ea94634eac512c7690d25255e0c1909a921b146c23a855891130d1c139488388ce13a42ac41f5812200d40fa4871a4321cd23e1c3a90f8521b62a283b30e8921a633f9354909748ac2a4484982e20eac18d48418cf21c9a415c359069209ca3f5c29f0546026499e47d587064cbc179477786de4ca236bc517033d1ad631886b50e811a362048475089119960cf86298f76227438a46058d6e1bea2cdc59b08cd175630a88328ba318ac2c245cf8f0206ba2d7c0ad033d166e033929289ff19b42c243178d6a0c5a250c2b3151110ee1d98fb6885710ac21d8500893f168c96a449d82264b021e8c04725a50cee816853b0b42494c82b851f08fe4c3a14dc5a107ca01b41f391fd04f7147c20488b0840b08748ad41e38b46127a0b0c2e903c90456182816080ef19dc394404f800e13fc1af819509ea0d540cb804f040a078c13d8dcd00ee37a414d87771bca0fcc19d8ddb053a0a1408a895700521284233411589fe13d408a84668677013c10280771bd20a6c0f180070eee37941f982c116ae011c6eb8dcf0f26377a14dc04f040a01dc6f48ded07fe09ec6e6810503c60b04003819705362d5c6ed8285213a41f46f287d9087e1fac0658259057d0a6e6f48ded07fe078c27684fb0092011c6f28dcf094a123c6ae407784f60d7c1aa91d504f6013c10281e3000e0a6c19d85bf093a0f4403b449d83c637346fa82891bfe377c9828de50b7e0d34276835b09f62d5c02392f51b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec1504e53859219f43368e528e3b1c3438e4295852a0c72a36c62f0c6a1612a35d46528d551a62bc8618a843227ca108705072e453c44f88910616033ca348802a8d70e8c1be929f28c60a8aa34c243054505ee0c0817b0051517e07a8d5f28b201a414e50a1a1423b428d4c2c924894286a2582ef2142516c16481f71bb60df48d482f0a81b0a849e6820100514286177940d28d2517c6db8d031b6a428432686530e060de431487b11b2a097c1be81bd029e2cec17a839720b15036a0680ab28d30bbc621540d86fa512c1d183c30ea60bbca06864d188636dc6dc8d030e0642841bc83990c521ec412f880305860bca185c3990a66379418581aca8cf06f459d4eb38e163acaa32c04705ed5036a2f940ca8c70d6412980c328c3011c178545f9ede36daa06d40d188d5176177945b978a0adc621545985460a742e292f29c170e1433c8e0aa3e7147c8f95457815602b4613545584f63692a29c4870a0151460eb82f2a687119c207934283070eac0c149d793ae00a2878c533073e453c44f90f0a70b0eb49c2544f8472090402f91d0a89b03543c4544b85de5126a168c8aa88f06f45695445913e3792a21c049253d510635c831ea87f4a4c00a929ea87b45743ff543b8a3e110aa1bc5c70da150d61648e38a85b0ab46214f6f9ede3952a05c7bb28153df61cd839d16813da67bb8f6904523df2a0bc4f909d612925efc7b1073a453c7584b6596ca0ab41588b5896cb2d9415b8bdea80316e4a005379a2e20ef29a2c62b28593aae949801524fd3a1e7438d429d2b017402f829c98d305d49bc42ef85de3a541778d4290573aac63442ef85de0e0c41583a3049a0f0c9a2916d04e60b3430886150e320bdc24e936f854649c696a829c90570e0c177941701f250d41e1882b059238cc17893450ce21a0c1288189282207fc778482b85de505c07c8383286a0f0c41586150e323be417b936f22d920ae1c1882b04e61f5417882510ce21a0c0c78237048216fc93891d0a86b0e0c1a8835307420bc49a2916d0baa4dbe9b7818f046d4cae99583c287d30fa40248270a82f0bbc9fd824d07061c1ca0b943522c5505e17793fb049a0e0c1d183c3287a06f43a78707209e03e4a1b943b03ae0b34a1f85c525e6505c96a8272a87f414c946543d87064a14800543b967645346dc543987064ebaa1bc24d07060d94a1ad41f009d50ce2e28638a8631d3c1e1542f8a821d1c3a2862b1d0550b631893caa8570e0c34186110e4d47d634a815523e950a6056819aa84f0ac4645542586f616baa11c22d0462085c85c54218c424e3aa0fc5fd04e50bbe17783511b6e0e0c719941b85e24ddea0d87bb113a4ddaa0ec6970f11506e09c93a786f6457a9b7c73d003a47440c785bf04814c9624286b10cda3bd2952c6f70ebd0bbe1778ed1a64a350a27fc39f0a664a949c742efa74e0bbc27f838303f60f0c0e98ed126dd506617b94158b3a504e0c78240a6df0e0c1e1824d04e645b43af87090c6e413c3f58089200209042d185dc89ff4e9c1779413040213fc1c183c303a61d7c384936ea76b18dc3ef85c91d9113fe17793a703a6504c100820309fe1c349b744ff859244dc1c193b5063e062427f82f4a827474c9d34e49a29e39229d3c38305de0f0c9d391911b6e504ca0a5417802a00741c1827304e2184c06254158c6e1d7a8a6c39f2299504e1c183c30ea636e48c886211c92227c9c78b3aa2cf0dec8b3541185920c6a9d3c2ef049a4e9aa07d23906c919961bd85170cc950367b786d6a817227438b42efa64a0bbc6a15409831a08da98acf0f24210bbe1c183c3262a4fec3d582c903fa38cc1c182c905e206240a5814f028e0c7c93b82ef04e5501e6f1822f1bdd500e1c193f6a6831efc0d6531587060f0c9fd823704724c541c18083031e0bc417b81d706b20b2c41586f70b3e45b42ee85792681392628b837b07061ec4449915f0dae4ddc38a813901460bd42fe8e48a80316ec8fb53fda4724a4c13b53fb99160ac45e253f98d321e2298ac3830086010498a530da61a3e029fbc59f05e54fd69fa8e4aa76b0b249da53f59bfe03ec71452cda59a3faa9f9c5bb0da14dc61bd915f0f764dc29f7c05d011a005c07b53ed80de06429f5c49103e94fa62a086b50ba21d1a9f3c531073e375c0af92a4a7cb0e749a453e38272064252ac5431e1e06e4233816f14a94f6e85e8f81044e42129dad1371c8d456e1bd915aa75f010413853a781ea0a729b7c0f922c6413c0cb804f023200a42fe80c107ed4d6e0319238a29b093414e9191019e18848a68890a6ab080c14f533d85460a742e2933380be4bca96bc18f05e13b461d1824d22da3b4496b933c9da30e0c12682730bfa013c11c91910bb617642f893330e163b4296bc24d22da01041c1827303f6063c17892d70be22d3a9a0c0290172185a99ec2410dee38cc17b82cd0596011c99987eaa673090411c805f251d4cce2ed85d90dee16142f887d4a64b0edc74a514da29a4e3a990c6b910d94c5e24690dc83071afc0c1831ea62b45b4989c35905e14c46289841d0e294c367ba82131f514be6164913722c61c2c97c530b8a3e4d6a984d26d0cc549861b78712a2d71b2c8fb4e959d324984383916b1e1a3a542fe861506da013c6c291630b5e340c3d8916f101e227c1c98dd7077a36946e491991675) (q (ReplayFast.packedGroup 6 0x1dc0b18373249a35e20b3cdb9184e533c3fa81671915538e07e889082cf03e40e4837f06e63df46db816702c71ec48a78162a9c317f4326871682cf1b5c8af80a32896058e7588b3a8013059c0048162a9bf19dc3d24f37a2be1ffc09c8f36a9bb45bc92654dba49a462c70f54d982e24842a6ac37b29a9535e0448240a9ab228c4548e6ba14239aaa69c1d30471534635f86fea99f06f47868d4280ef148403b54cd8eb20f0aa65c7b10b5d0bb60a182eca893030413a535180820312766c5710c71381e1b9851726a2457a3fac7f52892381c1338ecc9c0f381c76654c98726531e19983bca88f203444f93489c0f381c624812717e20dcc5ac94490fea0e041d19447180206f46188ad30eb23114a2ac69928a9511e62493a3288d5316193832f19a1530e1998d04a983098440154bfa4760c5a703ce071d9948ee291923aa97b011c0208190a8e751cc39c54bb8a6236aaa5bc6770df551ce31082a6a8ab0e6419582c50a6637943c49289114a033c12187f926a60a72703d45b06ee1fd4a5b874f28920e8c0de9455167636146dc8e07274651cc3d85455824e333c0de83770eb21d3c1d18707167636e46da839f0a664e8c681947325121ec412f8dcd009e2cec6818d9527ce5152a5cc63f0da152dea2487f5070230c291dc60f0cea1c928b5c3ad22d520ce29188330e521824307923aa96b0e841e154b38b7a1612a58c6770e0152be33b8724a6431d2c99054ad858a1ee470354ab83ee0c923fac7f51b6d0a560fb87c305420d6414a53a3875207dca5587c5114e37949c786950c424e8aa55c39f0a6622440d694a9819e52960aa942da9561f0a79bc64d22a53c260d581552752376c39d8f368feb310c3fa8f0901f21e1a852c3ad21493c263fa8f09285a350c72a87bb113a52a4a5194a4a9530ab4645542da85a350c64583a31caa1ec41bd94729e133c24a5454ab86b2376a784cd431caa1eec44e94a5075a1ae43a98f08a95339543d887f5285a2cec64583a928c636e2850c37b21414e1e1678dda8feb06f476647b58f621ed440187f5270d529e12d8802a94b528461354a38ea61a4a943c3990d4a4a1c6eb54a1a2ea36d2415c1bd1055527e100829ca88b0b3c1b2482b905636da9fdc66b107120aea2d944507824fec126882b0ea6527a9b5c63726d5527e0938ccf293b36d4a4cd17511361df499ad3350dad20ae9fd9445078220ac1d08b3b28ba36e2a4bd14f1121511641583a1288a0f0aa35d0f1112645d2a31d14f113e43c41ac919ea8bb09348c488a30f7e467a939c1790fba27326c3d2731b0e09ec6cb544b86f6145c38187bf0f8a225438a87ff0bfa0b7c13b824306893ade0bc853b258d20ae75b944b01f20724415834b068e517aa2bc59f0d21512e75b944586fe516aa0fc47f0a3e457c8b287fe96cb16fc75c482b96ca20aaa0cc2e90ffd4cc633d870096cb3adc1bf8b64a49b0dcc28881430339226628b814311313ade99880f903924fec9268eb6a817203c9c0c38d077946261bd851722de22548c45331a66236da8cfc39f233d4cc69fd8c27037a4cc29a8c7bb113a507c38a5331a8b60dd41d192a928e609349984e5f872e397a998d3b50c6e4642954c37b0a2e1ec444991898dae462438a4cff84f633fa94ace110f6149c628b933126b9493612683af28bd46762dd86d8a25f45bc0ce50a1a2de22548af8fd985ce1ffa189c15f0a620c4c9a881ac9da3167c3454e8b9d16327c1988ce29d170ca41968caa98630e8c1e142eda33a0bb2613c127199d2d3e33d8584927f145c1bd940b0dad24ee012801b0189199e11282231f0d1986a22880c8abf199c2af86608c5b18b474542efa8da2d3a093ced12896428409382678e9e1a4a093d44b074642841c2945d04ce0b246ed81f7031a06240bc831d27c2049c17a426781f20bbca2590a1070a51741d181bd07861d6413387192002506449d87070bfa013c8c0893f06b20b2c9c0493fa89642841c2945d074606f41e1875904ce1c6480094190e0e17f4027918105ea0d940c7814704a600a482981f90542217c11f493b8bfa013c1d1946b28c64a7c759927084cf36e48509493070a1c1ca2582ef04ce028ca2b81190a4646043968683127e309c91b4267a142512c13385231276075c613c359070a1cb4341867128da0a7c0fd92a8927742841c285230e5a1a0ca49870728960bbc07c9237127624fe20483e7234d24eea3180c3032e0d92133d0a12926082c1c2870728960bbc16b80f9019204648c08267127e24ec5698c01188a309c8978c310d321454451878922de033c06980d1285204f40a087790fa20784a4b835905964e041519001252a3f62133c0f905de03248509493289652647f382671a062cec926949ba8421ec2a4ccd03167649346e4c3991b921ec2a4bd0a1070a0bbc613912f0a2a228c8b7942902720bc2a4ac533073e06b2a49c3850d0a14843965491873e3722448c39f1121523e878880ca91b474c153548b8c063612a44cd5f05261f7a766ce991a853ade75b8ecd181d521e31080cf054152168e982a0a90715fc2bc86d4a903168c30c547f8b921b52a3ed2050e6d0a5639d8294a8f7094c9c5547983aa074c14f540da0a65032a3bc40f116151d629e91f6a66f4e3c1cf8533266d4e06829829d27164e02a39cd031b7251c6a108b3aa8df) (ReplayFast.packedGroup 6 0x14249305531889e22c2a97c4711ab53b568c08ed506c954b64058548950f4f7454c84d5150d54ae2bd85710d1154a6031805d0321549e3bb836f22e5549629683910b9d547ea8f8d33099e346aa91c38d0621548642b81aeaa3f13542688d14a67f0e5499f551d8996130c6994c6d982629fc1568c6ca33f227c8a7824d0752467a11fc08b0bb208faa8dc4e70c95546692695178e36397a145c39b05152d3e3358b4eaa2b102405f847723fd544e2338501090251b2a88c5210a82488c39291b524620d1c3188746a95f1484a57550d8d6a1504a8686092445543e1c983911681543641994bf068e1d123dac1430f6a49320f5c32903d5542e29092310e5154261018635054153b623b8fd0a0e70dec8b788950dae41cc187c0a329d90bb632b82ec8517453c3fb880303520a2c187550788fe3842a82c16303822a82a81c1f701d60a72a80c2c5266905d60ba8201064108fe0ff823ea84f0e9c1e14cc38b3a464a631ccc318c6334a661c655198501e603c87cb24913a2e0fb876d0f852e6607d8ff497133a2c5c48b77064e2e62966d2cd202520ae020927e82c7058c4158693284d53fe011801f01ed3a7674e8500866b0cc419a8d44a9fb150422a8800a9f7184433a8726a9f3177411c549d811208daa33c64705a9516e1628313872e0c4aa2ac5a30d214e1e0b59386a50f19fc9734e8782be4a1a415cdb9024e333ca4e882b1d0d3ac61b994549057516c41582671b0a0dcc2d787b1229e3ac412683a3244a519a758cc8b073a3ac2415d49d10553ac67589466a9ef0e7475854f58a7e4b1aa2dd49d28b5518e1d49462a9e72f140ec8c429987194c66154f187020e84a6654ef858a0bb2a50c38100ed52761058162a93314ec708548b86de1c52a25c4191aad506613f830ea6a7121c09b835d0a014cd612283710fc91c5e1ba8716a55315c4a2751f588f639128afc65d21f136661d481f7073e14cc6ed91f50639204692186908bab36dca458c4284cf0e1c2ea416384ce03e40b181c88feb0b141c6938110220c420b1c7f502c63bb46cc4f19870e19a43944e07870e0d926d3d41922bd366678682671a850bb61b982ed2499361e012802101ed34161d6854129d618ac8fb4cff8c1618447414cf98d6e4b1a613c6b923ed099e0b18c2704ce1fd40b18c2719f22f140938ccf19fe0e9c1bf8bb7049a0dcc682949d1b76341c6c48b3f058a0cac2d783970f621fdc3ef86370d2a4d4c8c84d05a31a36dc12694992552453ca6d824d024e2cf46828d971cbe369c70387df08fe04e4360868b0d5933fe31b94e499f31fd46138eed02c5309e0b183a70fea309c3a78cf586fe0f0a613c1630fea3c646138db698c7195c6cc4c27984e0dec38181bd06fe2edc67a8c8d15ca318c8ba82c5072e224c44d88030efa090c99a4cf5a9b60dec381837f0e1252842d786d722be028c08c8d8722ea224c8a78cff19f233d267fc395058a200c121827099f32c0467c8fad19fd361e08c94db167a512c6c354a18f762274a5054ed8bfa09d278ccf19184d53ae2a085851d0618c48fb544b8736512a78cc1630fea06f46db837f176e536c6458f19167636d46ca839b22ea224c8a78fad035e06a46d2852702aa517e36592c6a8bb03041384bb7874e1d4c1e14bafa312203a0b1c1631b712c96324848705a9058e3fa8163049a049c5928b7706e62edca2e8abd28be2e64a0f8baf0f6245bc407922507522e24a62c3272701517ea2e8abd0fea049c5bb8373049a0e8ca0f8baf244a1ec2a2ec3af0fea093479a945ea83f0e1c30a8272976f2c940b187f501f22f245db81c9157a2ef61d1837f28b92ede5928bc902c606f40938b7729b62edc1b98b990726535479a8b89064e375c9c08bbd101e45bc44a941f175d48ae34c8660964b2c94915907ca987530c65594c5193d530ea7594c5298553ae6a2832b19c553a6168831ca9cf07dc1d4914c834f13940d354e583ee0ea48c8547d872651f2a65d4d50e6d51c6a38810b021a3d32915c7f502c60ebc126922b2995533e80d81011f45532e14e8835111d51c67fa81071f454e4616a86470df948ae07a81629af31c2c16983649a5f008c00c80c4964b058c3fa81bd1af20dfc61883a3024e34bc3af8ccf049a0dcc7be8b25244a1ec4915945519e948968a7889f233d2c961b98b01167a2c941cc82c506561a642d787b1113e1fdc39983110c4207a48c84f7d8c2a390a6bcc37f074653340938d7919a6517457a4d7987460dfca668d2f1af20dcc7be9225167e3624a1094caa44b517459d4f7d87460dfc61894cd1a5e35e48c68373074610249c88a05167e50849f387b11b5249346cc851f1efa4a34a36870b0d6219ac91288b0a7230dcc1bf83a328e24aa2912c35b10713df623f851f01e603bc8e69153238e1bc41ed92249af32c04a2e8d069a5f4e8c59d4d258c421cc20b1c1631b71059e1b494c882c7322c0b18167299e1fd47be8d251a5e3ac43df916f070e049c3b385d51b0a350c66783690b5d34be7be8eb10f7e45bc0938d2f1b0a16bc1b98cce9a5f3df475887bf22de049c697924d199d34be06a87070a461e246da8d950d2a1a6434b84091a06369445883a106b64e42692d4cf1675058e61387f502ce533c6458f7d02c60acc1b98b0f1d621efc8b785af249a3494a6f8d2e82c73df41c387590baa))) (q (ReplayFast.packedGroup 6 0x5624667508fa11e42eca799589899e3312847d08f210e123415a8c32a9e753cc66750bb83b242eca794f77a05e176c2d086f31a9a2f3c6b795bf2b9236749768cd71eee343435f8daf099256227bbcbcf066235bc17e95d11ed6474c1068f76aba30fec8e99087042242daae4cd6f099e13146db8daf0d7e343419695c900e2070c55455c99f0612347c655bf8de616842ed902f1a9a35bc5e790ad1b3a133cac4cdb703860aec554502fa05e1bcc2ce86f52b120704adf8aa926560adc626502f838240bc37a95c9099e579a85ad0b521f24444262820f079a3604acd90d4a05f1bd4379859d0b42562481795c92ba2575caec909d0cba32daaebc1232656306c30195d71aad576637a86f30b425624ae495d1213a32dc0e295d90986359487c86bf065233baae8d5cb091a3ecc85a822721f15726ac485db0b42167437986f52b920704ae8544b88d250ec1f9944aab97572c7cc55d1aba212a4af2813925da0714aec85092bd232dc1ba819d22de211caf585490a5614a4af6cd710d6e3592af5c46928765772af4c1c52bb2142497684a9027213240de95e900e2296c54f8a21097a12dc1ba819d0d6e1ec47088aaaabd34f6c7ba86bf08fe128c28f847b2bba474c7bd820f1f094f6e9ed8f75041e3e3a9edc88f27b557466ae8695038a57642648d910d7e1adcae855e7838a5762ae4c1c12b91579627b84e90945578e61986031af55726ac485db0b3a1bcc37a909d2b9233149958a97186612fc0ec80ab1fb540beac485a10b3a1bcc37a81c1205d578628c84a32bbf13bc2ac55ddabba2a242358a90abbb11c42378d56aba3357454b84710a12367cae88cfaabb3058c55055c98b421bcc856c18f095140be99595d92b9207140c784a92a0a40bc52d82b717e540beaed81d9211a42b4173902eabb7306c85dc4cf186512feac584bea10342047b98f89041e3dfa840d0bb044e086c84050bba11a084485d55d9abb208b4111908cabb33dcc1108f88abaf047422355d585d2063c81c55d3831e3ecaae8c3992b9f14ac43855cd8a3e128aae5d099044e4372ae3c0a1223e0b9487355c3911e566e35f91d289bf123426f55898bb6168437986f52b865624486959aa6570dfc99555c1817e09d2acdc6f30b42176cae19589174e2f1426784c9177257045df5589838a571c5d88513174e2ee45e2846b09922efc0de86b708fe566c55f958917a157261be956b0785571e5d395c5899e2f12ac4c4a309ca56222afd26d0abd570e2ed86f30b3a1bd4adf8bceab83147c99655bf87021c9aadec75b0e5156ee28c9152998f4f6430b870d198d56e69d395b78e3606b2973c2c925cd0bbe16682eeab6b19e4ab954bf8e9652bc4368609297d54363a5950ca9431d64a5055b387621d0aad8c60925c956be30786810e5956b61cf9348ab570da4a6355a986e606729ffc06527fd50a628a9428a3970ebc8e554fb870e53ea731c2551cc5058601d8160a8f703bca3d52a38c5e4a8aad3c35f009e17f41a68276ab4b00c405047eba8f21faa944c39925112e1e0aa8b86944f1424513539380d64e4a62ec39918b94de61b69378a18b089410690c49af306546bc4df5871e37d2ad1c2f30f320bc2ad0c3790e25567e1bb819eab3b45bcaab559b8a5614b45625599868e0c7a57fcaff1bae2c5a9bcd379033d48fe0a3923e826304c40c85597913e1432aacc5a12ab15656295852d0a522ce2ac9d18b107d452e6ef86d706b2452aac8c2891121415606a90548bc754fc2f14f49820203f40828f48ab1f13cc27e84669e8f04340858f46ab1b01ac1f8558b803a005406155899c22475a7b4cf690a91561e2e58584ab0b14b43d8916f229e211cac1c1af020a1522ac0ce4507e155fe12b85faaafb55f45d184c3174955f626784c917692eee5d684cf177555ee75783e2aaf315c41f8557789ee13a4253557586ee0672ab9c3850e5955c6a9688a690e321c42a4556f8a564dd2ab6cd1f099e34daa6cc3ab29b155ae1a8834705e555a610682231ef5559e45782a9116555961c98748a8cb519493f4ab1a7ce2ac2ab1c35905923b22ab0c39f16d9557e24181869c0b0ddc702555d809212a2a03d407045a08c4769555b8f022242aacc04907cd555e1b6819eaaab075413955538bfa013a91fc487247d554613280a0a82305e4a08554f84ca098c7f8554d88e211bc6aa84d11ab12a4e5498a8aaa9716841f34d3d8d321a9469e55499a5602b45414db392160ae448d4d939b66132c2688d929b6736cc2618da2aa8f3d247ce841f1f21508e1c293cb0e593e1ea118f87043208bc7bb554586da4fc20d5c52d0f0206aa549c46b1525550e1f2801b0b09550668b84d51a7926d672f89b4817b02f4014523f859648fa416c82d08e545de00b801501ed2e462378d12945328a45c882bb0562319a5c8ca75055e291a514ca2916be0acc5c84d3fa2ee4382609cd291c46304a674cce91cbe34faa9fc1d3046d53a68b78e22a39f16941f046c3875a1b0ca74404d8296013283fc41f182d3da68e781ac84673e1c119821d1ed13e1e83f8f87041e089c7b44f87a17208447c3507fa11641fc10d8f70aa7b06cc0c8553b8296051c7874eaf870601240258eaeaa730d641a582f8aa3b167c3ea4d2daa3a34f42688d2caa6f0fc42bd8488aa6b051c0a5905280c7018c0329410aa67) (q (ReplayFast.packedGroup 6 0x3f6c02581011c7e3f12213d3050dea00bc1498fcb1c521bcc7fe8e2b097a082c36d81e9060a047c015901f1fb5047e229829303b61bcc2dd86f507ce0f94928842f084e1aa48a991fd0042115408f44bd83b616ec2f0446185c60b94826443f887e3e641f98fa2887f10041fd9104885b245c48d83271225047e28f86ad22a613bc27c84811d3a4b941ac835306361d1c36c406f9fea03f480d402f83b616ec2f0806f023e1bcc37a90f903b6082c216804b0092011481c90931f1e05843e892bd052610fc0179060885b082c773842d1f1e1004873830308ae0a4c14d8feb087e404c83090bd005a01442fc442d9dc63b9c19d406f8dea3b9c08f8ee300de0cec7c7406f8dea0a4c037811f1dc63b9c0ed85bb259e0f9c803842d087e4c1487381032026019c13d83f0887f01bc7f592cd02121dea216c6f51dce047c037829320c24b3c14d90bd200e105402981db085a439c181925108ae3fac8799013005a024403a87850f1e09a4059442d8dea16ec0ed811f052601bc967900708d24fb420a83e71dc63b9c388843f085a43cc35484bd07e2019c230901321ea16d42f58291105a189a388c11f03b61bd4037829320c24b3c1f385bb200e4fb424b851f00a63b8c7738feb240600b42158075097a1e0c1f8930300ce118480992db21e9047e37a87111f1e047c080810d20261dee22b90e6823f1bd486e86f321f21c447c7849910461e34019811f00ea014c14990608e231bd408f86f321f243742cb871103b61b6c84690f3212600fc9688819103e208c40a887f0ef6427410582351c4e42f412c90ad21ea4a6c02d82931eed42b640a91930e1e197c23285651c4a404a84ed0f9212600fc96888230ef6207c8de8597213a079410690bd2426063c83092592071427687c95d52125423637a90930dea1bcc38890dd023e42342dd8e270416083485e93330d7e40b2846c2652125047e37986f521f243742cb871103b616ec1fd83f31f1e439c22b82932026418422a805721ea17841058235212642f401f929b0fae46cc8f183d72596113420a8feb04b2047c064502fa1ba444484c9065205e430a7bbd07720c23ddc82e502f860a0b9419c4f8d8cc615949614f77807e4ba22afc2650899137e01f848d05ca157c974441fa4da07921e8c2e9206d076e81785db0b42167437986f50d2a0f447bb81db05ee04e420f84df174e34641968cef0d7e1ae46b28f8d1ae1137e37a86f30b42176c0ed841f09be4274ae590ad177e131484650ad8d7e2e2c14991d320ca0c1486144df89be1bcc0ed82f70dea0fec24695d289bf076c2ed84df211b4bb45dc44dfa05e076c20f8fe9065a137c9768cfa89bf1bd420f86bf044253ca20fc41f09bd3fa69768d3089bf1bd437985a109be1c446ae441f8dea1bcc2d0841f0e234c5c87c441f83b61bcc17b86f50b42176c2ce84df0296437487983f307f6439c20f8f8f256211dc6bd44dfa5da076e37a86f30b3a16842ed902f07a23ddc0ed8cad16f2137c38884a902721a541968ca10d7e1ae46658cd91f1b14bc9ba88a322de4e9a388c6f30b42137caf281db196e1bd42ce85db21ba0fcc1fd90f321ce107c7c788a1197e147c22544df8bb6076c5bc902f195a1bd42d08cc50e224c5c66284df196d1c460ed8cb70bb62de48178cad21de137e1968ca10d7e131466541db8dea1bcc2ce85a10bb640bc1e88f771f1a2e9c68c833103b6457c6ae41db866243e4af2848b06623fa484687112896424c0ed92d1103e46ac26f90aca16b48149ba50ad8d2a1b6caf684d7211f14acab8937489bf12a409c84df0a524f148a244df8db6137a846c33121e53e3637a86f30b3a16842ed902f211e42d4ac48f8d1fd242ec84682e507f642b47b9508da11a0fcc1fd81d921c23e2460888a104e942ee37a85a10bb640bc7f490db07e60fec85d841f1a4d436e37a902f06520b9467286bf29e53fa686e82e521313e362548f8d0652339435f8fe9031e572a7f4c4a907f6063c9ed4f8dabca3fa486d8d2707f6147ca1d8f8d1142112aac4d0b50dea1bcc19890f90dea1bcc2ce85a10bb642d419895e521ba43cc849944b07f6107c0ec95c71f1e42ec4508275185142d637985a12bca1bd42ce85db205e2e6c85a95bf17160c9c86e90f328965622adfc5db0dea16742d086bf29e60b9486e90f307e656261fd841f21762ec2a79c5a121320fec8168f74a16b176c8178b9b0b421bcc37a859d07a23ddc34a90ef064e2e2c35f86b9177e2f4429787ff230a4dd2847c6f50de616742d085db205e0f447bb908f17362ee432e90b517160c9c87750b58d7e13145df508fa11e1bd481790b51a62133c4868d42a16b1bd4379859d0b4240bc2ed83d11eee42d4847833107e60fec85d90ef8dea1bcc87c50bb9f1e439c84982e900c240e40218477011942d685d8d3106624372847c6f50de616742d085db205e0f447bb908f1a622ee46bd833121ba16742ed86f507e60fec879841f883e3e3c87388a11fd53fa687790db07e60fec20f90e31f1a22847f4508f8cba42d484750bb8cba436c2628331065234ec35f8ce4a11f19745cd8bb1079a436c2628327177e1afc5c543d1908252bca7d923b0e4a14741e88d431f9f34642678d3087a3423c5d38cb71aba306c6ab833102860764058902b07a23f3a847d08f2b8a2ee2847d08f0662) (ReplayFast.packedGroup 6 0x8843868f2704721c04102891725923c0a5c3ce7f03d23aa4773822109e613e47a284c1096247f411c8b869c573c0c7988ea906c213f41a784eb1c5609e4225826b20fd4cee9cf933b1975511e1c8836d0a1656140cf4063875209341649163209e065cad394610052018ca4f5437874e51d2a18c35906960bc2a13c1db0bc1502630e85a5088902f605b80bc8d871b0c316433f867e0ef29f6c36d054d4f6e16490f0a77b20349f8537f8a721d027fec36d1ff94b8e3ac8266a2730e8497150d3a2720a1c869537d86fe30c29b2c52b21dd20063a78800a69f1d6442050cb8a12568285cd30d042208ac86547738ee60884112820d2171475e91291d6a27f3a242468ea0a1f70d8413950f9aad2028210bd079042e3daa7edc2651fb543b61cc87488dd7033c99b46e58dca1bac89686e121d91bae36e86eb21f51b9687c913f0dca44aa98dc0cf0146049298bc3a719e94c169de93baa5df04e4051819aa5cb0e149be52db86ee09a40cf52cd874e4b32968c361069e09ca966c38128614b2e1d982a48a9708942a5529ba29e397a936d409063549661649248a2bb45749f852058726481292bc37d26c9492633c838505e948f616483ad288148161b4944729911a6e3b3816286270b14195869b062547be29084a4a32745c40ce517387420c6a8afc37d284d43be2378548a1bf05548a14e598cfe396286dc51d0a721d342ac50bba30a1dda856c6910e0142761628898a11b0e8c92b47fb874646422cac5950ff50a561d68294a0ef048c046505d81d63a2a826c18909513da629683971ed13f167e293a6a0730b241c182f0a05f564c711502588425092809c1c10ec940360e781d10fc9108605684209ffb0e4c1de4fe186f645bc44a93110dad3f168c588649f1b17f47bbc0a30cc900e62ca80389e7717c42fa82a28b2f15c42bc861a883f166401f841f0b2d01ce07d80729e731a14973481d8836207277bc4a5269e129a775c6eb203d152e11090de893710c42d183e10936125438c8cc70c2e18742a585f50a8207cc1bf8dfa9d9b17c476686169033147440c4ee38b8e4b2276bcee70dde3c9a761c37b22e62192756c219045e3ab2760c46f1b153a962e185849d3b063409b4e7b8dd21bbc76f487d86c20d5c8ed87dc90f3063c730484f97562e8c32e8b728f233ad434a835706ba3b4c18e821b060e2e2a059c87910fa213c3c8800f01652e361838b8c9c9b0fcc7834e4ba5de175a71fc70d0e16561a367c70b0e1217243674e3d8e161c24a1b4e2787fe37aa712c4551ded3276384875f18bf07143b04a27993a336c651832b1a3525c6386870b2965246e3528ee11d820c1473d491380b238f2421c3f907fe3baa371c6e30dde3b82416cc4b19260aac6a548239dae12ac7674819870256f23fdc26524911f2e2d395ba8f1f2aa43018a908b2f12342cb86628f0728fc51782b514f91c46a98888e8acb14b428485ce8ab714b451344bd897a179226fc3850a3a4dfa21fd16f112a109e44387fe854f0cbc9c041e7881247ba03cc03b0b32079a01cc265044601e2001c02f0de61bd436d84bd041600e400182a7084e08d486390c321aa42142cb848d007e4ba481687cf0fa212bc8d591e709b20f5c2a38415024611ea213c4bd2a7e1bd4379802f00720a9c21f84270416076c2dd86db08a60fec7c08e031f6637fc447806d1eea123422784af0d621afc25b928f007e137c97485850a024a8c12a91db0e1e1f3c21a83470c3a46ac13884d90a8e156a213c20b22223e6422b9099202e00c410487cb25d10a9e36d86f50de600bc25e8039054e000c8828457202e0a14888909905ca082c149906508aa48f42da910e854f0a4c15386db0dea1bcc01784bd0072000c1fd81e9223e41dc7d98457060a40b481284550d7e0a141508c64854f1b6c37a86f3005e12f401c8003091a165c1fd820b054e00fc17292e90ef61f243e7906d102a21fc22b86632006159471242a78db61bd4379802f097a00e400181e91d52417475280a11eea0c1422b8453205a403422a86bf096e0a1422782a118be140413d8519011647d2001c20b08d210fc11a902d052612bc15383f32222426481790650ff60c1402d81b70006407a153c3f3218500e625e802f0de61bd401c82a7084e1c441498783046a3b0c19d478388023e04967829a8e23082c88f90c7046a3e8cad280a105260a6c974871100921f4402994712635109e15380390de61bd43c184271d4a1bd43798039054e1e0c213878f080202823c7c2a706761bd437980390f06109c7ba477b860a0ce43fd877b102a210a3c1d11f1e76100419d8fb2884f00bc37a8039054e0a4c3888305097a082c0ed86db05ca166421383e709160ce43bdc7fd0ff649e440a8f8c8e2341b473e840106763d9a213c02b203d0a9e01c802f03b61bcc2dd86f5069e1c2c3868f3f1e2e161420081d328a2380c7548ec7205a0a4c17286bf1cfe047e18289708073076c2dd86f5260a115c213803906ae0d3c38583610e1a393422a85852a863ce40e9843104f23aa476382a71e6209ac14889288073109c22b8293260a00bc37a811f1cfa392c2fc829b1d861c4401c8dfe8e2300b449945f9809610be0228190823f10bc14d811e885f0cec14992ce884f115c14993050de61bd47158ffd1c523f2c7dd833b00ae3d342138fe10536)))) (q (q (ReplayFast.packedGroup 6 0xd841ab835d1d0a21e41ff83f90b96223c7678ecb083e115422b887d23b6208c1328edb1c6e513c144879b17c5174e2d385a31de513f6712884289370ffc0e98e3f06063c442d3884286070d8444785cb0b9a0d5c43e91db289e0d5c383870906ba155c3cd875e840b05442e6803906c20d8c1a7835d1d5a13f411e87910ba6215443c8205080a37646fc83f91bce169c3cc849b06060bc46e88df31b9609e4171826b16a121e62028de290ab10146ee420586ba0d3c32682f30b9a08f47568357080a3764172820505260c6c6ea830516dd1e460a885cd09fa08f47568ba689fb054401c84fd008a173411c87070e12018404681c3202513f61ab835d007205440c6831b0b9a08e4756870d06c20d3c38384fd10aa1e4442188a104e252040c58b5a90ab1bc471e47918e122eb41ab835d06362e0c27984f90982246c5d244fd86ae0d740a8818d0636173411c8ead069e13ac38384f905e6128c27e8b83109e3b7c75e83051cf113f60a885cd04723ab4421806109fa010c83b44fd86ba0d3c179897716f112ae1ff84fc840b37f46ec8de306ae0d746ee831d041e3b620a8c4ab040a054227ececf05ca3c4224ccecb05ca3bea0a8c7070e1600e427e88550e1a0d841a7888d0f22264c2d0859d04e613e427584a30e0e261c0a8887909323a8474483fb109d21e627c84eb09461c1c76f8879109d126624c82651de63cac1fd90a889332d4c5a882e507f63bea0a8c9871bc6376424c81511bf1261e4c38de3044237624c9c70b0e1a1e444b8857d0bc1261e111822d1d091e46a9f8790911b1c1c64e803890f33b2c1fd8de289fb1c34385834f06ba0bcc9fb86f709fa16142df85e3846e179227ec57d0bc50816255803909e60d5c1ae84f9031a063c27e8041023a33b418d8205098240b242ac6f71da113f61ae834f05e200e4386836109fa13ac383870909f209c4446818b10aa21e482b84a5130e167c4bb8be917da0f3477d84911cb525de4bb8e851d420b9c72849878e0e1c2c1ae834f05e213e427584a50d2230cc89f8bf312ef495417282e91cad22362ce861890f313ac27c84fd06c20d3c138835d05e200e438387090316215482b8c2d17d61294a6d8c2290ab112c22485a1008a0f9c2ab92a5094d206e6bb8cbd29b6358a3c8c5d925d5081637a8204895700e41a7835d1da61e4440d94d30472017c42a887905e23a4c730803b04420d841a7835d09f2063404580891cea04dc09480290956387413882631c5e2fa451987cf021646f478381450aae133c5f844ab811e398474981cb0132390402b92b51dde107c22084ab1e3610cc1328f07020a28ca43cc18f0f2121563c88e9310f23b4a40dc7911d263b4c110881b10aa21e45b9485590aa1e4240dc7911d263b4c42a881b10f30b8c43c4855869e0d7496b481b9d263b4c110870b06ae1c241ae881b1dde215444682930b8e0c6c36886f11dde13ac27c8f1f094612345ba488d9d6a3b4c1ab835d1e420c7476c485590fa393240dce93083e2d44132826310351e461208def1d263b4c11087911e0e10045d34791848237bc1ab835d0f2221f442a831c8f2309046f791d310aa3ad479082411bde07a43c848559d6a3a4c0188ed3044e1c2c1ab870906ba0a4c2e38e7506360c1436886db0de2407c78f481b9c3a110478d45d3880a389a2c7c51726f112ae27584f9228112666ec82651be51186aa88f0a831711840c58e9688c309941318e20883f0d841a78271088243ea0c5c2691c1d04562d38e3e80a7048406440399d523b9c0c58e03044e00e4230841f1e4e163c24c8e3d052639fc2028053022a3b1c12095c28933107c7a286ff083e00e40c584990482474a24cc4611dce3aa470182271d8e08f45c6441f807211847738ea90316380c113834f06ba12647a284ab1e7e0bcc37d82e50c7a261c42a841f1d8e3c0c2d08e3e8957167c4b884991e8a062c7018ee70072118475481d31d8e0c1c42a899305c60fec73687991e05126601c8ee71d521c34385834f06ba16ec10281db0de6000c2c28f3f05e60b944bb44619dce1b6c76b82050dce3d1201cc18b1c061264793846103a638fc7548ee70062089c17e8eeb1e7e169c78183fd0b463cc444781791cfe014c01c449988c2074c71f8ee71d52062c70182270062167c2d08f3f1e064ba43e891e7093111861ab835d063a0a4c18d418b80c2062a102c70b0e124fca0c5c34f06ae0f0c7738361040a3b1c2e9881b1e8a1b9c0c58f270dfe0ffc1fc8f171e06476c25582731059062e7738f450dce13e444784f30982074c71f8ea904420d3c1ae82350b3e4fdc0c586fb08c22dea40dc2051d8e174c40d82350006179240dc2051d8e174c0e9834f06ae0f0c38683611e4e3b5c1ff83f91e2e3c0c8ed84ab1dc609cc380882c8ba7074c71f888f0b963aa47738221069e0d5c1e1870d06c213cc27c85d30982206c76b8a8b0e024b242d18e2b04e604744464a8b8e161c245d486d11a3607dc0458c7505662a2a40dcea91dce08841a7870706ba08d40ed859f27ee2eac5d48f3f0caa2dca2e9c1d31c7e161c7548ee704420a4c7a286e70ba608d42cf86fb1751174e7738f451d52088479385d310ba478c40d81891cd908160c68e7f00b63b9c182835706ba07a418d870d0e162e1c71e85c7040a000c0ed89930b0908160f48ea91dce) (q (ReplayFast.packedGroup 6 0x53dc18480cf28e6254a4dac327134126a600d89ab033204e45b748bb93820c9c4d34233895a07140e981d706360c740c6854d03a622ec1198db2917715f42bb85e08a9b1d5c28e85810aee074c11e86f30e4a243430d44ad838a074c0eb88bb064e0cc445c926d115910a64c1802700361d5c1a3807702a6147425681c30eae0d1c03b8583004e26a4244851d236a0d5438385810aee006c0ea80250a9a140421480c51d4526c64da899093531d5c28e834700ee074c29a8559038a2e0c4d587b1229e26a24d5c9ab064e49344cc49aba49a26c24d4c1d3170607141c5857700362dec4d08327138226c42998143035a0c1448683e7206626ac1e689a8970705e44e64b7b8d6e11543694b758cee454a5b9c7570a3a12b25b7c7570a3a52bc33b84a9094e4944aef4b5d8a7a33e25a9c9092286281a5a8c7672369177e37a85de95171b2c3ef4a33856e250a4c9c32728b5261e741920c92371b1c36948a1864e53ba3f5c685249d041e7a48f471ea2041c7dc478f8f1e28fa117c7eb06fa0d6c11782f08fd709348a483a306fa0f0c11788a105ee1c641268eb30b4600cc8b0936f1236413c3f580c12872185c2bc956325ea090248dc09905ee168c38c824d0be20f2ca948ed4914309341be8270911b18543af4667a3a61fea117c24d00660df41d1822f1e52569c1b2422f849a452401985fd009e458c1d1824d111a15c4309849d053a08bc97981c110f908bea0a888c84430884333822f045a3dc2333c221211608c47b542218442199a446c3a3006617f4027916106fa460402382ee91130b24031870b21f6127c179487d803a0054062485790ae06b243cc14f2b75218628a80ad26f121761b688a3114e45bc3e294e3033d215612a95b0909f11dc901484381aa05540d448378b3e46ea411c6372519207e270874482fb121c0be84c0903b1b1c36085848fc714dc260845509ce15623edc52d20a91e6629195af0e0e064c2a181e70902102423387990936125439647998812119c24d943a8f271adc33484dd0da51e4612682708dc70db48c98ffc8dab453c8a146d38a7a1d02367c51d0a6a1564a5786772b764cb402592508baf45bc44a93a722ca1c4a2e9c74d070a1ca22e8c5390a3a1d14270874689bb18c42e840558062084402a8b5d09b917062dd931e8b5b4ba431e87c925e21aaa03dc3fb00f513f61c38f1929f646d4305858489c3170427091b489b71ae46e944d7849a22248c844ab8b72427a24dc5f11d4901ce028802d00e504ae09582ff0fc61e9c0b244619146229c8b787c5035e07d69d381f50dad0c062998300883f1ec444983d48607145c9bc83031d850f5636b88650607028c2fe868c86030e7c8a7889f11221cdc06786211b9d08a631f86f10da908962a0840f0c56119a102c53d0d6e1d020a8c75f02c502ce0598662822b011403083f124a609ec1f240c7821a392a01cc04507c500ce0a8870d040a074c01980390dc63b8c73d40398072082c019820502a2173406381152b861bf208ac1d30229031e019870b069e1c1c1ae80c70b4e1e64178868a818f00cc181835d069e0bcc65c8977009608140e980c7044a01a48aa422586060d741a782f319721c246ba803909e60d5c27c822509820c7c6b38cf10d4a0ca47704225860613cc1ae834f05e632e44bb81390e0e35cc3848d750072082c10284f90d9e1f746af82251639031e019830306ba0d3c1798cb912ee012c09c87071ae61c246ba820503a613cc1ab84f90046062498a8b1d018e1b3c112ce110f624e9a063c357060613cc3848d7506ba13e4260831f1ace4f9c6784039806608140e98e3f0b4e0c0c0a88e7b06ba0d3c17985cd00721bf465c897709f2223c2798189098100e60a88033040a074c71f85a71cf60d741a782f3060632dc149888f03a638fc2d380390bae218495e80c71cf20b9473840c792ee031c11282e5031e37e2112c977031e378a063c0310da500e64bb835d069e0bcc25785cd0e0e3a8401c84db106e490201cc48b2826213a019c303040a074c0a88e3f111e161c25780391d0a3a24377803d1ca23a141178e8903a638fc2eb885d10b646cc8f680c70066063c6ec40c79d12161c1ea913f0b463a5c8ef80a108aa115c74d8e310b5a385a01cc2050606054401c8ecb044a08a41808ecb044a1c34384943318e63b6c14485ad0fb638dc0638e14860308941b0835723b63b3c40e8e150602119471b8105023a2a22180cedb2b1e16b406342298b9a09045d34039840a223c2e5830303a605442e6870d09e60d5c383870909f21bbc11480390482474c3ee8bab175a2ea49eb86bf156e1bf47088e53169e224c5b98e1f174500e60a882290dde08140e98e3f0b0e0c0c230841f007e00e418081e4807305441148303040a074c71f86ef08c2107c3c9888f00720b5c24d818f1cd1126e01f86ef095e161c38387090936187c24583d5103e46ac26b85470ebd126e37884f909e6164a20fc361069e3bec2d185d304ca09cc60e867d17d20b8c20f4461869e13ac1ae84f90c9a0b947fd82f3094632cc248841f831e396a181c20502a200e41b0834f06ae0d7424d864d05e61e44181884308ae0fe474484fd1c760b948ed828918b10c0e01c8151040a0ffc0e98e3f0b4a126c326835d069e0bcc181841f08c202842558bf28f23126c3268e7b0b9a) (ReplayFast.packedGroup 6 0x4e3a16ec52d0a160ef49bc880d1026028c8a7880b035e1524067846902490aa61c8838d11d10a0e29a855884c704e4add425b83a607541d78262842f14ac39b4215806609ea0f5c0f90186062a0ecc6611ff9068606188ef031726f408fc8f911a1030e0eb811f068e030c178818b023e0e8c0e081a11466559a0d0c90f12160ab4456418b831e54fa065c89f10060a0c39b40c3823e0e844d080c30e1e032c08f83a307420e9c2c0857d0aee160c31c818b0da21a2c509896703a6434c34c8a088317030c065811f071608cc0d089430316260a0d0c11f0746259a0c5c2c506ea1c0c2c0857d0aee160c1228809113a432c77840c3823e0e9406183a311c62384472824506e20e8447482a911be0e2c16283a712121c1447788ab038a23ec3dc93c88187047c1d183a70186252c4b782a9124e23bc15688dc8187047c0e0853307420e9c1c5857d0b06030c0c586d1038a06840f5821529ee23540ec88ae842b0b1438287bf0f8a4cd445389470a1a24f20c5c5330382030c08f83a10342062c0f5c92f055a22e20d0c92b055a22d20c5c1c10e0a047c1c582c503161efca7b88d9115e528410b88c48317047c1d0838b03164cd4a5082148187047c1d180250e0a0e841c5801b004e24a44b6894d12a222cc1b882c5034252844ae815301863734055814304b506861d083a312a20e9c2be85830da207644b5418b934a2524a8089888197047c1d183a1074e0e941c580cb0316252450c8989120a26944b682450e0a0dc416287e50f7e53dc0e088d88317062c08f83a307420e9c1c5870305ba06844c6894b134e25bc1ba8245058a1f943df87db038223720d0c2dd0316142408f83a30716068449481c11166561472a41a185ba068408f83a3074a074c0f5938f078207046c343c185120a1c80741eb85ba229c3e294f70ab6229c3e294f70e06047c1d081eb038222e20f5c8a70f8a53dc451811f07160b1499a81ea85bb047c1d288fe83430efc08f418b8196062c119811f07460e841d3838b127a281c4cf896312fe281412282c506ea1c1440187b11caa070446640cb8c9a062c3ac801b004a047c1a387290a46032c01394a102a60e8c1d083a70716085416e898d134e25bc4f089ef06e20b1412281a10162050c3d88e0910050b76013801b02a60b744a682ad0ab50b761b8870505ba25744cc89d5048a52b216ec3710e0a0f044a88995048a068405881430f620b747de43c186e21c14162821712b249340a180b104b71ec4a538fbc842f0b141b88705048a200c3d8924c842b047c1d183a7074a252c49588e1125224dc92687b1229e53dc0f5c1c1115d062e326811f07460e841d3838b0afa15dc0e989911032062c4a5892b128e24bc494893d0a5607aca7c890a831726442c1811f074e0e842be86d114120e941d383a10746193440c818b14262684295898303b31a641b8832b2512096c848418b940e23ec4cf896312fe0dc429982452511047e08f8943038215dc38385810036009406186190315047e0ea81d7023e0e040ec411f9286085408f81d50042075c1b28217006d047e1e08215023e085c1348fda842f006c012811d0185085608f953f042a242c0e08a33115d0856a9f801b004a248413482150382030a10ac1d304ca085c10a8fcc83b30d940e089a8823f013c8c0811f03b1098e074829c83b30df413183c10ab626ac0e088af031a076445e88b90652424a4d5c26303a616042bb86192101156e0e088b484c7156c61082628ab7074c11b8263838222b208fc04f2302047ca9f8a331241047e08f80f900360084046411f93560df41b383c1023e042c0508263038a06f42ad411f8036009407c80c303a6075c93681c5031a063c08f816308e2272208fc1d301423f747f28fc7023e3f024d5c01b004a03e4061837d06ce074c0eb8469135606340c7926d038a06f44d88fd71fbe3f9c7e4811f1f8526c6055855b929224f42ad88e0935716042bb8618823f0b8c08f49a98036008401280c3006d266e0ea81d706fe5554aa983649323260c50486551419254e30a83872aa924ee1f284a4926314d4a8348f98572250a47ac1d303ae2f52477c08b2a7d23261c881d303ae22d419388b91706232429881ad02aa0c6c19083ad0d2a379446e4233838a08cc50689bd038623444c182b905660aec490837503a6075ca9f818d1286259c94e89a111d70c9c839940a918306fc47f43d5a2de22541ea45638ac6064245ec1d303ae45ca2e0c03303cd15361c88393121108ce3ab81c3037e08cc4c185810afa15dc00d80270b06170448688c12a8622f42a68153118a050c1e690349177006c01280c304ce24ea2e0c9830eae06fc11981c30036009c012890d018a15340a989db015a3efc0a189e68a9b16042bb8077295e0e1c30d4429870e09c2119c9830eae074c1198429068e01dc47a81c511d60c9c4748b8311f213144774429838a23ac193833111d2237c0eb81d3063a0c6c0c681d3047a153437993588467260c3ab842903860714119853909b60a943a285c113620c9c45c899b1f5a1a4c4a845c18eae136c0e2857703a6006c3df916f13562dbca58818f0b8108ce21481c313061d5c00d81d5004a08cc1338387018a09c2256c155292908ce25681c503a6075411988bb0a660e7c4da893113220dcc05589a90f62453c44f94951122))) (q (ReplayFast.packedGroup 6 0xa7410088f5024205ecad3836506ce4724444862111de1f0c1c89369057a0f4c5bf8911122a14cc39b84ff21e2145c45387b1112606743e287770252224402b846087a70e4432a83330ab50af65be8bd7291e059a0dcc3a927a2093414e820111ea04840bd95a706ca0dfc8e4888911de1f0c55a8b9f16e251ac9b48ba082f70ea49e8824d053a080447a812126ce06541b2837f06ce02ec05a80bf01464724444862111de1f0c15e8abf02f610ec18f81b90d2a149c5e7907311461cc45e842bd97360af45d98b7d0a2a067c3d88391075207aca31833317ae2f4c0b59440857b08045bc94db17720524241816b10b106662a580a082434b4438683a92392093414e870b24d216741a7879102420474a03412187524f441a7870b0f224724126829d25a2127c2fe888911de1f0c09080a309e60af44bb8189037219945614121869e0ea4385879101464b4438691c9049a0a7493485a50b3a127c2fe870927a2222410088f50c4223bc3e18121057a0da44bb813903120c7c34a81990cca2f5a0ccc3910a661ce4451916f03310af63328b7c82431c2412c827d02422dfc5be8bbd16e1048607c8499023a048415e87e90fda478c95e844d1d0a3a4c6ec80a107ea0f4a47ac349059e4d9c3c848ef8752093414e82010e0e0e1c4759367032a5112475c3870f2122261c1888891d314f435b874b07621d12472c1430dc5235629e88d491b31afc75b46eb86d21baa2e8c3a90ba1126624c8e8891ab05e4a2f48d18752540a141c519050523362908b7482fb14fc0be48b98a324cb2459c3851e7122be29195ae80f30ba403c436186a60d8226dc75109b5207e3068e768f6b0ddc3da47f586f63cda375c3270fe91746a3c940c8b0314ec9a1457d87624ed22bbd1cf2af5158e1d694ea8abb1674954442d8b3a5472214c3ad285d0d861b08efc878311dc13d8197032a0fb405e802907b6492a154c53d242e215440e427f8a7a20743a241d78a7a06d61c083a703690756168864a83a711c45d341b58e9e207c400418b8e9601da08fd4631019044e5cd82b916b503de1d38753054900863a685d08037250c2c0857d03a607540eb802100360dfcaaa82710bfa013c0c5811f036a096c31c83bf04fe0a3408980f6851b0f04811828521a109fe0e088b2831707540eb8709074e0d9208fca0d03aa0dfc13880a32aaa17f4332401b8042250c0ea818b2aaa09d48a48367070e26f44c180a3023e0aa4159838f055e0a3405f801b085a028c0e987030dae1ec43dd889d0ffe0b6c172880304fe0a040899004851b047c46c88cd11c6145c45c9379051a0ccc46a42a9823e25b44b188e30a2e1b5c4a887bb051a227440b896a831700844a181d5137a10a41a38271031606d4154811d12ce0abca9f892085530aa4459442d91de2492214c5fd009e07540eb825b0317062c4b382a98566234212dc7071c0d062e2ae83831306259c15788af1419009e0568664804300844de894303a61fec232908c804300844a1402587620d92010c18b04b61bac472802103aa074c1d4829d11de24941c3811304e100861db81d711d20094197802111de248c1c182f30cf22492012c2a906da0094045802712a6158c16e8904804f16042bb81d5004e028c13a8271070e185a013c2a90386006a012c1d5124a0e1c4a982710852247a010c8ef0859006e00d8021004e00949bc81eb0a16275a474c8ef122d23960c586eb0e1e15741c18983115f238c38788e483171bac1db818b141a22bc4c188e311cb047c2be857703a624844ff89a1051a53e2471c36d11d51bae15d88d106da096c47f93691426074c375881907520cb44d0481990324fc2375c1d303aa0a7c14e86210dd523066f888908abb16042bb81d504e21574aaa48bb858a3a1a214c0a303d714549bc41b5885203e438381eb070e06d48c0899b0f5906d607c81b5077e22ec46041b591c60ebc0da48e3885241f20dac9bd0566259a07bc021004a06d407b48e18a22050c19986e291930dcc2d7442981f2232445d8428919303e43ad818b80360094214818b12a60312214c1d5118210a40c548c183aa0e0413880c28adf0db428a819c8ac7047c502454d8cb619442b7431d86f60cb41de428d83a62e0c0e981d7051a1ae41d6831c851b23042858983023e0db42a6959529aa0a344848563077a428419887bf108e249c0d7854911de04144644563921256542a6850b06da20344078813229e45bc44a880b16a606bc8a28da70a920554067813908d2158a146c98311821534a6a95950e060db40e981d503ae55bc39b869511c22034407914f22de225485091450dae369ca99886505be028c4018261063a0c8447a9079068e0554138828d22862b1a470d4d52ade1a541b681d3077a428419087bf02aa450c47f48df8766237635b8835118b119474848c183a6075c42442638c9a098a45ed3950ab108ce3a882a4823f047c1198a0c916b41cc3df4233876e22d445e8a0904660e44460423386da549c2ad89e70c9a26440a78232917b282419b88bc915f0e0c45748bd924215f42bb81d329f108ce0eb91f0823f283411988af0706070c08f48b58386062a457c1d7115b506c17948ab827244ba40cc80d229e227c1d246d18a121a2e1b7833322ba205a2c1c5fd29150aa61c6838f0552096c4a8455ba87a0ef21d2c891290e) (q (ReplayFast.packedGroup 6 0xf1c382852b09c51e4e3c9951b09b931d60e088da98c742944d14c2d8d761ac40d04c2388ee208250cc1391199273623f949887bf05e44e692f707bd242e1e483c7143120e629087290e4a0d2430786091216254441c862c89eb0db40af853110ad0cae2428ef484571c243a384f5068e08ac28085f323690bb6162832b05d93086308872c97e305cc5ae4beb87b20f6c26e891705263a425f4c6df0e25295628f8a5497c71da40b14b758a822dd25ebc089270e020c0144bd58d6e2316462843a97a711ac2a448f791ee133c4784bc3abba15225d9c469175b13c47224ba98e7613825c6cb8d11ed2e8e1f68028942f27e42658a16973f1efc72f49698d2625a25cbc52d0a120e44ac149db8022002c1e483c7072220144ed880d02ca0c241de4b8d89a2240a5c3c9fb098627c25bfcb7f13ee13444f14b7f8996130c4f54a0987920f1c98e839f1411272646584c3118d26ce4db84c313651fbe1e483c70fde27225bec45b22d52dee30a917e96eb1da43a24b6f876620d2500c42114012d4e0f38483122106d629081b4969f15040da4ac78eca058a562c04526c12b0e030957924a52aee3a686928843071421089be95670f141e3902494334e9c28b91a291e706f44794263912a45bc9d382630ffd108621089ca940b14d4963442188422774019851b140a286452a84cd13e9295620488b108fe065c0ca83ed146723fc01483db0949286650284d313d1107e180841e942700cc1e04a0d80924562504c9db140f12c46f24a059416281450a8705084227741e483c7140e1d5c50781bf1202145c2998805083d281e210890d13b9281621089dd13c31d44486494f87ca22e2210c9cb13c211b421048b7916e253c06a88e693ff0f8c1f080152af11e7e3cf816493df0d541a6802093cf0ec40104421878a0f1c9178515084127860e188d293b70f241e384e30f8e06b24ebc36f27e127561b7870307920f1c402880d11264fc4376926093930e442b5856711461efc4078de5035a4ab49f849c187920f1c27187c70f7606bc07f819e937b14e43a88558936b0df493549b18b8e04524d5c12714f526a61d481f7053e269e1ac8d98934b54bc6c449a1a29e227c460499f92d6266e8d788c89333144c9b24995878e0f243f749918c1206824c6c06723f9262628e872c930f308c5f594db18591f4e6318cd11b2e19746dd466d841e1f4a216c5d9229210b43ea82510cda06824c1c431239d25fe1d493a492e30e4c1b78509077a1b9c37693232add25be295852d166125b62a4852b0a5a2d2c2688b3092d7141c9b249678f4a1d924b1c35123050a163a8937e83db0a1402c81ec92bb0ba40f249598c7a1b7c91341e5a61207924a9c5bb0dea1772477c5a30be6068200dc01b11dd080600d8200836b006c0da41d78036075a13fc01b04fd0aa600d82a88783006c1e0479980361e624a8c01b130d137600d84dc903b006c40e449b8036126a270c01b09c113f600d84fc8f27006c3c9402180360082031c01b00c502f600d80bc8d87006c361494d80363b8a177c01b05dd252e00d94be9293006c4b849478036508a4a1c01b2a7524f600d9534926f006ca85492f80365432495c01b2a2524a600d9510924f006c5a74925803633fa1dcc01b0771158e00d85629247006c6824833803620ca490c01b28d918b600d862c923f006c9a2491d803629522c0c01b0b01246600d93e8922f006c98a4429803610a248ac01b20a5244600d8f0e921f006c97c490b80363a0a18bc01b062d242600d8e46920b006c73948ff8036473247dc01b279523e600d936691eb006c9a645ad80364b222c2c01b2461109600d84248457006c91041a180361612014c01b0051030e37085ac8037030c4de81a1056a006a06dc4910076036a0d0c92104560682061c0c30457096400d4213a772084c86482111f49084e11582131efd13d61aa84f50e8d0ff69dd930522320ff47d148899e9a09ac7d7421fa1724c34842821f2155216629693c68e63227c8a785330e6206b23f6d3232b591dae8a7889f292a1cc69af8de484b70ebc12d43dfab364b1a0f8c6a907be07c2359c1f901e60a82303cf6f163d16ae291872c8b2b1d5c8d8454b8252015c3b5452780ae02442d544f38e32078a24fc2cf273512662de827b2b1911862ca82650c0d036e09480da87eb1acc168831e87a712040f342bd83b64cc214ec6fb00061c02100c19526ce569a0bdc1bb02f506e61c9852b299505ee1d493d1049a0a7410088f5024205ecad3836506fe472431088ef0f8609f40dc82bd156a2e749b48ba109fe2e7c5d0879b172e0e7c299891d123203e40aa815d02b20c7c34a87391146229c8b787c50dae4e9c448809120b50af60dc83a927a2093414e820111ea23bc3e182bd07a62f4c1fa81c317910fd63cd8bc309922eaa1e9d36907524f44126829d2392222410088f50c421f0c1e9839105fa13fc9c790f1114e53543d8880d0f8a244448a86d7274e3ff44488091025200d419c805721050f4e12687c317a10af60dc83a927a2093414e91c911121f0c560824d0f862acc1d493d111de2b0c14e820111ea47243109369158a0e4ca6a87370f3614bc55d41b987524f44126829d040223d4090817b2b4e0d941b391c9111223bc3e181b9057a2b0c55986550666156c1c9936915890af61d493d1049a) (ReplayFast.packedGroup 6 0x3e0058a0e800b2804285852d078e0f2427187bb033e028cabb8995108e152423487f11136122c00591ff000a219450740059402142c29683c70792138c3dd819f014626544238549001610744ef8005135a01d41cd895b234a24d472a800e80eb2804285852d132a211c2a489c1001f07044614005878e0f24500850b0a5a1fc444d87ff132a211c2a484e30f76067c20e819d0efe1f1c2b6856b000a159c2b0856907222e5c1de89d50165002e03a800f08fe1484005833d0a7a00449ec80dd0e5219bc24d86d3123608aa06ec53d068e0d343a393d504fd004629e847f0a421c1c39291b50d020d1c1a6827f27a61d1a005c0dd142a075c1c88075001e040c1a1800b229e2034a6382a711aa0042005ca010a5a142c1a1800b0a9211a403a853d0722003c23f8521228606bc0aa80cf258e1cec36086cb078a0514a6343c588fe1484500850b00224fb40a2c80f22de067409c84a70d021602008c5210fd625ca005c391001e122c03a84af1402142c008800b000a2114423884d229e45bc3bf9143033a531c153879f02890d0e3a58a0a83af01d40078521067a075c4df433d81ba2852081c52101ba0db41b981030e9e1fac4c741038a421fac4ba400f801e040c06e8a0113a6270c3a584d1139d040e06e8a01099e13544f8874b13d5031e0458190801f2804296850b018e26544238549078e0f2427187bb0efe1f1c03a84af02060d0c07c89bf06da0e441de91432aae45140d7833d10120974007433d8ad6002c19e400f801e002c2b482810fc21e521a1c1c102050cf616c812a845b169c1f040c780ea2804063822d13d6133c4e7422d9402135426889c2818f037450080c70db612bc06e856b0016159c15286b70f5e0ec47a187ab0d4e3b144458ea724ba19b4772410380ea068c50084210392040c0eb80f70a46553446b410381ba2804063c9f1099e274a03aca0100ea2dfc116874b018e040c4d981c1139253f44978f1508de2772081ca0100ea2dfc116874b018e0f147808343020614b40d1850b084200141db81c91586380419e85492a4a21148a782dd111e06b44998ec4867b28045bf822d0e960f147808ac31c0210044e540c78206031c500807516fe14b428583c9078e138c4ca87c70efe211c2a4833d0722450c1de89c102aa27240c8808b2afa0cc4196898524b2268a19eca010a5a142c4ca88470a92040c03a8b7f045a1d2c4d981c1139227041cb8c628207280403a8b7f045a1d2c296850b07920f1c1a0836d09c626cc3e381c113921f6c4b440c7940201d45bf822d0e96109c383852d0a160f241e38139018e0cf41a0836d09c626544d987c70f76211c0e081af0336152407f89c8818f04e4500852d0a160f241e3819d0f6245bc8a78805108e0d0c2a481ad035e063c7728e010206031a116c0dd170e2802063c3c50ace3c04025818f1c02100443b822d1d8a031c14d8f2480eb01d42138a0a836b15040da4075940214b406e850b07920f1c03a84e30f76197c4fd84c913a5197e33b85211402142c3a5818b295e0d1c1b3819d027212a425385a509de1d143a385f1062d01d62138a010f2e13240d180dd142a19dca50848b0e0e1c3c210856b078a002c00285610e96062ca578f011b8e3cf41a483470b4a072432f921d01f2220424d878d0e8601d44d88e008f2f19dc06e83c513f61d2c0c594af1e020d241a385a5243a2462213ca01084e13544e244278996280206eca010a160044007800b07920f1c382852b279e327445187bf108e15243f78427117e231c473938f14120e7c44894951bca055434a88ed13ee14344ce8165074222cc18f87a912f60b0c3cb83731012270414780dc91db0f241e38a01279e228c4738de50d2a1efca4a8155271e14ac28588470a92224406786211765239e21387ef140206f447348c78fde231c0de88ec918f109c500852b0a160f241e393cf108e152423487050fe2226c3df88a3271e2244a4a8de50c42033c0aa8695175a282450b88c713ed23b62138a0111cf240c26a88f0918f1b7c3ff48bf884e1fbc500852b0a160f241e393cf108e152423487bf11462dfc0de8b8d116f4e3c44894951bca188467c442791da1fbc500852b0a160f241e393cf108e152438281bd084e23dc1cf89c1038222fc26788c6884f1fbc21381bd0eb228041e483c70a564f3c3df88a3067a0dcc1bb87350d2a1bec33c88e7125a22449be81c1116d109e47683c707922804285852b0e0a1fc444d8c9d0f7627a4507837b084d23b63f78a010a56142c1e483c7279e211c2a484690e0a1fc444d8c9d0f765284476819d033e04e405189070ffe1c54988864d0bfa55dc4ed91ff11e5276e1e383c91402142c295870511da1fbc9e788470a920e7c4e081c111a5241e63a8907073e276a63ac1bd0fdd276e500850b0fde14ac1e483c7279e211c2a48705138231d2476c7ef29420dcc1bd92ed131502ce17392db01651fbe67888ed120228041e483c7279e228cab7850b0e0a14ac1c9880f06da0ef43738a0913b63f4c3f748ed940214ac28583c9078e4f3c423854908d21c143df88a311da4e3c5048891292a379431089b719f3033c0aa8695175933c60dd89bf140214ac28583c9078e4f3c4238549193a1eecaab810b11a532e61be92e691af280446384d111ad32ce29085850e493276500850b0792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b49f68d0100c6231a481c47521b523ce2b281b903be1dbe3ab890c8acb23cc0ef81b90e0e2a7c2b28abb1b6236041c9876f1b5a21844638333065e0e1c66580631a011dbe55d8db10a3a1d5c91787b1229e06fc59a8891019e1dbc46384fd0c6a51ba480c38700ed23ce4738b0d0aca2a7c0ef81b911e6231a47bc01f07e123ce6918387049a279c6a0876f11e6539c6708d3d0f12379406788a322de50a4464813919520bdc8a482f10d0619c41a8936e91e71dbc1c389e71a8214743ab84df09fa32a431a81fb0542033c44887bf22de2322473c1bf03bd191ea7d8316884346bc4b5430b862e56ca0efc1df1b490bae2a083b303261c1c21081e7018202e424183b9122d077e0dc8a9f0c8e34ec4738569070e142c6d8852b0ada1524423916f245e555c6c080a316f507761b8889f271e16cc8a7869f29220c2c0ab82eb03ba077c4334647953e159469d86471dda239a323c50b0c8d0bee0b2801385f6004a478c74b068123b626e859a91cf0ae461e48dd8c22182c0d048db8cf2393a461c39f2b0906e60dc8dae8cc319849f641b9953e06e446181c5118f231c61e48c38372071446148d78a2e21746f248c38aca06e454f876f037e230c69d8dad166a145c46b8db110ba539c9ae8d0091af0e4446b8637060653941978d0091af0e4454f824d1b0202b44308665066617f48a48cca918706fc3b7827d1a760dbc4f98b350a2e19046d894e710ba34046f2938f21ee1a7c351948b24c217ac2c887948edf1dbc69d456591862a7a0dccda503722a7c46b88db11ba239c2b4856491cf528c59a88d31b6123760de81b891b732141568c3c91af36940dc8a9f037a0dfc59a88d31b622edc40348d38a5a14241cf95850dae042c07e955a837306e40e448cb86de42849f846478ac22cd218ac3150c8e51fa3d3d425235e26620dcca9f11860ebc4638c3d049a34ec15d8da5177e232c77680f51b620a8c4cc86210c6a18bc6c081b90f4e332a465c36f108e21348c4877f06920e0c9228ccb1a0242849c048c7857234ea461cc85056634ea45fc373033d22b63ed914f108a14b428390ee90c715d443148878df612f4380488197ae4f8243fc54b0f4121de25487090a8a079c24183d307662faa436c189122d205e8c28e1e8acb2a7c0de85650a5a2cd22b2c509166a1524423837b1b5a4f1c8b788950e26134440b8939274e19345f7813924ae2ffc1cb8f6902ae056c0fa85648f1b101c3c648678e4a1e32428c5090a9246b441f483ba2de452a417c471278d20961c194d9128648d2403cdad09aa35923f8d0550fdf1c6c9e447e1847a1bdc17b47c789ba3a423e0cbdf28491e0629687810fb51ea62d9863d0f2b189c43787948edf0aec5df46638b22198c43f876e8f4f0ebc0c9824d07063acc8c681a08f3f1c2c900479d8f6248ba2a5c8670f290016002854a8a4f0014293454d800a15320fac00503e91e5e00293ea802700140094795800a201a3c6c00510751de600288508edf00144124725800a1de238bc0050edd1b4e346936123b9143e287865d0e2d1a9e34686a723b9043e448879d021d1abe0858fba8d4f45dc9b0465f8c6e48a424189148c831d44349456d856632122b5c62128f915a62388d648acf11bc6c04561a88e03f4085952489c70b246ef429583ee0a540678f08896b1efc3e087e50ff2506221dc38700410f1e2a083c6884f1d2ca7d83c68843148c3d284090c2a140432091d52412169c1e4c3e7003212221e3c7450d5e24621e2c383059222b20f9c26703e61e921a0c6b509f90cf67c68e428457203444983bd0dda54ca0ebc39f0e0a453c44f830b100505161648d988207145c3d8889325b62192059c515073e07ac6e4955680eb001432a805722ea412c44d8129027e1df40b286d721461e9a007c7bf11463794a4a869502aa44e2002ca01000a13544e5400594160cf400288df001e28044fa84c313d1003e0028bf1001e02cc5078103000a01d43a5818b2642252c3958367132e26b4a628978816728040a28a010a160f241e381d7100a0d04115884722de197c2d780b28457280428580050a9211bc0dd88d2816702cc00241d7800a280428587b1108a197c2a4846f0165003e500850b07920f1c381837b03ae08ac4ee800f0a5220141a1c7b1108a224c36b93110a91003e00780050376232a115ca01028a0dec3818a010a160f241e3880512161ec4422889302721b5c2a487ff0e2a028c234864d0bfa4c2a0ebcbf10009040e407916f101a20bc0028a010792040c0eb822b0e9603344368695068614a425a815508ca10ea1a1c0050e964b2c03a8a0113c626dc926914512f604e413fc67905ed08ae00283b3140227b426188dd13f1075e40680050766280428583c9078e1c0c402852911ba27d2081c80f22de20340028a010a160f241e38bf10cbe040c3818805028b14a44fa4103940227e426489d0816706ec46d4005800a240203ac005037a2402007ca010a1611bc559400b81160492002ca010a5a142c1e483c7000a003c381837b09c61fc43dd889b0ffe221c4f44005800a1c0c007400580160f1c1e48a010a1614b43f8889b00ea001432687ff141d01d6500852d0a160f1c1e484e30f76002c09c890b2b52053c4c54005801600141b9837b25b2262a002c005078e0f24500850b0a5a1fc444d85fd10ca) (q (ReplayFast.packedGroup 6 0x244d8c19308fe0e0c0a78e5902e64a1c8e1908903220d744d84af38a8e2bcc0e44af9899e2c6a579d19905662bbe63e84cf18e5251e29189469587207c40e4ab382aa2d7252fc62d055129763658320945314f43a593848ac3142c2b04a179616493457748cd88fe14841c38677119a48b43d29126942b03044ce49a3a9ea1aec4d14a0f8182111a505cd37249a32ba504cd15249a328a12dc24d04b5280653f84d514e9269623789a493f70d2478e49f9908a2f4a4fac46f0f0126fe423884d0efe232a438cd210f4e34d21fecd130f4e3472004c00907fa21c42a3803314aa0724066847f23861a548cc850b0887110c26a8998936701147464999954e259e4ee8d4a819b03342328b6e90e3151c3b387692522206c0e448358a42103c208858511fe129a40dc3870a4211fc29d819316de1404207845f1d221b0436388dd0893161439643fd80120ff42a381c9006611fc2a38193259609ecaee847b2386466434a843d0a16110eaee8871151110f6001911907f210148828fa3057a26c21fec5470012481c5f881730eca0e1c4cc43dd94be066e54c8a5d29b62ab202dca5b152e536c554400993aa151c0e491990012016a0bec0c107d6273c1ee84488013151c00481c8810f35bca6d8cb68013151c00480871366110c01983ed07d6099c204853b233217a40be844b0d7e1ac49478967014610dc21e819b08ca207c0d081db07fa08e485743fd87fa08f4514419b82fa1ac434a848723324b2c2858835034e0d441c592a1026e1a4409c829d103614ac39a88a322de066a4b3c3eb07da17a40be86b1139e09d22f4c9111339110e1f580c108861ac44e783dd03921126224883487bb273c060845708ca111c40f83dd034111261a392be8887030429d89d10982277c24283dd139e06849018455103d021e00484090a76151c4d9844925221d9c3b486150f4a148c347844b08120fb40439159133a115c221444b832a514a043c0c108962534043444987d614ec4b384c1090a273c27d89d11c6a10241f680330bd2267448a8457137e4a4c22445e98bd207224b3c6b70de2259a4efc9d109824efc24289ce8bd30304204853b03262f543b286150f4a469c2f492ce93830d1c13849b38a8e05cc0e4497399fa3da45984279870e19d46104087918a0722004c547001207248cc805b93be547a004c54704f207248cc817307d6002435f93d729a249cc4e884850df6176c27e8690801357742a3847b04f207249658f1312e614942a3847b2bba07240b9906d2332068c7898033095e1eac8638009224227d425b87b3208a118c716818f1365002602d85b7061a021c004491d864e427213cc54708f607248cc817317aa1d941c389c112ae1afc9eb83ab0f3649cc23280ed1c6a12141f5891d06b22374044827913ef1cf40c849c18a8e07243d6817317aa1d944b9c17317aa4664aee850b12e61a544e0887190e2347c1598c7892e70e1c0b98bd52332577428584f113a2470c71a83eb090a0b5446e872d0c9a19d40d082510bf64544310838b0e9227dc267897319e6228465e49f58a1627d44e0c4cf138227de69b82b3190127d64fa88718a56465c43849f5997a050c6b149c18a561524422889f0e6a4dd44e0499d933a27ce05c802893e34d8413c49ed84a209da012c709049a00924f5c3912b55173e29685ce93d314f45be49e391ba09d24efc2b313ba134463e491992322cb24eec2b31925276e1c98845219a21324eaca89099e2a5a4e9ca9b099e2a324e8c4e724f5273e309860d034126764ce80289397041407e8ff4939319e43d249c5a3c213c42098c2c93870e4c4e0c39d18b926fe488848708c526de24284c0933353d44cc922c93673e8c5cc901a935b4f5440f49a388fe249c61683d92b99267693b8fd4933318443058c2c932f11c45c849958d7e519a4c7c4850c95262e1598c7a930b453c44f91d3074925ee15d8abe92f305e4953497581064eda4b9c4cf1a3d25a61598c9692bf0da4a62490b82ee242a4add4971125252e1598c949273133c68c49359b3e24ce2678d70925b0acc573486988fe147c43449198cba194c57c490b82da00a2483c27104ea16748d0456782ca06e413381df153e230c483937d0a16151c2b395950a9221148a78b350fb63212483c1df02ca4c5a461c1bd03bd05960dc81df0eb636940b281b903be2a7c3a7850b037a30f46d88b3511864f0a473c6951a4a0a820b2c1b903be1d3c3ad8a9f077e0594126822f037a239c6648b331b5648943d888c9283e35fa473c22f049a1d643a7875b11ce507c28595950ace1524422884722de241ca318af3133e2c8a483cd8311923332473cb351b62332c6d68eb11a0105960ef83bf03721d643a7875b153e06f46d29595120e142c4858b3505fa24642858845108e453c8b788e70fb6034c068895f19123154a4a95a90252059409f801292173694aca8b351216211448cc5690a91241e48386151b4a524c6d684d11b21242e8a7889f0fb6321c644850d18c1241e6d295950ace142c59a85491b022114423914f113e45bc3ed88c9190e322462a850d27b63182481d431250a0bda479d16d04ea1c6477c48e78fb6224464445678ace3692463d443238115b6a5794b70acb182448441df9a76239c59a856503be06e43838a9f120636c44798dad060220340b38ccb070a) (ReplayFast.packedGroup 6 0x40ea108c2110436089c1078f5b091e3de2113cf6d091e3d6210dc227043640a483d421196d62db41088f83091e3d725b6cb6d20612dae5b5902a96df1aeca134b6d891e42da5b5c48f210d199e86280a0843b439c8638667043a44625b0c9cf13612bae6bc81a0941f21945a24973837a0022333c3fd12e506662b8921a807b00241bf803d03320e8c56e8a0f0cce093435f81791c6a064448a804704e1199e232866695c715ec2f04add849a3a549d7808c941f4a3422a908d0746041c50786bf02f238d497b8191008e482a507d1d32119066601e80090eb203dc0cc80cf037a4fbc5078ae108ae2b72570c03308e257746b88d6f16362954448837b1aba10fe21f87be95bb49cc3d590f8941f074c4f6c50b157e1e04ab085ce833300f42a3819908f627b437a8e3507da16f44ce909f289127b600480f70eb200f40de9273033211a44f687ab0ee527b62858abf0f022dac4698b6c8333002407b8759007a06f40cc89ed10e24aca4f6c00901ee1d6401e81bd033249cc3d58033141e074c4f68f86941f002407b8759007a06f40cc92730f5600cc52a92b313da142c3108f8717722eec2678a0e8333066443886f52bba25cc93987ab14cf2eb40c690f8833357740cc8972941f2b843a449ed94aa4acc95092df00c2494c24d8a0f011925ce2858abf0f022dac5b687a716c121c695090088f233b342c0403d80120dfc01e824d07461e44438918d1056030405c890b122a121c29d8d790982248440f8c2c90e30e8c117824d0eb20dfc415927f0032535ca4e82730bb607dc2fe8617009e15fc16a871c8f230e8c126837f251a42342e281f903561e44060899d1af2273c72141ab849a1f0c1d1822f00661d641bf882b10e2176c0d58e4290e3535c93e80c506ca008c32193909057093497d41ab9e76185a01ec00906fe06ac01e858d80ba06f40d8d263034b4a4c138403d835606c40448083133a00f437a8e34807b20ac0d580890362020c4ce8009037a03dc0c7816d090e04dc167923f032a00cc36d84af0a76102471a8a5526a64c1c34a86f1086e069c310803d08e235c458d944d18e500f6285887112e606947ff901520320fe42c6803c92e7142c2218aed21da2b7a0d2c52d0f0206942a48749108e3204a6e8c5a90e341a4831848d12e520ae0d5818f035602240d88083133a05b4243800906fe04dc1ac82d304ee1f861f589ce85a309d413889cf06b2263a0d5c1b1001200cc3ac80f705a2033c0de91770a76295412086f70dea176c2ec89ed07ce2cb44ef808782aa06ac23880871ab906ae28581ab08862bac57194db15b9110e2858af908850b460d8800901ee0dfc12086f505a2030471a83ed13390b462ec85db0dea1bdc438881f1c6a06841f684850c960b444ce87ab293904be0ca812e836300243ac837f0362176c3f08a6710562cc68fc827494cf06c43f085db0012151c23d875901ee0dfc0448a6725012c962f98e448fc306c42ed86f50dee151c00480330eb20dfc0de8b251d5645dc29d811907ca0efc59687e1209a4b1a3f0d17729fe14940a987e103212cb677c916c8fc314ec8bb817903124d6c48587ab0fc2104440d8500964b06c437a86f70a8e11ec0838b2d08fe2c940c889d1008e401c2514b2d8a8e002423d810703621bd437b875901ee2c940c884f1008e1cf4011853b08ce054c76687d4964b05e44cac7ab046d06c6004837f037a06c4755824124c609c20d8d4d7048206c40c7818d132a1afc99c499588fe1bf44e8893b8cf624ea0d8c009077e0024120837f031e06c411c82f105921eaa0d8c0090a8e11ec120837f031a535c04180330eb203dc0d8927d26a2008c1278365132a1bf459285a304e506c6596857104e2513c1ac81b0965b2c94616825104e12c9637e84f10d2215ec96f958096173a3c8564af39ef608647cd4a679d9a185c2bf8580935b1bec37f859f135925ce221897309fe2b8a4f6c3ed252507868f181e0935b1bfc1f585e092871bec37f84f11237490ca2b49178f3e273a438d2df0c72273c4f6481b89f22c941b24793890a2c948a881a0888725bc2a48845229e1f6c59543fd88de2ec21a0c40507f23e42066c2a506a2081435b80cc82fb18c448d40cda9f61e4c1a04009801226b42a381c90012466406640098012110ca8f40098a8e07241fe817d00110ff62218a7d00124c9448b83fd07d6206a1fec443128621c41fe49438a8e2c2a1fec3fd1a3d21c626788712ad91fae29087ea922f245c2a380090ece07245b793c10ed2250c59849178a8e2c2c3b28547001219e480081c9247e05cc48b83511c6526c61c19168929b112c48a4185830a05fc4ce481b91ba21022f4c1db0e01110e57984430a8e00244a68a870a8e00240e4844302fb48fc99283ed02fa17a2221c5470392466459680cd8012151c0e489b10886151c00481c913621c24066881b0ed12996532846b14cd15de1f085a70aed2cc60b9923f122e4004a188683123e1c6476e881d1d212cb657989d49617237c0e44ac38e762b0a035c06b258d253628f847f129a0722579caf3161626b62a381c90012147c23f894d832614fc4d6847f029e470c8e3894d0d592c2e2a3920f0a8e2c2c0e44b0d85660aec5b34b0b95e62c2c58684438a1611fc8e1869508852c3657987091036151c585876901992c2e2a381c915e6))) (q (ReplayFast.packedGroup 6 0x41121fec0090a8e045467a83510b8a0ff40c6818f010602249cd8029082247d21fec5470b8a0454069844f23e908c62a3847b2bba17941fe8fa3046244621fec3fd13d9171623285c48f27168c17c41a5a47206922e2c009022a0dfc1e183a70b8a16e401e92a10bb91716004837f022a52d42e2879308aa0454037804110fa02323c9c11508aa034a357c3eb0f251716004811515d64a8496f82390b8a4b548e8887d0d5d2bae0048115262d272e1288f2c8d5f0dfc13b835319e9034ea67810d020a3d5a037c9cb0d5e01ba068c0d301a21c9222dc54708f657742f2866687a30b941e841158a8e002401e811508b6208c1d1837f176615f63fd881f049a14ec575941f0ebe45ac2be4aeb849a4634a2e81fb15d624525d9c547007a045422d824d173218dc08a4823849a208c5ccd41f0ebd116e00481150746093401e837f0a8e2e1c22d81790f3e250c5c688dd15161d7a5cbc75f17232374139445b8012045422d8b8d17222e1c01e85470ebe1c1c38f881b86fe08bc12683a31036118a22dc009022a0e8c1268b870a8e00f45c8875f251a0dfc117881b172e14ec383871f08b614025cbc115171a00225c8c009022a2e445c3837f004a08bc3ef80ef28ce0064062882a9723002441181149287080c4a14b8d849a0dfc1394b87809e04641fbc5fd07ed2dfe32b8b2e96fb1c1c29088b096f70e5c2e74b6988fe47ba2f3c59d04e916362378d8d1d82194c6bd43e98aea179a08ac11503a700240de803d0fba17943b981d30a160fa426a858c96bf3e6c0809018956f06f49f7458d96be1e0455b43e996d21e04560411580120dfc08a858d07d1127e40d849e958723744a1c6cd06410fa608a8009007a151c1f481bd06fe265446a8eb707da1d7c36286cd11ba4ff2489c9cf091d0fa608a8009007a0dfc2a383e9037a265435dc6bb0c774ff494986150c761d7a1f4c115001200f42a381bd1d5653fc8bb83e913291aee032823687d305e40c883e902a623cc3af44a5a86245b224fc53b09820fb4a33940e87d314ec232916a822b00cc1f4849f022a0224041899d032a09ea1f4c3e9093e045401e854708fe2354044818f0ebe148425284a70d020f921f4c547007a04541f4849e8087011402184a487d314ec0c692c725c21aec1f491f4893f045401e8547093e2654292c8d50ebe1c1c52a449f822a00f42a3849f08f6041c46a875f0a42149493e85210066402c458452588fe012402384a4893f151c23d8525020d10d60bc8089093d06160c28912822b10d45618115007a151c21bc033086d21ae71c894306b2517221bc4090a7610dc3af85230c2a112ca24886b133910de29d845522d510d64ca8ac3022a00cc0448083133a0654243853b0812140421a843704e92d8e1ac8251063e1b140d041d5890a0752561cdf70229244e1908913063d277e3af87a50a4618548ac91c0928738e411b8913859e07f44ce4791a65e0c7a292c87d07d604ba24fc0830f2105fe0bf849e825f474411b4115807a151c29d83eb07da04bc20488210a4a04540bc80890f23063c24f899c822b4b8408a8041133a121c9d64115a5c200cc08c82750aba04540c689de8a4b00cc083823701821eac4ce82cf089638e4291875e825f04bc29d803d0a8e0fac292922908ce10449a886bb22d61d7c13a84f311ba075636281d48d770fac3d582750be31574a7c452587d657740978009077e00f41bf85250be2028c020931924fa0314127879f04e617f4279849b11ba167494b821b0cca36822f8c00906fe09d42f886390c7709c41ac8e388a4b0dfc136827500824a02136c55d0be2185c3a78638825f041c29d812f08ce38b431d8236825f14ec00482370066041c1df837f0f5605e4292819104da2d8c023812f241514961bf81790322011c940448fa4ee09ca1f4c41126a108761bf827504e2184c1ac8ac3131e1374a1b408789f6121c93b881a807b00241bf803d186200f410e848f043a00f4004837f07860d4c2a381bd010e53ec13380f70bb211ec27e83e91d5609dc3058723185a1bea1f4c4fd29f614940d3421d8012021ca50803d04ce53ec1bf83c306a60fa42a381bd296a1b6c37f8e8f0d76237413b887d1d5611ecaee91d12232441486389132035021e01e80090a8e021c23d879106fe0f0c1a994b528ba2dec2ed845707da11544ce881f185a38d2043c03d00120dfc1e1835706a606f404383eb14aa087424789ad16de1c0474782bd124e09cc2f88580843b00f4004837f07860d5c0438a5506a606f45b7803d00120dfc1e183570a76021c52a83eb06a652d407b827110fa4744a4e80c50822119c766932a810f00f4004821d010e1e4624786ff1d1e1aec4e7932a810f087401e800906fe0f0c1a98087264a1f848a44087801200f41bf81bd0f2253fc06783c306a60874a2e853b296a03dc5bd81530bb61764a9483e725264ff47e889cf09ce1ac404384c08f23002401e821d01ee4acc9508525a5be126c995421d807a00241bf83c306ae0d541a983510a8e06f4a5a80f72bba14943c887ab091e08723c8cb6f04e2250c9929149226e1e424a1c87d0a762dec2ec91d1293a0314208850109721ecc4a14b7ba6721bfa5b7ceab04e12db62d18b3096d71c2c4e792d0891f2dbc4d64227985a249c37d421b84361234247818f2081086e880818f0922) (q (ReplayFast.packedGroup 6 0x8ac407889f112a2fa4ab7421d843a0a9a41bc75925c920ae41593c690632a449e18c2880eb45d4449914f292a01d4448482b88d245bc0e948238a424f64008481b87d6249a3d1c4850f451ee6ad4813f827e04ec293479188de214238fd2a303411bd61d4926a8d9f0ad45bc46bb868e4622323d19f068518ee31093548c7303ac00d434386f6141c1a1463582aa56da317c7b9278517c66b0924d197517160aa93408afb2aa441f8a3e8acf2d1441f8ad48ab7326c41f8be68a4b01b447c82708a1b23e413a8b6d165913d633481a089d7388c601449f91f2278a22dc46b1ae1110e7118a3e887b11bc5554437832a4d4a21acec1154d01761cb84f4807b017407c803c80134b7c00444278e96191a209c38326d90ff62a0842687ef0e844da43d38e160f4a1dfc7570d9d0eee0018566871709343e143658de620da18ec0f9170d0c661b6855a85a30e4442b42bd871a0c7213dc5371105018e1c1806284db033c9148e1084630e3c1c9839115d9089e1c7839115cd08768a3850c84333f8440741d391461efc45b41a58ffe18f436b8865015e02a42ff860110cd0616161831e819b1d2c06640ef91f245b202ecc6b055a304202dc4132afd00f651c802585722f82004d2a10935000e004837f00060e8c1e18003004a0174126854715162e6402e8009000600940bc894316d6295401e822f0eb2016a02ec0250012000c1d1837f049a060c3cf805d02f2250c2a3853b172e0024001802502f208bc01e87590d7e4b1c02d405d80062a2c012c05d004a000c1268547173200f4004805d000608bc3ac803303090176004802500060dfc2a380ef0ebe069494686350c5e01740d8c47f0a4216140d5c4a3094e446c39641a58e0e2e342fe871f009e206a077c53b0012000c11783a3049a00f41bf875900b611fc0d28b8d0bfa03bc027836509d6331a077c0f301de23fc117882b1a5e49fc321955c834b0e8c126882b10fa06aca2c4025801203dc0018547004a208c07b83a306fe18dc2be40258012000c117824d06fe1f7c5c686c10bfa013c01282d51a5e09c20c1c04f07ee569a08ac84700df225408a400380061f740c1806f000606940e9803314aa06c20d2c183007a01bc00183eb135a0af4113870d14aa151caee847b1e2610f4544418380061f740378547034a060c3af870714aa074c001845a830701bc1f5800903a6151c0de853b034a000c1bf803314aa060caee847b0dea21c484f806b27fa299a0e9c03d000628ba0d8c5470bca577423d91190432431a0d2c00901ee000c3ee85e5030700f43b98a2e825f133c5444115a68e20ea02ec03d150d000e0048003037a33d41c5835706aa00f4285805d019e01bc13d95dd0b9e2882037c03d13a90196386947680bb000c02e800906fe0f0c1a8835328ba01bc032405d80120dfc00194b5041612bc2a3805d00ca022404187ab031a063c1e1835106a60e9c9cd8029271602741f591f525421774418406580120dfc00194b5132901762a3800906fe000c07b83c306a20d4c02e93af010606340c783eb273600a49c5809d23ea272c31c405d8012000c1bf83c306a652d41f5827110fa04ba001c115000600241bf8547036201940de818300ba18ea0c1c1bd00ca0dfc35d406586fe0e8403281a51705019635f81b303060c841fa8359059e01940ff945d122506c608a899500ba00cc004837f077e06340de94ff24724a4cad3916d093d061652a805a822b000c0048547022a06c421a837f074207fc0e981850d7e14944469449086e277a0c2c1850182090497a82d083a70dfc43541b18f5604562a38009000608dc11c83eb06fe4bd43d281b10ebe1bd416880c1010604520d8d2f506fe03dc10e85dd0182184c997806e822b38d44ce400392e6000c004837f034a000c004837f12e608dc02e81b0800708c4004837f00060e842a3811503fe08d40e98319077647d4208935104da2cc21ddc9cb28650c662ba92a123ea10449a882750c2223bc3af86bf0df9074e00180090e9e1b2c004837f074200f40bc831f06b209cc13885fd01463adc33289d2822b151c00480030a7611ec1bf8239022a0eec366895325ea074a08ac3a128020452136c27104ea0d645b1871911ba0c644c742318a8e11ec001823703fe00241bf83a104824bd408a81d312a617743ac81790f223b345d641d38bb61674950875f034e1cb208ac37f074203dc36585dd0b3a05e43c8400392e600241bf8003022a069603281a4822b08dc001897300ba00241bf81a480071eac00140879bf609ca001c009077e14ec2a3847b132a00f41bf83ed07d606340c78089022a2a24001875f1206074c04384c083a74b84a5c81a70be21cb2001c18d01120dfc11c8003250209b45d6411581120dfc07b82390bba1574940403d801200f408a937c807b00f40e9406f831a063c04183fc807b01bc08a800908120dfc1e183550a760d5c8f983a7071606f42e280cf296a099c01e8ae10a16173c22182308b8b01bc004837f022a52d41f687ab07862654a4e8351031a063c1fed39b133908c64b685cf108a2ba4576959715bd01be00481bd00de033c08a83fd0b8a4e3401e8ab7046101be08a85c50a8e47d4208854700de4d4423d80d280df11ec03743fd801206f408a8cf506a60dfc5b783fc9063151c23d95dd218e41b488c8fb71062) (ReplayFast.packedGroup 6 0x27f459d8c8b1b6a1ce45b5832f199e340c11b89df03fa0e1c1648e3305e219c40a3849e8ac7176c12043fd8e960ff2128c5210e5a158c1289282885b022c21646b5875a309a216c42d04811ace03f80288a4b022c0fb8236866b0cd41998bc681df09340774427828e052c014428b82aa4f8a114c74b108219e430584270df503be4ba80ee844f11fc41141fb8c5a4e82039cd43037601cc0fd8db90a2a06ec9b482291676089c6458db70d66340c35a8da526d2322c3648db5054a081414583510a4a333a364c515065e1a2ca938ec3063207ac6678d950bfa1934051923f029e12a41278eaf17451ad66db870306da14c472f815f0f7e56e48b78139160a028c3c98ccf058a0c9c25a46b39b6e42946da868b078a333a292d325226e1372114d36903761da459d8227191636dc2928da5045205742e2c08b13290a2e381836d058a0c9c4af94db101a3654559828a8a4b14c42928d03116a397a292c5251b2a536c6678383247a138c2e245258d7215041d691f70c5618c449392330dfa248c2ed815c84531adc2a0870902f22e0c1d689e9063e27441a483590a4907ee0fd8d47205e303a0fdc5d5173236e451886930a2a1d945cc8e6f1a0607ec8178db683f7311c5698c3b291603363de8e5e80e7350c039822903f603346dc42f586da07ac1de80a3101e093c8b7890b005215bc03f93e2819b14ec06682f502fa1acc6ca8db51a060bb4667942b0d6a1d04360881d11ba488a35ac62b123e137440e832a8d670e1c008860b126d0bd606685151b6a340c9f6880f22de15bc09c82f51b2a49343598cce849f093c9bd42f58a76148423f8b69094e169c38c866f07d6137417a81a083f701cc11481fb1b72340c0dd8ebb0e96310c6da864b865e381227ad23700510bd620788528453350c11487af1b7108a60bc853b045218e417a8b830d7e49cc0fe83eb098238d457642f583761d9c46a94351b6a2cec6ca8ccf066649348b89544845308a45148db884531d9c5458b9880e701cc17a81bb04521b246dc83fda9f60e1c35a83fd11e20d44325922309ea1c9a325c4e70c16237439184270c951b266d281bb1b6a2cec68184c7062636543958cce845336946218b3b0452340a2b9cc430556322a17ac07305ea42946dc42f580e636940fd83871b6a36e421485710ae624dc2638d9483f7310c6dc8693172d01ce039874b1b7101ce0dd807303f60bd45878d451a72338c28a8e5f06261efc655916f0d670e1c5b142f580e636d46d281bb1676061468141fb837607ec5878c0f1a72338c114d5171c4507ee3b381bb0d922e643ef863701d60ec475d81eb29863d041c293b305464f3435981fb06b208a491b82f5028e00a2364c7170d9202c462247178162303a364c0b115a630ec6008185865e0172039c8ef00e636d43b38d4326d206ec0c2836d160a45bc40786c9066e2f120c2d369037606141b68b0522de203c3648333199d1b269f883bd071e2b920c2c6c90592094493a40738ece23bc6a1838703760db46da8da5167614c4039815503120b441998903199d01ce0dd8da51b6a4da4057836d12c202a4039815d855e2f12039c1bb167614c44fe838f06da028c1c38259075a082c04588f3199e0ccc9f882d1101a203c0ae8159229e45bc38b8e67249a1e143f48d9500e6501414085211bc23e2c4018ba90309258605180f9191a25845728c83171a0ccc4798c56971b14c41c893f105a220340ac914f0a4e399a5bbc33716ed07460e781d1100523be3b38b8d03762e644778bad181e31145698b5907220cdc0f54bad86ee388c8b7880f1b6a350c59d8bc5066e4fc25cccc43172f322c1558d42971b02c46214b878caa0dd43f64b6f872642ec9a44021870a0082491c6b9124526364c684668e371c6c82a48a58a32129a3fccbaf13ad0cfe8cf93bc852f227c8a7922528c60e9414b9484862314cc1c88699065e1e249ba80cf114a22a415087f90efe07a419f83108baf0dec2eb4819a2da2cb49bb94308eeb26843d847398a2a0e4c0f580af01523ff4371880d229e227c17dd3e505f51bae71194630f611a8e3d886d68a9b0a2439c409586de09f4193895f103220340f4914f03ae1bac44880950d461dd42a64b6da456059a5b5c515071e0ccc902816703d61b8c40680af0152453c44f82fa96c723cc977890296630c9c02e4b058a2a555a17dd4951122379409480d90d320bea576c485093d2bae22787b28cc31a643304ae992425212570d0fd07f63e6a292c5250896223a56fc3870c22390a55bc7191d022372533c457054127b6258906093bf07fc11b8239023a16ec3b6916c8f270e0c8b6827516620d643c941f5825207d24e9c65506660c623f1c7510d6e1f8c14249cb8ea24ec2142c6b7050926d61c994d5271e232c3df9590935b0554502498f815a02ca4aec59912b925ce284948a8ac719bc34085628cc717ac331497184a600a24b6c69318b1254e1598aa8924b0aac56a403d807a2f62489cb451dda3252487c3a7052a30c2477c0eb03ee4eca473d5e31b391b2616483ad1c6623ec36481ff23f522de30887190c16249491985628deb094c37a488d849a2342441ce23146921c631091ca8ff7080c3fd486b83ee239c7454867965a4bbc17b48579bae2c1212fc10306de43dc0eb825f10c92146487836300c520ee1b7839312e2)))) (q (q (ReplayFast.packedGroup 6 0xb740d79143189e522ca9980d9050205545ae95e30c9e04ac401433f822a48fc42a833f077521563f5898485eb0aac48f8ad505ea2d141578abf085a3e3440c42f5964e0aac56a891f247e0e3c33c885520022c0c17a832d0b8a2afa45ac02511e21ef408a9325134e0eec50982af116a2ee42678ba6934f21a44c2c2ab2bb522d6045842d116a09042df89ce92a32be459549258a562d1a48fc00312490456588852d123e349c28389511a9a40bc60883831a3211ac08a854892a31fac7e7491f9622247c5098fce923f000c48f8c108517224c44d914f0efa06b414593a6923f14b43f88a7c8f7b201c478891f0a5a1ef44a889730a1625844c284d50066370452a8d8b055611ac6258549070604524c2c52d1206355c6b78343055e453c5d39143011605549ef4961928e25824b9cd4b09aa34624a8c7eb12a225866cd8957899e35b24a8c7eb128f134426a8d5c923f00945a184d51635240e10a836386c6295247ccb4309a22caa479c925162123c641c8c5891df27343d848e589c6003a46dc2c9250d23460e083ba91831d4c8af48b5811608da446c4c3077520e644688388283142c1c8852d108a211c8a7916f028122369768aee90cf450c6f284b1190905068a181af228a0504aab48558cf20e1416482f2907320e4649485383ea06ba41cc4d518e507d602b81f503391b36296914f2922450c0d793790dc6055c41c45cb8d9a172c190484f8c9a219a41cc0350a4d148e29188369067132c66a46498c920b52411c4c31a611fce33e84dc804b06ec01247e9aa821f1e26584c91a351ef61dd803c804b06f4012803d0f27000c0ef8785899234623a1c19304291d061c184e28e7311bc9e3402583760092391d16f112a1c8a2a6c3830a991cc61558c4c8e474b6c4b94565899627721b8c5230c2a1592012c02506e2132c1dd4025804a1c8c649472d89aa13446b14727986a133c60e4723804a0acc51c83bb0e2f132c55346f1a7923142341c6f10f8d00963418024821745bc0859556804b00941dd86af899231ca012c02514991a0e34182b314b51a0e1b883bb05664bb4340c4c3152d153633f928725ce1c0437d82cd23390dc61db803c863f14cc382839b048a0dc471187b1229e227c401949511220b0c0aa831f0d2a1532334d05921e116e628b870302063b0ca6093788ae7147c519456daa2a0f4c4e7456b90c612221fac16b1ad50d061d490f0864b0d2409b430f803200540c3420184020d04570420187e60ffc2008f9280371c1c00d916301ca08020aec15d1a8503a60fe88f880e703a416781c100e50b3e05f86150a46213a124c8a30f7e2302123c0851d19077607093cc83030b3c0a4934a82b7144447240e981d207046a140e9830203a4681856b1b720c3c6c2852318860edc0ad8ccf0aca4f9c304860f1b4a0774197832d1b6a2f1433c8c2d264a1bf42ec81a083bb310c2b580e91a0636e40ad8ccf27ce36943f58d950a220e4c1b5938126f2203412e81d682b72db46da832711763694299836b13fa4e04168880d101e056c44f81d722de1fcc6f28249048e49340ee8a191b2903a62b9830f1b0a03a42b9856b1b72310c59d8325028a0ad45e2432596760c3c6c285730ad636e46218ccf064a0cc43578bc4864b0dac1928db50a660ea41c9954528fa0b44406880f0c420554878873122de21541fa8349040649340d088af1b290c96299920502ce51f41688da5101a203c3108155229e227c8b788911bca493406786951b2a0c94963456b8ae60c3c1888d848a27144c41c86090c1e19bc3168950830306ec59d40e981d2255c2a18d5f081211dc233818124dd11161ed84448acb0e14ada8b508a27398c41c8cb30d0218cc4a8449f8e9648ec0c58677295e0d241a3921d0c120c5c0d087430b721be20a0c1290282149a192d2f7064910a629994ba882748ec2b6432b8a46480c5ab856485530aa4304860f14be2074338832a8553148cab98e63128e1a0c31982a8866b0edc19a43118a8203ac188430b87621d2c91d830b10660d24209862d10aa0682209c74b0cd24872185c5790c660c2a19ac33516ee33421dac729236a168c21443118c6e308a187c3b7082a01ca08fc2af157902ce08f83bc816306ec57a40739b0a01cc6a1409581ce00a2039c1bb167601cc058830f076a096412689fd1b6e0c441b7851329ce340c05990f701461c543ff916d0bfe025466740ef81de051c20943b59b6e40bc621430f80e602c45cc85151b6e322c6fa877529160c3c36b40b18162350a19fd32507d60fb424f40b1837601cc058815d16760c461b68bc5056a310c1888d03065a0ed49c043118622214419f8331199d0c466da8311066e0cfc68143b5930a20320aec15d191502c60dd807301160ed4058888d1676340c299851506da0c442b58ccf064e1b8c14582d0862314cc1888db48ad719e44ba80ef0ad60bda364d14f0a4e06ba2b5c023084d07a60f4823681630e4c0dd8c43167602c429985152b3e1ec48a79495035e0554067942d0166340a188c311065e15aa357c9a711a10ed60dd80730e5e1b245cc83871676322c38b83b51a06022c2b1877501664f9c2b780a31b4a04e4ad384a50d5e333a38bc23f11b6333c3ba83870ade493409c8d950a4219dc91684a709022372357c53b05ae257c40686af1c211b2604581bb1732) (q (ReplayFast.packedGroup 6 0x1bc44d38d3a8de320dc29184e709ca363c7088d808c972aac53e864b153e20dc71184e709ca4a52325ca7d0a462a422c6c3770a160aa4268951f1b8607041d180cd154e05149e1949b1a150c2e1d486f0855301a4185858d07221c9c6cd84cb1b2250d41548cfb0c9635ea393c0690fe20c2e1d8874b0cf2382c185884109ca1d1c03e87008b1b01a4962951f0e9e039a034c0692bb504f609e844480d301a411e8b2b047a01a457c434186222c8a034c0690b1a0d041e1cd9d099e35ba1a0c96107861c9c1a0479183ea52521a0cd311b3e0d040814727899e130c6b289471a3224d412f8cee8683097c1a08cfa8b1b01a40e089d48787151ca5183c3146236bc2618d9c8787528c2a3902f13aa28c41888d7b09863602034c79100d21c9a16ec0e7039101a607c879100d22614296850b278615843d8914f0786163469681b906fa243c26582dc8b1b4f1c91f853d0fe611a47b7864d0b1a400431b891510410f0e4c285610f22151ca8f837d07851e463c895da934b03e49034791930a1e44a5189850f22142c9e1916f0f62453c07c89a50372397c2618d9f001e33ea4d2c9850a1614b49e38469278645bc0e989348f23142c9e187b122de14b49e38561134a03e43c88d30934b158407c89a50372269e23481d31a9d26968a78e5f0986337c69b834185920d024c2c23d12a1251e35f89788f23130c9d581b88f1b1e349e746f183ee5042213c42705e104ae0718ada819b03340958607829e1a1417b412b82562a1a222d4950a4e2242095c12b0a5a251c39393c708e235b216ed3c90f62453c6d68e5f1a15033606682dd155a10fe26a8a8c85bb0b740a78869019a11140dc8a0106fa0bc41ae82f70c9a08f421f86070a5a142cad0889b1016152452a95dc8c0f288c26a8a1e888b033438b443f819a290426a8a3685bb2a1c066c069029e151c06682dd0a5a26141be89a705ee0bc4326835d087e06e47b78a55134a4f1a21fc4cb1ede1bc4a8b8d1085bb0334034814f047a0bdc32682dd09aa181a16ecf6f16910336034814f05ba26141be83a3134e0bdc178864d06b20d6c2858445019a06e410a948d019e10fc26a847116f6301221fc50b182e307c5fd9425072e5612066c4cb18a2301406687fe85bb08f456b84d5159901a63f98069025626144d38727074614b43c889df247e12fc21f8f6f0c524f249e3864d0bfa45bc23481d3088e0b740228ef90c6e2454a4649df83721ef626184cb1b351c9e39384d10f79269e1be893d00d104ae11e812b056e27a2125ca5503710346068824a927b0b2496b4869876e261227fc64d05ed061e0af82d080d3151c11e84ff134e1c1c8f586f5030e01a227fc547047a47ac0349235030f474c2f28f8680d3269c3838547047a47ac0c38069029e1bd44f484ff0a8e07241d1814b028e24f41f6886889ff364c27f8bb509a22f0227fc4c327ce2e12034c23d134e061c0c889df00d21fac4f4854703920e8c0aa91d313ea188427f8bd093eb50c414f49e99572134456040698a8e08f403449df83220ea416481792725269e2a3823d23d6061c4c283c387460f0a034d1eb05e20d441658068930b151c11e81c88deb0b2463486f5084d061e4c281870c6e24f4a4241878a8e08f48f583b1032218dc3ef921326260a7a034c18705e254a403492ae930b151c11e82c918d247ac38486f512e3109c91a43c38ebe0f0a37ac1970de908f679a89711abe06346af816f2332223c8fe823c92e30ebc07a8d5f25fe05bca18945885df19e48008d5f25fe0ee4924908905de51ea4abcd2b1bae3372441c88314ed23961be88e4929b34ec9f38d4e923f115415040b784a6038420680b723c123e631986c7286d234629d8409129922d61c2818a90831d2c420486992e25162222c6870ce62482073c37d1861038e2a38a24817b147c20480e701c602f422280288afb1c242a0930e88f701bc46888f100de04bc61e82ad03822a7a097c8f110d201bc097857d08f60704001447b8382141c4fa84150a8e110c555916f08f6074a2bec8f1025e141c43489f500de4b340e080030afa462c221478f882a1e3c8b788951c462194521486980de23c401281c10006288442ac2ad15a904be03781c1025d1fc626889568f7b135460c412f8f7a23c4097850b00061fc4548483183ea06b23f8c52d20aa1efc8b78830825f23c43de88551206000c29687f10a1604bc29690550f020bd42388d6e90ab01bc3de88f10a461fac001852d0fe2000c9ee852d20aa1efc268916f2792312a3f8ca970fe230ca3f9cd9d09a237023dec0250fe61ef2359c0850d651fce593886912a11ef6593890311f11cb638483c08a1b354c8178c14887f10fc26884cf1ab110fe6be84d51aa90cfe0018a81205e28d217ac37b087d0b763968da3099e35d2114c099005104ae56b84d115a104563f9860480df1ef44788025022a077c69d8b35071e14b40958d810a0e08a46d7870306de0aac61e83830686453c4d0806f035e450c6d8880f0502055491e954510060bfc68042298cf20db41558c3d045236c43ba819f01462cb2095c12b1b5e0aac61e80bf103104ae4e482ab187904563de88f1004a22d419f811507760e0c91f83ed0a19045601288f10f7a22d419f81150a160bd4296838f06da481c15782ab0e6230a45ad87030686022c8a789a10516) (ReplayFast.packedGroup 6 0x13246b642a3901e257a0fac3270b71039e07382dd01ce06ec54b82b91865039e07381bb03ea06f415184d12332237c63642a3837607d407382a3004a237c926916f101e13444ee8a4f071e0aacad58a40854746640fac1bb03e904ae0348bf281cf039c0de82a302560be4295830b181a4f1c2388d1485f30be469b412b854606f407381bb149204ac51d42a3a3320a8c07382dd837a34c2151c0e703760edc0ef82a305ba0c2e15c82b317b90be661c82ab19010b7615180e7037629241558a3a8547039c03482a305ba0ae45f680e51e6a2ff216ec2b918710a8e07381bb00d22a7452b80e51e6a29a2073c0e7099e06f468c41f58986230a073c1bb076e00f40dd83b7098646640ef40e59bae451c4af40cd832a120c2be40698a160b5c03480e5019a00940fa40e583820df40728bb706fa0b5c03488390546091406680e5004a039c16e9287168a0b0c3818379168e0e743178a2085bb0b5c034847b098603340128b2a83eb23cc41c40cd85460b740fa82a3019a0b7616b806908f6130c41c82ab1fd20392095c2ab14f10336151812b05ae0394034847b10720b7426181c106fa0b2494380cd1536239454e42dd85ae01a423d84c306fa0a8c09580e510720b7494382c3038209141cd82f90e060de43f287bf1cbe3eb453642f9819a2ac468642dd819a070454b42a385ae01a423d823d8992306a0fac8c101c904ae16b806908f620e407280e70256130c264823d03ea22cc1558d30847b22d41558d1483eb04ac16b806908f620e407280e709864bb4155864b19bd04ae16b806908f6130c09588b3186504ae16b806908f6130c072812b116a30ca095c0e505ae01a423d92ed095e16341bb40e785ae0394034847b095e20dc27684e50a461d649a786790e0e1bec38081db00fa20042cb861b0afe17d41fb86d881cb0b5c034802501ca0af423d40e585ae01a423d80e701ca20e2073c1c105ae01a423d883909961c7c0668aa681cb039415587c681cb0b5c034871f08f503363f78fac80d301a4976806901ce07d411e82dd0546033459b84c91639033603480e705ba0a8c09580e50a1603340fa823d168a40bc41d84cb06822ce216ec1f5047a2d0c09580e5019a07d411e850b16064fb4407916f112a4b6c507412b81ca033428583b703ea08f456c8ad7107604aa072c0cd00d222cc3f594930e561a141c285210e0e039c1db814f0a8e0392073c869019b07d411e80e701f20332073c0e703ea08f436681b9057b132c5a140e780d21fac0fa823d0a8e2c4407386f10ebd07d603492ed03e908ae449889b229e1df439341fba2de181a0fac06905ae0af418581f5116607ec1b6848b0d8a37042658dae83f7142c1b683910a5a0b5c0a7848b05ee19340fd871309fe17dc44941fb987e132c62841f586160af40fd82d700d2122c16e836d03ea0be4407916f0d0e34346e081851b5d07d618582d700d20b741b683910a5a122c2858c4d0ce6450c0d784ff072214b430381f50456251216ec2bd00d20b740e0814f0a8e1c1c29083850d0a1caca4980e581ca1d9a17cc2b5179a4fb45c540e5876212a425385a509de13ec240953905f218b48fb9483062a186c4b180b7107a03948e2430b85ba07043f482bd83f60b5c03482dd09161fac151830b06da0af41b086c589fe1a1e28483910a5a040c2fbc6070da913fe0a787bb113a13fca994361856a2f3a15ec36d072214b4245850b0ce6450c0d78c4d180625045ad81f522e20af2151d23f029e0b241d48c6902f225e44a182f703221b14343811d010a045c1b081a100520a8c2fb91e086170b5c03482dd03821fac285847f0a5a053c2458c111a9a0de418588931136453c3be8ce5072e1c9e0d68607a29e1c0c0d781d103e90c2ead0883f0c9a1ab469341fb80d20b740e0814f011607ec30380e10fd21ce4185819102aa450c8a7810286171c9c406914f06151ce61c8867306173ccc8a140e1859207dc9c38c69293a00a407082530f8507ee16e808b00d2053c3f5830b032205540fd83912286453c406867302061c9e68693ed1b8119ce8a7880d06da19cc1158c4a8ce731449f68c0683f70b740e080690fd6151c3b4852d0a1630446a6837925b2193434386730e26224c8a781ad292a0e5c675853d03f50b7603492ed05b91c7e2658c4a85bb08f42a3878705b91bd62858bc285bb1b34034814f0a8e1bd416e875f0ed20df437881b9246a132c6858e5f0f7e45bc9e48aa685bb08f42a382dc8deb1b34034823d0a8e312c26581b903921c7c378c6f10dea187238fc6cd047a151c3af80e7134a28d237ac709029e11fc29e86f1238e17f4027842a8de323e496c86870ce61c7a366c60700d1159e2b38b268c974f9c2618d368b1b130c9f38bfc86ef30e42618c4080d3576c11e806912a10aa659584c31669033658881c1144101a606682a900d209f44b0858d0c9633ec1bb8d9e8c97163413e84cf126a0ddc677458d870a1c1c37a925886ef1c14285839106d6073c3d8880d2b3e55d49f8825d027249241618809068a22a43e28de50612450a0e7c50b0ac20e4436681cf03ad0336154852d00d216340668d310382148c54b87391af503361bb850b1a62367c0e083a3152e03349e181450f62508467d458d855201a42c684c3099e1bc432581c11a311bc6285852d27864f1c3d8916f08de))) (q (ReplayFast.packedGroup 6 0x15042338631099212bc16e8cef2b1a223c35c832083eb07d41558c9718f6388c3d8914f113e273443341f582ae284c0eec2ab1909055e26482ab18e503d60cb80f4816f01f41c8852d027e03e4034827d016e0db40fa8bf3128230a411e8c3d03ba313c46a8c03064e257c16881eb101a055c05786c883bb01a45f9827d03ba300c0bc942d16b60cc4aa289cd101907d61c8834b018e0d841bb8389075e33bc46a8d8103ea36b21d7d2c506f10e2626a8389258a0cac46a8d0a8713151c1c4437786da0e44296832705a238140aa8d8116ba362c26a8d5686c3031c13e8377075e0ee40bc942d06c213541ef82b517990ee66c086eb1b610ebe6878cf71a0223bc275437787220c9c0ee8e051b1d031e285852d00d232fc063854908d632da1a5c0690a8e132465b8b3106ee0d2c96283899cde33dc8178d0c86f3355c8178d6e8697132c6c5834b1c460ad43d88bcd229e437ca16437780d2132465b8b3106c3355c6b886eb19dd02de09f80b706a700cc60d84c9078230f2188ca55187902de03e813f062202da1a5c4cb1662342a195c80705bb132c16e41758da235ba05bc033016e0d2c195827d072214b41e08db11b5e0774a6a8d0110d60ad45df40b78e0e0d2c05b8a551ac902de383834b016e0cac285827d09aa11dc1e08db11b5a077433b81751a010d2e19584c9069609f41c8852d1ae235bc0ee94d519de21ac15a8ba68697132426580b708ee142c13e8d711ada077433b817519dd0cae03482551206332a12ac4c9196d05d617c81750d2a0cacab780a32b3a228a03ec0e7068204fc073806915ee2b541a98b27205e388c5a2916f0a42203c15a895f157e2c0c04581f70f864f84a8482a10696095403e844886a700cc1a98a5516690d4e2648b1a827f04fc698813f12710afe8a7889f039f281ca4a400d86da142c1c8852d249a050c3d887750dc6453c0e78331228606bc26182bf00ae00343f341f5866638120eec36d12be073c40641b786da0b140fa4187864e061a09fd5db06a604fc2858361072206dc6bd82b5055638145dc8c7d064e149467d41b78556133c63983910a160d8415582b5249a45bc407895f0a5a211c2a487b1229e450c0aa80f9099e130c0d781b708d213441bb89350c6e0ec40ee8379011604945aa819086f31f7c31b94850d722f321bbc52d108e152423481d30dd634021b0c06917e614b403480c70a9211a465f8cc5205e388c15584c309a2335c8b788f1199633540e988e919b104feaed835306c20ddc09f831106f104fe1a9836106ee03e46cf813f06f30aac63e413f93ca0db428583910a5a09f41bc880d101e453c8b79143035e067409f819e86f30ad44af8bb919f636641ac87c286ef142c20a83910a5a03e492684c3099e1ec48b7914f101e211c1559143035e257c2a481b780ae11cc414800da60606dc006436180d233142678069196d031e1b6850b00d22114423914f22de450c0ce81550272031c3678bf286a7039c4a8434191e62b9a19fcd210286329218ac153032a1e2a0bac17507520fd401441b38e9619dc49483c70b4a12a2073c1bd01cd05ce0c9854507a60ecc0b9867b0d060f1a0b9c1930a3e15f424183b310ee0be443640e781ce52240dd803c81eb147c280840d0ae5039e0de8315036603d40dd80e70326077c29f8173258e171c1f691990682009419f835308e211bc4cb82b9182d0d4e28586950a56152484795cf108e0e744e1916f112a31bc35f939d18250cfe18a80e701ea06ec0ef81930a7e05cc96385c707da0d042859199004a1a540d9835306c21afc549833f107610fa1b0c52b1386299439a88a3115245bc3bf895f11050d4e18a80e701ea06ec0ef81930a7e05cc96385c707da0d0434a81b30a16423c19fc33f14ed06ce0de81b301ea06ec0ef919906a630541598be686a70c540c980e701ea06ec0ef853f02e64b1c2e383ed068246640d993c90f7622741a9850d0566156a1a9c2b91a550d0623f883516f90c5607a81bb01ce064c10a88c28617147c0c9853f02e64b1c4d1870d08161eca0d9c1bb00d2291453081bd061606cc54a430b81ce06ec07a8743153d0b56522846f185d06ce5418e23055645bc528880f1e6a257c539416f8a1601a45228c2f17f205a64cd854881eb03d429481bb00d205a40de816f0366267c23793c717e506ce61482b91a4d05be6c78c4f087a4f1a0b4c1bb00d206f45558a5b147e29f407282ab14da3cd452640f5837a03d40b7816918060ae46724169837605a20b7c1bd01ea06ec53681699e6a00f207ac1bb037a05a407a816f0f8e0ae438f416f89962abc0728a7e81eb05a40dd81bd01ce0bf4034854701e905a607384af00d2151c0128833037a05a43b28d5f032600cc149831481eb03d401e41698326150c1e987070cee0be45a9816f24220d1c1a988af245a1e640b48609087212a40d08fd507de23fa0b7c7070a86064c33b82f916a605bc0c483b9095205a41a58fd5086649bc4104169a45a10c43cc40f58326150c1e981bd075e357c97f816905aa03d43b28389061606cc1ed8293282e0c5624c86fe861712a44bb8701110e0f642ec8ebe81eb4bfc6af80f50812150c28f81930e0e19dc17c84a907720f64a3d8433125506ce1d78193036605bc0b4818d0772190c129871d28b2249c2ec824085f305341ed84a885bb) (q (ReplayFast.packedGroup 6 0x4de0e0801b026e06c6265824f196d04de03a801b01f204dc68c807507360dcc03e83870a5a006c009850b13d60ccc26588132a42202c067854908d23594167822507d606c44b0413786e614b4285895518ce0e444f58333101e0b449bc952122de1ee2054c1fb101d01d6195801b802601f49b4801a80df32b49f68ca08037070400d82d7099201ba00dc4d51a96006c26a8cd500ea324c6e094db080e13246cd80a9142636b203ac01b0a5a1354009850b00fa133c03a8d0b12be0b3c40980a92a5901d61288d9a803713540dd8b428027070409b8d71026e35b42a38767026e01d403e81bb0a16346458d836d043a20ec1c98cef1ade006c0094075838204dc6b881371ada04dc8cb85470ece01f41e084cb049e004e26589c71a3232dc03a80131ade099c6ab43c1826e0cae0dd8b1a826f10c40e0813685c314ac28591d6826f04dc26a807d037614ac019850b1a962d0c1b682e10a920cac4b083c101510b8642289db233e342a09bc1c1026d06ae29081aa826f10c417084d50376352c0198b43026e0cac52a8960826f04dc054842885c30b84218c4d51b850b8603e85470ece099c26a81bb0152142c5a18d4b027e324a054c46b1b15004e330850b09960db429587050666059c9bc86e305a2548440680a9015e04ec02b82e103a2004a214c52b0a1604fc2a489bf193104de478850b027e11ac264824f026d105e5a6916715f9032e1ce8705019510369768576812b02d404a44078a121c0c1c8852d06d254942a48281108e21343f288950efe498416d93f087ef0cc405943b5849a02fc8b64251870e14841da88b7070e09421e3c7090a7a11fc5ae816d02ee03d607a8572875f116c6c740cd8a3e03321cac0bb233504be257812e86f314b4214425b8326096a1b0c6b10f450c464788c56836b09640da424f85ae11ea09ac1350c9102d605a824e83cf01148ac849500c224142d381e707c90a561d8829485ab0e5425a41e58b3207920d2c03b12b9039e23793c5284901f607381b5075e01f40348ad50a5a0b541b0884722de1e3ca1281a485ab06d41888c28834b23245fb416f82b245bc44a81a480fb0c441d795dd036a0ebc03e83c70a422d3c18880e7080e14b40b794a10a1601a42a48845139a0de416a8bee86f3142c2968549108e45bc422889f00d20fdc265837911922fd2203c06915922b3c56d899f14350fde2658c2a86230c440da8c1a86f32914ad68a408623132401983c7036a0c4203ad27100e906d60da852d078e00cc1d783f706f22a249e383b9abba2954195437987ee06d403e83c701ce101c9e487b1229e1f6ca50803306f231cc52a94a307720afc6b84407875e2a241fbc3f7036a0ebc1e3852d205e1c3c4178a91120613240dc43f787ee06d41d784d50a5a20bc55343f7836a14b441783c700fa52841d78aa88497553c05041b5875e0f1c0738033036a2c6c5a2902f0992092c59341b587ee01f40da83c687ef0ebc0738b1b14422d1c238852b278d0f1e1e395da81a3453c1cf889101a2200a1efc46f27890b5654f899f184905be16a816e878f0f1c1d780e7152e2cac29693c708e235721e3c7f101ce01f41d78069099e32dc2618a89077203dc58d89350a5a20ac92643b98ad2216458c43af838201f21c4cb4b10ae2cda1bbc6031a990d86283854908de28fa1a2c4c316550d062f78627080e21ca12ec1f70079077611e8c02836f453c0c0c80d12bd04ae19382d0816f354c69b94db195d01f605b807d019e039c09581b701d62c442968c6b073606bc3df916f03b904ae05b807d01ce01a40958c11162232b46a6852d29b634c40c08a7d278e11c468c41818a3e02f4019816b019a29544a68ce4825702dc03e80cf01ce01a43838b11195a04ac6988a5502af1e1469d412ba49a13443d88d4b229e24bc4488d4e817b11dc05e40b781ce151c0e4807d019e0d040ab80eb0a5a0e440d787bf229e20340c0916f0a16549409588cb249a56ac12e8c33189614848b791450272142caab8677016e129c23e8c29189e105c9e74181a2de388c1558c7a82af14b40678391035e1efc8a7880d0f8a03ac0c080eb072214b406781af229e20343df812b119656ac12e8157189509763988be482af14b40678391035e1efc8b7850b2a4a04ac9269145027211a461980bd0906055a0c0c50b22de555c1c8836d2a8a45141b082ab04ba23c492695ab05b20d14382882d192a31f424f8c9682d705ac0c043618a161c8a1a9d24d165d0d0603e80e701d60d0211ed38f0c4226a20b4c46f02d106de6088b110a5a29f44cb93c680fb039c2a3807d039106ce1c681b683171ec444987f4827f54941449564826f330426a8cb08017142c8a295570272028c005812500fe02140c680290302120c09b835106b2516205bc18b068e06ca004c009245101f605b852d00fa04fc2858c11047a349c711916f108e15241a5c46b1a3108f63c28a131a7507d62648d1f27ce336a0eecc111c46349a0abc6770d59031e27784fb125502de0738b1100fb04fc034807d0a5a142c05b8bf3018e313c0ab8c29047a30f446a8c031836257c235884a82af08f43968c3c818f142c2968353185208f461e89cd13f2306a05bc13f00fa02dc1c881f503ba055c06382ab18f6321470288d5064e31920eec70906960f040ee434b80d2095459884770812) (ReplayFast.packedGroup 6 0x54542fe8d4f001a07d469d400d801a224c4328d4c82df0a74326867b124e1ffc48488930dfe16fc3b541579a62130c69d41418fba1daa097d3e719b9015e02b812380163f3a06cc34b1a4d015e009801b0016048c29680d918d6349c68c8d4f073604bc8a781ad02aa2d7402b40d98026006c00581230a5a142c1cf8c6b1a4e35344dd8d19025e11ac8a789cd0a92173cae78749035a34ec42380d90b6605ba097c50b108a15241a1846b1a39048e03e88cd02ad015e2648d3a801b223c3b5400b8036004c03e854700ae4da4075800b001a02fc1678477024a1d940458085076a221c8ac82a30c26111a006c12f00fa4da40918141126601f400988510a5a06d407c800d233e335c1a18cbe828314b403e8d7b1b3e191c6ce412f80fa18e4091c07d26d209f41b6852d0a1603e4091812f075e28440a08548825f01f405a81b501f2003409783ed0356133c65b41ab872a48fc014412f8986133c6b241238a5a33ec6bd8d5d1b3e276c5e9400b80fa015c075824d016a006c00580bf081211dc28f812516ae00cc0c6818f00fe0214063802900eb0c94138400b80fa004c0759369049a02d4296850b010e4bb4005832b048e228c3df880f0a92450caa28469075e05540e98de5271e073c66586950612188416c8d0129560a5a005c00b1b1a11ac6b74057824601f402b847708120b3c05f801b072214b41e1812b035624d42a0807505ea536c0d780cf055e119c0928631011601fc1f8812f16f101d603e847700260b3c1e180b50a5a142c6ae84c9049e364466286b707da38d401480850722512403a85828357006c03e801300ae048c16783c30256151c39787751bea1d948a287ff0c9a124414e8d5c825723c4a6d8c7c824701f402b8477059e006c24595150bfa284c1c8836d0a5a142c091870310ca3b0c449822b066208c48a78075100606bc045828116cd048e6b784c91b5d015e00d812b0246015c0d5823f1aad06ae23581ab03f63572095c01b00ae048c00992ed04320ebc0d58cbf06da14b46ab84c91b0223645ae8cf702aa04aa0d5c39106da14b42358d6f196e31cc3818fe10355086610c8d5718f632fc6c689b5099220344e68d80843311ac6b78cb718e608644da41fb8986093a0d5c3430f7e203c0d79545050208c44014057824601f405a839106da14b428595250a922114423884d229e45bc44a877f2286555c8a2954500ae04a40518035012206ac18b828107821c0c20387ff0c0e0744401864f0e4a0bfc16341ab802614b42858549108e45bc8a28139108a453c8a1815507224bb41958191011601fc042802902d607ec66b4123802601f41fe821d024606aa133cd9f028633620d5c0f9036a06ac12784c3099235720d5c3af035611ac11fc4cf1af506ae6ae800d196d048e10e812300fa004c1c3922d0c16184433b846907fa068c1d781ab0906120400480950342033c042814d0f1206441338695061e1bf43b6823f27fd0876009807d07fa14b428580f90a920874296850b0a92211c8b791452aae00d4422914f228604a4a9283ef027e24d21f7c9650a4d0f0609c8d9d0286129466b4317908e45bc8a288f1048e050c63f42a396162b8c3484247908e45bc8a28845229e450c44a839106da14b428581370ffe124430341238026233403e400b80fa0934009852d0a1654942a480cf108a211c8a7916f2286555c8a28155014604e40c880850246091c8f0800a848f13dc274893b2aed087603e8013070e48b430a8677108a211c8a7916f228645140aa81390952091c0c840bd8a8202fc23b851f2a2a03345ab860d017a0c5c410863109ba15b41ad93fa803706ec00d8b10810f09341c3826712021484916808711fe0fbc55b401b80fa004c00d80eb26d209342a3821d05460d4e05f82cf08ee1d94092808b00fe02140c6818f110e26748ac8fd104e2139c19242a380fa006c9b481bb124a01f400d81bb086208740759369049a142c2a4884722de555c05182a306a6105c1c987490c4227048e44353908e45bc1e083528547142c03e81bb08621524423916f2aae028c475421d80fa004c00d80eb26d2151c10e80bf059e11dc28f81250eca2d5c045807f010a221c4ce866b02d62ba210ec07d00364da40dd8013043a14acaca88d9119a4bb45838b4d15fa0cac151421d803606ec03e824d0026142c2188549108e45bc19591450272099c5a2401b803606ec4a8401b80fa006c05f95a70376085458d84c91669006e0dd8b110376006c2148b2b29b6087457b4429803606ec009850b06564bb4218880f108e1524294842912be2bda214cb3511b22c0a16dc36d0462032c16cc7b111263f648a2423185b20b6c825401b83762d1403e81bb0462004c1fe850b0862006c2a4852b12de133c590401b908e45bc03e91450272142caab80a316564934252801a846306ec5a2807d0376004c1fe82310a164bb4466801b2b2a10a42a48431964e11ac58d442980fa19dc1b68845108e21348b7877f228a0ef409c82e305b20b9c13382431d3e200a1e0c1bb29b62caa195d07300f9099e1c38677010e12a210ec12f055107ee1b6884d026e1dfc4af83bd06622e3a0d8ccd902eb32b43308ca0826f0dcc4238e6b109901d6449889b229e1df40d7931b117d006e0dd8af6802701f40099369003635b403a801b026e07040d881751a31))))) (q (q (q (ReplayFast.packedGroup 6 0x1484a6f922d0cee09e4305890924662374aee8203035603c458d4281802601f40b884c3152e158479a828084631e140b840ed82e2132c03e80a502d21ef407685210726004c12683870a160ea400585470ece10d439491b50e9219bc31d88dc82d305c4265807d054603b40b440a5801a05c415e84cb0986029426184cb057a004c03e8187058e096c09a82310a4219dc147d2ff094d08c60058d9e830f002c6e140a58a520a3c03e818729be08c405241878016061c69b42bd857a004c79a82c780162d1a15ec52d00fa05c426182bd0463158411842bd801602940768d36851f002c6a88561155d093e1c08f7d00f9091e2049300843b02f41c980130e92188415d94e5157d07ce0058b0915fe48644b541cf85762ee20d5c0132aca4764a9241878a52002c1b481871a1d004e0d581cf002603e410e86af03bd073e009800d149905c600681ce802706ac00982b3002603e43c9807c81e305c419040ed8016151c0f94025933e349a009c0ed002600943878247073a003403e83bb0a56002c2a38a7d0eca039453694d502e21cd416d89ec81db091c006807d0776132c009802514fa2aa455380e514da536407880ed09862a5c33b816b11fe54f448880450951091e00981bd048e002c6a740a5801600340528a82848f0acc0068230835706f400940a580160034aa48d2b0a160f7c45f4013801a004c0d58ae7049e091c1478b450a12147c20a800b168e0e7429588fd00fa0eec15485492b9e029442386a515ee1d0458142a988e22c6a052c37b0a120e7429585490e92573c42386250c461a748b788950bae067c3ff847d014a196c3c6428f848e004c0d58ae7049e21541dd94df05790a061a283ba849f004c0058b4703562c9c12782470026087459a800b168e06ac05e8ae7073a2c9c28395cf0d4a2c0c459899f15ed093e3d38b44848f004c10e82a883572884009c01300d20e0c41c824f035613240da93e7048e0b7494382c919dd091e45687db0f8a229c26187bf099206d49f3839b2692091c034838319f6366c4e484e31b39091e034838319ee35ec46d8d8a836b002c6b841ab8026093c0058aab27ce29b416480690706132c55392870d01004e009813f035606d40e784c318fa091c4698c94848f132c64994df00f906d614081ab8a1604fc3ed87c5114e0a3c9c780d50f121efc009878108e2091c31186250e0a06d403e83bb0d3a06ac38394df077106ae65b8895073610546b783750e26219480681aa848f1f6c3e288a7271e188c31280d50f121efc44a8415036a01f41dd800309861ef434e8cc513ca0b1c6ce8375048d0b1e971856102ad0a3e09f850b00161e042388d70827f073c2648a888027004c09f828e853b17ac3ca428f850231ec4cf88f08503002c64b413f843a04fa123c7130e2a06ae32d887e827f22b46c084c91aad004e5268a91043a2a7c0d5839b027e14b411893e70e06296c53683750742004c1a1413f8a1204fc53e41ab949a06ac5548aa7048e29f4a5089d4848f2a44283813f8462577409f423180162aaa0d5c21d09962a7a095d3ed154d039e536829d19c9038e31b83b124c9002e00580e300d23bb4123400b801a01f4071800b14b6039c2b08eed15ed039e00581ab1959038e006800b004a08c2005c247050206ac005807d077614a40718eed0a160a3c0958173058e039c4c542c780fa06ac00583bb0a5229341c781370de904ae0d5800b00fa0eec14784c31dda2a5c159812a851f01f407183fd0356002c0d1895312250a0612381ab001601f41dd80e3050205cc41142818356002c03e83bb050214a41284281835601f407183fd1a9909462848a7d01ce349a0fdc2b915a9064e4a58aa881c7003403e8231058e038c14782c7046201f40d5828102d208740ef850b01c607ec426877f12be09444ee81931a1509460d5821d03be038c0fd884d0efe257c140825082d308740ef85290a1629fc0b48d28858f06ac10e87bd03bd0a8e699888d00f909461288a6e853b48bc67b4297a45e31ea0c9c24d248e0e1c1d981930f3e2e42147c00305d50a0600684cb039d091e0068230847f2b7c0fa42318356481a10ec00300f9038e10e81ab01c5087610e81ab001601f400181df0aca1c5a10ec1ab12e508661d381d30c661fea0fdc529099610d42a441f5a9ca07dc36141d3849a0dfc8d295a7122d06ae96681aa839f0eec03e41ab801a01f400181b906fe2edc16e41238b7e0c8206cc0ad1815031e48486fe817b11bc5934087952e0bb453640758d6e1bfa02bc3492b31006e72f815f06d20c9c16282d48027453c44f8669035e0a3c9c7400d8382002e009807d0a8e0034126805726d203ac1a9807d001a4da402b800b0036021c6a7807d01b201d469a84cf1a39021e03e800d26d2015c00580d9010e55b4009867900fa003400d824d2ad60b82043c01b0a5a142c005807d001a03642a4884722de4da402b827d01f2282450584cf108e45bc422914f0a1626bc6908ca7117e56a409d80af088901d6126852d0a16152417086bb108d015e03e800d01d609340198057017e147c20484771fa22d5c063812507b601fc0c7818d00ea267202bc07d002600349b480b5049a002c00d852d0a16036404385491a9e211442382e1233e453c4e68347231233a2006c12300fa015c005801b0026537c0198a55017a) (q (ReplayFast.packedGroup 6 0x333c28c848b130214d423f8175195a1d6c3aa8cd719b20dec28b8533073e175c70887bf0f62214c0d64175800611fc667853503ea2bdc28c848b076e0e440378cd506da1d5c3a88cd719b2145c299817483eb000c0df8cce82eb08ac70887b10fe901be10b8003195a333c0ba8cd90e9a335c52d82b917e60aec5bc806f03ea0a8e1598c5880df000c6568391199e32840378185065e203c665952704c633120fac23b03ea4e0c8c6428f85722fca0bac175195a0a2c52d41b1995a336466a8a5b03620a2e15982b918b22fcca73828185762de213fccad14b6144442e423b84760e2c9c389148477539413f81f704ea497c2ce8089047509fe1c581f7046e044604c811126a107c61c9858e803b007420881f084b71dc402586d284ab1b1c96042318b3a497a10ac0030386351a0bdc51d0eae15620b7c70b0e1a068205ec51d017905061d8858a823f000c07c8c8b1a0636e46db8b3b199e536c3e093e71b2a361410a81648197000c0588d428167000c059823d066205ec5ac40b18006070c0398db70006047c0e18073016206ec6d28ccf16762cc468186b90196150473786b50c5618c449386fd2466248c2ed815c8197000c0658cce823f000c0e180731b6e000c0e18ccf0006070c04b80cba9b6365204bc003038601cc6db8003038606eca87800b016201cc59d8da5199e36143b28db906f24f9ca6a8d031ad21cdc0b78621103e310c15580968017000c0e180731b6e000c6dc80030376032ca87836d205e093c08f8b89077a203c8398ad3001630ea08fc0030376543c1b6811f16762f141fb8c8a823f06ec001811f04fa26d40a0880c8197000c6dc8003019608c46d2800301ca340a065c0032a1e093c1288da500065354045852f26ea1a5482e80cb191509460018b3a819714bc1b6828b0eea26d43ff93a7101a0b7c06542318006332457a93e7193d025e29787050a2e040c817914f113e52544488de5271e1a842598805012e0d02117c36d15ee335c28b822b10c902c60018231000602c40e18073199236a4199822e816302c40e181bb000601cc127825104aa000c75d89d284a3000c039824f04a20ccc12d8b3f000614c41c8807306d65514168880d02aa453c73380cf285a0ad45e4425b80060ccc8ba889d0efe551459d4255967e0c4c6834251800601cc12882ab191d09460018f2f13a5093e0018cce8163000c0588231838636d2117d175113a1dfcaa281bb166502c600182030162070c6db40b1842e02c40e181bb00060ccc8ba889d0efe55145698b4113a64da4797421daa4e02a210bc0030386333a054c3910a2e0db4aa282d101522032058c0030406070c0588db500060e4c90289d31b5102c60018393199225f46688cd30d2e14bc9a48b6f1146229c8b787c501620dec28b839310621e22101c003038601ca032c065103507ce1d88637122a4f320e9c1d315e2194c57d41d38caa2dfa0dac1b51c2643a43739128836b193436f8e130dda43aa0d5d42d0079061e0938d4a82e310cc98c416989e2490a0b1c00314b229ec1998aa282af205c6f2413f92322d2209bc00302c504d60018f0c825f000c5f141278572312a085c5370a01002e0018c0116b2002c62440f180063a62076c0031a8502f63ab84fc814b000c0934069800626aa012c0031541004e0018c912b5a3232006c0031915002e19488ba800700940348013014a0e0c07680030726002c8c488a310e2085a005c0ed00060e4c0b8850b017a002c6eb86a51146042cae7400b81da02f40128069002600340528825045e002c2a38d0d06e233dc21080e6817b000c28580ed004a01a4009824d02e202f46eb88a322de555c051916c817b00940b884cb00d2004c00680a5104a29c41778a6e80070094034800d000605c4009822f0016151c05e870f0eca132c0ab854d1a9502f60128069002608bc6a680bd0a1603b401280690026029441281710a5208bc005854706e2265c2a48845108e227c8b78dd712ae50a409c84cb04fe339a05ec02500d2004c006822f14f90296012800d00d2004c117920680fb1c1c0314025804a09540b84025801a0294009807d02e213240768025017a06f40788bbd163503c65a280130746142c9f382bf229a1ec46868203117e028c0e940bd814a03b409f80bd0a1605c42648529002608c41c980e50ac204dc2a482a91e6a33ba05ec171002635340728561168a3cd4686402581da142c0b8852900fa029400980f1025e00941bf8bbd231206f442380bd0a910096076812f133e142c0b8807d00260094072856119ee3cd410e412f814a03b4078807d002604bc5de81bd144104be05280ed01e205c429480130a8e09448c3813481e32aa44cf8d8c81db05c426481b4814b0034052838100260e8ca6680f102e2132c052801300fa000c00581870a1603b430a91a5037a028c45f87b1113e0afc1c440ed814a05c4265807d0026061c12683a3037a03b2078c17109960294009807d049a0e8ca7881bd030e093c076c43505c2288c4cf8b28814b003407680a501e201f40b884cb098603940978cfb29be04d44cf8cf6826b0394536412f81ca342a078c169014a03b4009807d02e2000c0ab85210cee537c078825b026a0a3a078c0f1133e04bc0f940f194c64f9c50e40ed801a142c00983a9014a01f40b88387049a132407682310502) (ReplayFast.packedGroup 6 0xc005838300fe01cc1b680a9113622743be877f077a02bc09c923526d2171421040afa74e062a054c00b015e02fc05780a901760db4005838300fe01cc1d983b5073a145406b93ec815f02a405d801326d2002c0e080b500e60b0c1a882cb16ea1acc34a80af076a0f041ce93ed065e20343fb933f2a4607a41a040a981760db40dd800b070601fc05a8073059202fc1d983b505b602a428a80d785e222ac40740bf87061ffc32682f2817707040058073042a0dec28b80bb11361df40cf819d014604e425240bb838201cc10a80af80161ffc432864d0bfa1f5204ac07322b60852009c00b07060b5c0dd81c1016a01cc04a801306d60de410a82d906a6145c1bd8533015e0e8496e86991146229c3c4916f112a1f149938790815f0e7c1648ddf11461efc6f29349292a1a541c48155064248fc03684f48027025400581bb00fe02d4039836d00260fbc16d83b3058e0ed428a8661073a02a4406880f229e227c8cf916f11220f040cf856f01ae02bc17d40a985920e0c03993f1066e02fc1a040138376002c04a836d08660e0c05a801306e20b54054837f0592377c451880f26920ef41ca8337247e0d0c359823701d22062009c00b012a0e0c05a80bb00260af415f80a907360b24157832b017f022c11b81fd084d02a69f6915b101d004e04a81bb001602ec28b8433038201cc3b1838305ae02d4299801306b20b2405f842106324de437180a90c9a124c051848b200227c486e40bf816a0b2c35982c91329004e6ef88a30f7e4e3c448828900260bfc91f83ed09e902ee005838301d603bc3fc84210242018a04ac073077205d40dd8433059e094403f851706da002c0e080b1027202543ba819f0167028c252409580160e0c0e0807f016204e40d890890a2e0b5c07c80950bfa003421680eb10a22ba204ac5330e060db4a458665112608ac01a914f03a204f2005c1c10016032c03983b901da00341c7806f13a60b74a6d82eb11b2238c170400b838201cc9b480eb037601fc12c825107720bbc076806f059e0e7c1bd800b29aa536c05982eb139a0604170404d81760132042c199213d01fe05a8095010a1acc05f82d300fe242c0c7939a80ff025405f807f0af60fc205fc147016a02543598085017e15c409294ed07ce052424189fb1d39049604a807f08ee0fac9378117034d025604a81c1019604941f58147939e5702092c09508ee02fc0e080cb0a76569c03985750af60f4c092861f0ed210f42ee912b223e3ecc20182a8824b025423b80bf0382049407580cb0e16569c2428247016a1ac44e8817912161eaca4e815c812b02fc23b84a5016a052c0a386b3012a04920d8c2cd213502c606e851700e64e9c8258fc522de19342fe8431101e1f54058806f29b61a2c4af82eb05ba2364170418b8ade0eca0bac1c101d9037603983b881871bbc20b4079892201e48f283a680030c1c31e80c30d560004445925d0cd901be03781f515ed01be127829d195a06c40c5806f199633543a88cd927ce328406e8cc5042e296c13f82b305724e3c62c8bf30c42539414040dd82ea06c2008c47f0a3a1c1c29a89ef0022089c28085f301ba207449b85c326fd06c610b8a5b053a32b4151829d045e085c0d8869319b106c639781b0845f093c10b8a5b053a32b411787bf22de48bc222422f849e0a3c665829d195a111c5f9844919b20fac05e8cd7051608bc6624449853a32b410b8a5b051e332c1c8824f13961f8c4218c58888f085c52d829d057232b2147c21714b60a746568391088e336422494f71cce397c0678ca1051e31641c5828088930a74656821714b61efc8b7922f197e243412744478a62085c52d829d195a093c29c84470f7e45bc9178cbf0892146c2ac44498f7e45bc9178cbf08ea093a223c21714b641544b64445921a32fa001c0031e5d0cd6001833482bb000c0ae4073800601ca21fc003158d05460018150887b000c3e9443980061a6a21ac0032a0910ce001950e8863000c2ea44298006530a210c0031e81105e0018bda880f000c8dc43f7800646fa1f7c00314050f7e0018a6a8787000c52543c18006323a1ddc00313f90ee60018db6876b000c6dd43b3800636221d7c00314f50e9e00184d88743000c671439d8006341a1cdc0031a110e560018b328713000c69c4381800636921bfc00316010de60018b0e86e3000c59e436b800626e21a9c0031a890d2e0018a3c868b000c621434380062af21a0c00317910cae0018bca8653000c5e24325800628b218bc00315450c3e0018aa485ff000c64142f580063232177c0031b090bae0018d9485c3000c68142dd800636d216dc003167d0b660018d4885ab000c5a042cf800636e2163c0031b7d0afe0018dbc857b000c64842a9800635a214ec003038a333a032c06522a50a2e1cf853304c6228c3df8de5035a1a544d6418b8006333c29a8cad00de33543ab875119ae33641178cc50a3211fc708818a845f145c1b68981042e296c46b82b310ba4e3c2d9828b194243dc34f87ff10ca196414e4175842e000c2458ccf1302296c0fa8af702ea059429882a9195a01bc1c8836d19aa1d5c3a88cd7045e336428b88d704562174350869d0ffe198c9c742a9800614c466789810eb61d543ae8cd719b233541bd8517073e1a5c9a487891146229c8b787c5106105d600181f515ee))) (q (ReplayFast.packedGroup 6 0x21e0a480871a4d05260e282ee82830bbc48e88a11b1a19349ac8c29057204aa043c2ef09be3634043800b05720acc6148c7b070606fc3fc8b26818f349c0a480c68257070c00540c7828201bc0638b2702562cc46c0414185de0e341b6867f10f236040a0909482930c9c976806e828f0ae46144141a29e0bbc72f809082570bbc0e1800b077e36341458d8f1396262a063c1bf05dd00466938cf71b16031c037838d05de274c00883f71b1e2db40484011871a274c6c682ef037e2c9c33083131b1e00446c040c799ee349c6c5832f071a0bbc04380c7037e1cac5938d8d06320614326887903bd031e6c5808705de0244693836d065e4e0440782ef0cc206146c781df04c60fda048c1bf164d021e0e182ee80ef070c26382ea801f0e4c85a400b801628840df8024801700940e2800b004a29f41b4800f155614cc03b8aa70666481416881d902b62a7c0aa8695140a2a5a03bc025028e2aa43ab81471552003c555870514fa0e44005802500ee29b419388bb153e0efc54b88a10c9a021c9ac8a3e810f0c9c16287b480ef051c554800f155629f40058087152e01dc480841306920d1c51f8a9108860ad418f87b1145e29348a784ad1bb5021e0128147155214740078aab001649343d8914f292a22440aa80cf003606ac3c1401b89fa09e42bc86bd0246031a007c00b004a1c2429c800f153e006c553875113961adc1528355007a021c55494db152e146496391e90505021e0128751054a0d1c1a8851d06c2058c8da401b801e2a7c53e8391001600944e98aa90e9a1ebc0088086801f009453e83910016003c55389d306660c4c2638aa914da2a5c3a688f5147e00f42898e051521003e01285390016136c3a88a6d1326546434a8a970e8a05041a38a4d00ee006c3818aa88017003c0058aab073e14cc0a48aa700de0094467866106da29b40958a2f066e55140ec82d1101a1a5434b8155229e227c54f8891140a2a5c28893790dc625e401a809105f62932095c15d147e01bc0058aab02922a9c3308a6d059204ac554836d028a38cc81c8a4d0d0a04e43ba92fd152d05760058aab02922a9c3308a6d00de0ad4517814505562932005c025038a29f4005802500de07140ae8149154e14743a6838513ce46d43428671152e131c54f803d02c700943a6817d11b90576007802500de0574005c00b1551057628e85d2829301bc01284df02562aa20a3c00b14f9045608a8284827b4c9414286b70dfe1bec2cf84dc8257002c007ca7d038a0092005c00b07220edc007870f004a536c4e98a97154e04f45558539270a29b44af8b31101e098c0dc400b8a2e0dec037814700de0e441db800f0e1e00943df880f0292551454b800b035a06bc0aa80cf02562aac0ae889709b62a9c19b9371145e04e481c81aa82571efc1c8870f001e203c00581ad02aa228c1db813f04921cd40958a4d0d2a4a9c536415d82aa00943d78a6d0fc604aa005c3b70a6614c455581b90f5e1a4c536803d001604aa0a4c06f001e1c3c0a485330a622aac0dc87af14da4bb409541498722122c037851706f6049611587ff0c9a4b62007c51706f600940078aab0ea21d545538a7d0d1601bc0a487bf101e0a9caa28a6d066e0b245178e39153e14c414a803d024a40e40a78a96829300940078aab0ea22a9c28b875514fa1a2c037837b028f45bc44a86d70e2a09a48ad8a3e801f1c3c012800f0eba04fe09e8a9729b601bc53e813f147e1e0c01e825f028a29b209fc383027e275c3fc880d1342293209fc39f0a66456c45187bf04921cd4a4a8a4d06122144536413d94fa145c012828b153e4f9c53692ed00de04f43d8880d112656a47ec9544827b2684a318a4c801f1cbc554851706f600943b08aa7001e2a5c1458a9f0fda2e1c9f3864d053a32e4536400f86f6536c994806f1126225444f800f26ba29b2092d4db00de00943a88755154e29f49b883912a4e04e4197903914d9048609080ed07721d6416e41218242352c3ab8d4c82431d743ad8dc081e3071469340eb9512035e63982b31a3102fe8e7827481770d1405d81bf15a902ee05d8c11187a0d140e18a3f01ae02fc60140e9819e05549d4831b069213844b140d786da0d1472f87bf22de16bc61493e713c2313a05fca3f18220e441a284db189e02fc62684df0eae01bc15d8b5b01ae1efc8b7924d119230cc2098c2881af14c473394f7035a033ca528be0817f28fc6088517056621745f0823d05762d6a05dc1c5068902d6af18c36816711d428d88c70d1902c6ac5926e815f15c4a3440a98a36470204ac1d3027d00de01b835f069a013c2fe8a2a80ff0d74178406980d20294012406981da01a403f8163066a04bc15980a9047e03c2034c42900d210a405780b1085101fe04a842900fe02c6052831680ff01fc04a8429015f0cbc05283de812b025421c816281530bd41998310812b029403f8317066e0c9416487ad03920eac42491a903fe0f0c155834b070638cc8a892350c9a23ec09c904b061d01fe21c83ae809b19f42f486fa80174c9410282a500ea13741a894028007002c0dd81c100fe000c05481392072013404a8251015e02c41c040af815e0bba058ce5f05c102be3df916f01662c1204ac37907420e2404a8b9e809b02d491f86b3081a0644026890a815303b40588250800706ec00993690176) (q (ReplayFast.packedGroup 6 0xca404585630126003600682ab00e5024e06e802105c203bc1a28103229e397c1c08ee9264a18b203bc03501da008417080dd036601ca01ac0cb00264b341dc851706f61c0c01082e1026e1d4c16e80a500de0b148ba889b113a1df40de8251072e4f0c36b8809068a028c12192fa8027008417082cf00260e0401a800b1bae22a43bf807700420b8407680a512be01ba03bc2cf00260e040de802105c24f9c12840358382000c1678013070214bc01082e10d4a03b49ba80dd113e040c1a24013859e004c01a80dd01da06ec128802105c2097c039c003068900d60e080138026003401082e1059e0e640058137006a01cc128853300ee03b40d787890f7e1a648b78121177a39541a2407780420b840528e65036e01ba039c02105c20b3c1cc81bd01da10e4052806f064e257c430880f012645bc185924d05d500d6005813700260034167802105c200d412880fd014a01bc0e483b707460dcc75894210d460482009c0770026002c06a811e802701cc0e08012823f00d4128407780ee03b400980730566002a009c035059e0ee421f800b00260d1412280ed06de094401082e103ae040a03bc0770869032e0e0800a80ef0b3c01a83b700ee070400580a500160ee401a825104fa0b3c010806f29b61f0408f82eb06c6003a03bc25100420b843878073001604dc9fc81208043049403b81c901ba01dc128812501da0e44010806f29b6274c06582eb11b20b72092c1c1001604dc03b8251004201bc09282dd028203540a382cf29ee1e243df86950d2e45bc0b2924d1d6e0baa0a3c00b0282049416e813700ee0944010806f0e9e0ee48ba94db11260bac8a788d51f5a0e020a0c12505ba04dc010806f001a0504167874f077245d432a889b1ede1df41a288c90dae003c051821882830034092807704a20084037872f28c64e8c0a887b10652232400782b7068a04fe126941e824b04dc1db807704a2008403783bb0db61d4c09082cf0a2e04940069463177a1ec49e18344824b53dc06a82ad0f821efc99b88950c46189443287ff0b221e84328854a80ef3cd40dd800b001a06f415980ec8043029400581c101da0b240108251072204fc0928077059e14cca4a88911bca1cdc0aa8695254e0a240064021814a0082092c0a500160374451889f024904fe052800b027e037203bc0a50016070407680dd059206eca1a825107020e4403b923d02aa397409fc7bf229e04966ef810307060d1203bc0a50016037428b81bb04a250d41c08531038203b41c8836f05ae0b7403b848b024904ee01a81c882572afc5e88bb902ae2f3a08ac6550cae3672085c51b0812042a055c25901562a12074c0e9129d03c62da850481b302ac06c40e99172012cadd40d18a3222c2000c5b70001025e0ff8b9081234d444fb40878c1e264201ac1bf037a4664010813501d900963b8842f07c500860df81bb0049006e86c90e108363f9a001c1c3000500469b083e322b216aa007c2ef0292070c005809700de349c0088d81001e006c0438cf680370bbc00580111b02003c693809105de025c037838d09be363428b836d1cbe14c40af87bf2b7245bc44a813927861b5c61480a305ee5384969400f9a4e362c0078d8f003603a4177809700de06fc1d68b2700420e44298821d1b19006e0078d8f05de025c037832f066e33dc5d883ad00420ae41598c29047631ea007c09700de0db42978697001e0cbc19b82b9056633dc5d88c2918f601f411d401180160bbc693801b1b1600446c78091012e01bc1b686610a6633dc1598179059231ec9538ddb0d2a2ec419b800e8023362c177809700de349ca1a8cf700220e341978d7b2a4e36341c289e71315006e177800b012e01bc992801b1b1e1d4408a401b85de025c037801b006a33dc26f8d8d0a2e0db415c8c29037e2c9ca4890f70f62213c389409785ae024c07882ee812701bc17781c305de002c0688d81025606fc59383910276362c00d83311762024c6bd924d0f62453c7d68e6718f6033c1c581468127262c1778093012d04ee0688d8105de06fc5938391001648144e982b31b1e363455d8c7a825703446c083b719ee0c9c00d8d8b01d300442638d7a81a303446c582ef00160ae415982bb185231ec5d880e91b1e0ec40df843b164e36341c889d281d3362c1db82ef02ce2034407889f22de49346bd8011037e08f459340d180360c9c01a8cf6818f07dc1d4949501d2224204bc2b9003630a4198823b1761021e15982b918f62144614403585de136c6c781bf164e00d403784df0292251c6c68d2718f6070c159813e806b05e417785350d7e4b1c6bd8b83037e2c9c26d8d8f249a1ec48a7889101e20bbc0df8b2706622ec40fb8c7b01aa04aa00dc2ef010e01bc01a8d8d0a3a1d5c0a48d27012e0efc0e18d7b0016050467b81790572006a04bc0c7012e33da063c2ef1b0205240df8b27010e01bc06395191af5025e0a48d27010e01bc17780351b1a06fc59381c300161d5c28e84db1b1e025c6bd924d0f62453ca4a82b902aa006e00d8c28812f0bbc049c7571202051a01ac2ef038a021c03782ef1a4e00d426d8cf7018e05046bd40359a4e363c043806f07260dd41de880f112a387c6bd880d229e1c0c4ec82ef0a2e07c437183191d86098c01a813b05be360404b87e5037e14bc005809304c217b4593905501a1) (ReplayFast.packedGroup 6 0x37a46f59485018a146c48680ef23a61d847bd86db039e2d7c08f8af31c3216c422088151f3a216c2c441cf9c3612ac8e040c5849a14dc43e80c528b2046c08f834702f6021472140c590fa012498c80c503820274068410d8166073c086812f03a201dc0ae90151c3640620e7c0b3025e073c7a881d1a3a6247a0e7c15702b63d3c70d8f52839356ecaaf88a4838f07dc2f193e0838314dc9379050825f03e4586812e8227044c15d82b7182106fe8c884ab04e906f60e78d308377123418685b70c7a256444291b324f21de410383d6836f14d48f940eb808a0f9401c857101d506ce8ad88a2836345dc2c041afa87e1a9a0d6c04500d106ae02283e3034f146477b419d82ae441a097cb9b025e002a0c5c66702b6055c860820d212d01de1fd8076830b0fe403b407180e201da0c0c46d00ed05d6269807682e70f3c03b416d880201da0b1c4cd00ed057e262807682bb101403b415b87fe01da000c20f000102fe98c80be81e3005c0f9405980b203c203fc34f00fd04f6081957281ef137c006404b80960f941f384970b81034e0ef8425037101d600681c3001a272c07b803d07fa003403a82850ea2119422a80d3001501d6006823306aa1d4409e853d0d6e164c03a860509ce13dc23f891a82af0fcc03b413d801a1d4409e415182ca077c9cb81b880d711fc03592c702da03d20a4c6b1136d051e2dd85de821706540854145a43e050e28d800c826714640064131826604c20a0c10b001904de6e7800c826b14dc006412f85760ac46354125972a050c5b8411f840201da08dc0770bca080208ac41d1a7d040e28e800c81d7018422780d107e1039600d8fe308323f9206ac3cd00ef01dc68c80b3838a0032052c40908ea14dc31b87df08ce03cc629407780ee03841db80ea80ef038403b82b9001501de60d80ed1636003403b83b1087602cc07c83b7072203940ef80d5014a20348a78e5f19de136c6b68d6f13a632da06ac38301aa1efc8c48d6e81ab00cc72f80d481cb00341d8843b0066272c6b680e50236203c08a916f04c648bc081411b80664fb406a4115801a0ec421d80e5139635b4019880f22de225491781030eee3572081c53904aa0ec421d824d1ab6146c31b87df1b9e1b045b088d081cb00344e58d6d014a203c8b7889501ca4cec3ff85f0814b029403740e5801a272c6b68391076e2a2c6778a2727da218440782631206356a03bc0771ae102ce03b800d0166070c54740d580c633ba052c00d12be27ac05240b380164da460d40a59ada136c677407781260ae460d80771ade029407083b700de0e0c075833d1031029604980e1016603b40528cef16360acc63994e722f22e9a052d4db00ee0034072895f014a203a059c077016603b458f40b380ee024c1598c77016633bca7382bb175502ce03b80e1001a0edc1938b3112be056c0ef880d12623582049c0e1001501de00680e1076e03b405980931aae2c6c06a8d5d001a038403b40b381da02cc6b680e1001a2a2458d8661056633bc6398301101a0aec0b38ba7028a01ba059c76f001902c623a80b3240602c46e740ef88121c1c3d28615070e480c8e080c124120042076c1bf001903860e1800c81bb1bec48d86fe81ab003420a872f1ada0354677869927ce37940ef88a70f8a52540aa8a0507d2171ca5c80e881ab35b400680e101da203406e80d502ce346206ac0ed0f62035451b8a5314ea40e409c856e81ab03543c486950d2e077c0bc8a0481bb31cc6b6800d01c203b43d8803301de03749178ca300c6302206ec2fd146e037452940ef9ada0034076880d01de059c53a40ef801a35b407687b1119103b6299839f229e227ca4a87352b5a055434a8a0503bd038600694e9101e1efc4518d6d01da52540aa8533073e56b439a86950d32281467781c71a2e27ac15582b5196a31c40708ba481db53a43df949502aa228c299839f1ada56b439a938f0d2a1a643108a0519de2a7c82a8c71056e25fc5d240dd99de00cc03140a59aca35741318d6e80ef024c6b688e10a221984677870700ee1ec4aab80a50306128406b8a5322c6291a06bc0ad001d01de6b6866119de2684a318077148d024e39781bf03862c6c049800a81973974a548e66818f139caef40ab8a6a22f2039c3e1239e01ca052c0ab0235024e0078d7101f248bc3d8914f29ee0aec6398ba70eae14741db80c719de397c0ef917d07d602f203bc3b701ad01ce33a859480d30f943e583e280bb45642d385ad2412102c1f2403583ee527448a4021a49a462c287401380de04546e0865d1b350036009802105c200d4076838d001a03e402e812f00d21c3c430800f00e60ae42034073806a003407c801300ba04bc05280ed00d201bc01082e1071a218400782dd05da0bac09a82bb0572398c19483451c1a16143d2405d814a017412881370e960ee401082e101da0e3403782c5064e226443082eb02e6003a02ec1370e960ee407c802105c203b41c680a500de0b14193889900ba218417581df078e003a006c00b0376037428b807700de00d4076836f00420b841c68073001a0b741538ec326f2203c134915b06890036039803504a201dc03780dd01da00340498329056a0d141c187f88127004c006825100ee01bc04585630125003601a800d01d901ce01a825100ee01bc076801300420b84197832d05ba)))) (q (q (ReplayFast.packedGroup 6 0x714070890d0ab20f8c012810f031e04ec09e418ba22e0614880413d921a14ec2ac83e30a3a030e30f813d07ba000c8739045220a030c88c413da256056c88f413b8a7605e426086bf0201043e087811e8257003429d817909821afc1f680430aaa00cc12387b307c61044014817f031e040408a4043801a05ac1f68033008600a40cb841101a1010e006851902f211fc0a68043032103e607c81bc824717940008122810b02140ae80772211048e08081230bb9047606d80a082031794000918e81f305b40ab8f9680bb047c02e80e581ca3c140ae8de881cb05b40ad8dec816b021c09e40a981aa444201fc5e50002217a001c181001d000605a80a9000616842ce859f041600048869135216200fc97487c90fa2205495e80e508ae4082072c20b08aa44c402c90cf046a08247d740018152176c00180b50b3a167c2d0820b08ae11540008235111e03947cc9099202e443c080803105121182072c00d08ea22e400780d51b361bb40e34001841608dc150828d205a12bc07c8001210a4354172826503a22f82000c11d000216d402c80e503de0a4c1839026800344ec8599023000207b489e8305052641d208ec7d70fb2478c437855f037e42ca07cd0c3202e443c0df887500b103962da80592586400a05ac0a9000616842ce90dd21e6424c105855f0f9247b405a823500ee3e3a05ad0bd037e115487a40a9800604ac87385db0b3e04ac001800d0b42441488f95e1091a1bb46cd407b85ee004a001c00d0aae000a02ad1e92b19000e09d800d0b3e16740c5812b0b42176c10580a1015203e4001805503a603940de92e90fa24af403d8237111e099445c81cf016901ee87f807b1f390156045800a8007176c2cf859d0b4204ac09d800d01f2002c001811d0bcd000e001859f0b4204ac0de80550bb6167409d800d01f2062c3ea83dc80ab09642c3859f0b3a1684095813b001a02a405085711172579425481d9205a56340e9854108ce1cec447902d037642fc8818f910b6e0c1c02a41bb911e40b40e5803f00ee075c3738f9d1f3e3dec0dd8f6283b312742f341d78a82119c816873b1f4107463ea806e81f307443aa80f90152062c0eb88b90a3212a406984a302c6053432f896683af003c0eb80d522021f5400941d7801e34c46cd836d056648bc63e916f0476203c1538cfa83a303e4054818b03a2003c06480ad1fe23fcc7f6848d11cd074645c84a9031e223c11b413b825616842ce859f0bb6082c00681d103ae01bc09e876106fa0bcc16483e90aae003405080a921c6435c872800f01aa05cc36f813a83af003409585a10b3e075c2ab80a121c6063c1e841d7801a155c0e9d0d700ee3e120dec1bd22010746006859d0b3e176c0e8806f027a317a0e8c59f0b4204ac006855701420b9417191012082063c0de41cf989a194c62541c79f6601dc88841c38aae00320dfc5eb050e16d43134107820e002a0dec0771f3d062e3a691b0827718f40f2412b825604c60078181012500063708000825716742d08469024b02a400641158aae047a089c1970051039605095a5007e3e4200dc01b022a0392087c10f242a0412087c51902750416082910502da3e62082c15700ee3e8a012c00d0386003428c84e702f2139426081030aa6146c0128105023e0d9435f81c505920bcc08d81c7070600f2082c00d038a146c164818f05e20e0c064923f020a0436044810b8226002a082c061005203bea3d803c81c73ddc40c40c58e364f0a038c535229e09b4448405f92f62c42023d1d3008e01c4059811300be041c23280c5025d03768ee800c80bf02cc0978113049a01c4023800d01da270407c8113025e017c062824d15ba4cf474a83870706033c857845f2732038c0228275037e46dc9b9818b0952037437e8695025601ba02fc24d2666017c13a8271011a0e1c02291dd0331031612689c1053d02167d481851f3101c6059812f08ae0742023c00d016603b407c80a3018a033c082831d019249fc43e8eab008e48e407180ef08d201c406e8553010a019408581de810b03e407680c5001a02cc08280ef037a033c75580c910fa48e407180a308d201c406e810d04de49fc02380490aae02149ab864d01ee01bc08788a11715043e5c9812501aa40f206ec0dd156a2e045d093f9173903765e88b8b157e19845e64085801a03bc2ab80b301f20414064810d04de03b405180c5019e11a4755887d2472038c038845908a249fc0238537063a0264042810b033200cc0ef8ec90a0212141a880dd0976024206ec2f101ba51540da8bcc821b03b405980a3018a033c077846901f200340828eab019221f491c80e300e211642288537063a4b448a4827309ae0e1c75c8b65021615c42e481df0aae154c06880dd10221b945e640ef818a03e407681051d56032493f804901de047c5b2810d08ca135a086c00d01f203b406280b3020a14dc07780c91d5649fc024804710fa48e4071811f16ca04342ac851d0109043608f800d0a6e043408d817b0109043608f80ed04e6135c1a3887b095206f41088bd1229a2afa082c0b3020a0304089410581f203140068067020901c615d80711622043c6a7410b97a22e2c9f38abe820b03bc04c8029006604c408540ef808242ba062c0f9018a010495840c5816604bc0e880b3001a0434089812f26d614dc082810101f2) (q (ReplayFast.packedGroup 6 0x47c0c7807b0315013e0cc80bc809b013403e80ed00ca013c00480e1090a0fac25b80bd139e06d451182b915ad01f6204814301c2060c1f68033006e1402026c07d00ca01c48e780ed009a0024100818b012a06f45a3409585ee025203ec06500e200240c791cf040901c6099847f22650196004818300ca01c4099847f03a61c6430e910b198e0e0c0a7835b05e101c627981e3020604ba032c5a30012060c0a181b108121c64481952b23761a2424292430b2602f4072404f809a002407680b301c217f450e8b13162e06f458a86290cca21940138acb0146226c584860d0c2603743be8903103a285c1c1804f256e568a027c0dd257206d2026c0ed01662c44397800901da02cc07085fd03060134387836f0ec204bc0d885030c3a522c44d889d0efa1dfc005805f125a08ec5a182a701cd0136070800b072600240768b45009a2d0c43081fb125a0cbc1998b0300fa01ba026c0ed001e18540fd4021913e4e3c31080708013024c03a80ed0bfa082405b802103f62d1c1c980e31d8601bc19380091605008610480930bfa03f405b8093057208242fe804f00ea313c010812b1f8a038c09c806504cd008604980b7057201d462782b3192e093410480e10bfa060c0e9812f1b3e050c01080d700de24fc992916d009a19344909465038d03f6332886501fa256a05bc209012601d40c1817b01da02cc2fe820d016e1874588862903e2305205bc0750bfa07d448180b703e22c4205bc0e3016d07d66958b0903ea3f14071833e841b024c10485fd004d08260c1817b01663534049818302f603840c982bb05722f3c626824d030605ec0768b4500ea371404994e71a1a0824126836d0f6220342d7895f001e01bc3068613247e45b44ba83cb13e508268a7889f1c22489444883a509ee033c14c8466833b11fc0fe418b8316056c0ce4207808e002a102c11f040316f405e41ff9afa009c6d041db8192026c8a440578b3e076c37d400d80ae0032021c043001906b60d6800c81d703ac00641a7834e00320d5c1ab001907f68ca800c836f06dc00641c183820032038c071001906be0d7800c8393072400640a5814a0032058c0b10019034e069800c818f031c006406980d20032074c0e900190346068800c80e701cc00641f7a6c600320bdc17b001907d6145800c83e7096c00641f1883e00320f7cabb001907b6320800c83d31b4c00641e587aa00320ecc9ef0019075e4c4800c83ab26f400641d3850600320e7c4db0019071e13d800c838b0c0c00641bf860200320ded0db001906eeadd800c83632434006419b8d1a00320cad28b0019060e29a800c82ff1d34006417988f200320b4c4750019052e3ab800c827b1d44006412f8ab20032095c5550019048e2a9800c823b1544006411b8a9e003208ac2030331043e8359043023a4472086c35723b503e622a8a66817f16744a440bd8bca00042ee40aba3fa005480340578d1a15f423a840923ba1b4c4319409014a4a640d883c880870e1c9ab91b511ba18fc4db402b82f2003400480110246071423a80e100560ea4021824d23b5010e029810b28f62202015c00d0012154c23a80e11bee05e42e581c50a7600f40c1802b070e4d5c8da88dd0c7e05a2015c0e1001a0714015812f001500ae0068011038a038401e899902f2003400480110246010c23a80bf01c237dc042818f02fe060c01985530106535c81c80290c3e10443d986e480230034004855308ea03846fb81790b96010c0e2853b17061afc71a814929a20fb422a844f09821bec27d859f034217849d4823503220044014815300b603dc2fe861d01c6064c6a64025927e3532008c14b123602f401e400982f20024a5e80ab001a14ec0bc80110d7e015c00485f916e6052402191dd004a241c01540ab82f2004435f80570012005400b897080571bf4a2a8274804b05e40068009002217e48ee86bf01562dcc36d802b0086038417e810d0322047c0a586f70c3a009407c801b0186551c0508223203d04360068009038a038408640c38006002a012c61d0016261c001824a802300240bc800d0b96010c0e280e100220224022804123ba00940618761021609d44f184f303a9030e0bc86cb14ba1f7c3ee402580120044022800d008247740c7804301c214ec0bc85590a3a009409180c2820f118c04fc049020d025e7d3815b1f3d00460bc8123001205e42fc811e80130fb4006810f018e05e400482c900221afc3cd8057246a568c0c781150dee55aa008d435001a031c0e2817902461d84008838512790046164800d018e05e408a84b700ae568a004c00d021e031c02181c501c204ac3ab8009011a046c0088387021500260bc800d021e04ac2438029090a071407080090132027c09e838704ee025c5614009801a031c3a6875709ee010c29d817908ce12dc9d4832100ae0024a19868f131104f601e8915285904ae08784e7008613e427b853b062a00342438485038a03840bc812b17061afc0c88057011a33b49d486fd28aa123c01e412b82f2048c021810f09ce13e427b853b062a121c014800d038a03840bc812b0da602e425b819106420974046412b8086187c08784e709f213dc29d831501c20f8c09584b7036a066a095c0430c3e000c050818b07a201ba087c3ed021e04ac0cb813b832a00a2087c00d0a7605e426086bf0086) (ReplayFast.packedGroup 6 0x3d9c73e8e7f00ee419490a80ab012b04cca98408f811e056c838408f8362055c8328469026a04bc82b85a1032a3d9c0248fcb0212024a045cc4f0572353a044c0e1007901562de805480ff0dec6a6406d8b4a126a02bc07f0416386c02b806d1f0d01fe03687730416029c003406d841601fc70d820b00fe474c3ee83a900da05a409a8143000e3f442ce80bf05820504097814724ce000c1fa817b0dee02242e882f9018215aa044ccc308ca285203fc20b00da05a40a1822100ae3f4402080e10119015e070805680d70004816401f98a6007c9c4405b80d605340c1805a80d7060c0ce83db00b7016c035407d8166016607081de80a3000408f404b80fa27fa00dc409026a2632002c01b000a070c7d7400580ee001200dc00502ae01dc7ce4007828605a48e04005800e01fc00280510036050c09a81690812066c0928049011216842de954b009622c4ac68190803701fc00d80519e363bcc2d089488037001403f8007003605e422784570116021c02c83eb01a201440b88771242a00e402a8ff7208e4074892812d023a03ec24886df0df22a6202cc007010e115c22a888f13fe02ac109808300b10146003808708ae113c06881710ee248547fb9047214e4074892906f0252072c02882e90f2d022e00d81c32219006e002801b02da43fa00dc00500fe001c00d808b01a24854044408b8156022202cd0a7203a448c8649125208e01648ab816080371174002807f003602260b691148037038404f9006800b01fc0038f951f4a37cc2d0801b07c20f940998015009247f47a588b108fe118c22780e11eaa00147ce401b8b7a16846f98007028604d40b484090336012c0248f5f07ce0a6c24581b724123dfc07081512b1a26347d581631eca40247c4820b003501fe003815d1f2a37cc0ad8f9d00fe3eac0b48087845a04d4227920880ff056c7ce8df30b9a001c03f812d08a60a4c7b281691ee6113c01c888f13fe084c35480db1ebd01fe0ad8f9d0c7a05a4374815b1f3a37cc2e680071ee601fc24581330e22084c0d28f5f010704d422786a880ff056c7ce80e102e23d2c06b800a80fb066c0a0804907ce15d42b888f7091101c6068921480cb04d4097405d80fa01c4032871900ba046c09581c301ca047c8e78495198d01f60e1800280e3019438c806103320fc2032c05d038601942b885a5023e01a6030800107e1019602e811b0386019408f91cf22363a3422080e92aee00541f8926f022a06642cb84670e4203b491c827080cb070c03480c3038601a40328001257501a60308117022a0fc4101861724be2c92032c9b300ba1bf40e192970002063c0b284a902be366a02ec11b038616f42ce80bd0296185c11885f30006263202dc183121612ec0264057808a4ac201cc12315d5009600780d519f5004e2f2805724b50006000802b01c2081a002c0ff00150006000801302d20012009c00102d200040a181830066020c482833b0006022405980e10072066c0f38487096e00a437e81b50172061c005400580060494000c0250106022400280650052094c0e1801300021bfc0868070804b000401587ab047100060c681830026052400281230386022404180b301c2000411a85d902de0684207844b0052095c22b845500e203e44e285fb0df6028c02985fd0c9a237449f81930049006e173877a8027080407080050026048c0e1808901060634059818300ca0fac014804300b9004e00d80050386063c0448069033a038430f800f00b617f403e8013154e02a40ff407d831e0224034819d0036187c002802b036a38f4038c12301060224032844f02261eca02dc18f011201a40ce801b0c3e00140918089031e01a4041818308aa0194014819700b6113c1f580330a0212142d481a080cb048c0c6818f0306113c21b401b8112020c05980e1247e0194014801b00b901960418089247e00a40cb818f00fe00140918069033a02cc070818308221404242805d05ee168c34483eb11b9017606480ee80773fac3778ff8800b0384005818f011201a40ce8005001d00e60c1804d0276091a00dc383091d001620a803901160224105800303020c7405081cb007605cc06a801b04b24b4413a844d1a5e4d44088809b013a076c3e487cf011e09cc0a991ab070e01748089037031a001482f405d895e0e9c36d86e70dda187c88f911d02561eca00dc0030416022404584150072060401d80d5014200ac25780c90496006c2268bfd01661f3c60691ab065e0e9a01dc41521ae00ec0568fec807743fc0508265039634bc9a8811103b6023c80a8153207600ec717818d0f920014831401d8306240c032818f0312053496385c70066080402e811f01d20fb400e88fe80cb11fc0fe890301c204cc0198201035a069c07281068007060c004800300ca013c23f95cd037600cc100842b031e0392027c003009e01f424283eb010d013e0c18003028604bc00480b301c21d84027859d0b4a184c08f807d16ae029425f802b0ab9013e001804f00fa12143f0404f8166060c0018143025e00243b08619000603b4070807d044a02940d7404d8286065c8bd40038006002405980e100ca01c48e782010186047c94b821b1a65000e070800b00060024100804f037a01940268009252e00ac007807b872248bc43087b11b865244685404f80ca01c4004804f239e))) (q (q (ReplayFast.packedGroup 6 0x3840b2407581c206e2039c13507a501c6430809280d348bc049405f81c2562a02dd3f50125012e2d78092808f038409a859a808b03846fb403d8f9a024a01bc1190125007e070873c80330ae40494017815a024a009c0e1019100461598092801303840498013076e005c00c80090246070c0b48033000a055400881df063a47a2008c093001e0e4472e87bf22de48ba004c0e1012600641db8009027a01d40e781ed0362077c007922f05661ec494d8c64801304d40bd80190022002400f800f00ae2f440f88bce803f007c049804728c61e7200fc09305762f42008c019006a0044007801f00fe024c0078533056600dc4b28297004e235c3dd85ff0c0216cc44e87950c7a1ffa01ac94b012500460f8807e801304d4049817b003200d4004801103e20ae4627401181260ae46264009826a038401a83b702f600640088dc5037e539c4068d0d00125512008c035003207c40084009a7ce0c9c0ef806f0002240c004919b04825564003401181c20e441db81c5008a00f468780110196077a01ec0e1076e0c9c72f806f03be0e0c0048e42806b04d4049817b00320e44007801f049a08ec01a803d1a1e218401383270bfa013a01ec00f0126093491780270f6217f491283471c8500d60498dc5131e343200fc09300320ae40498c4f017648bc01087b0803304d4049801f02d205ec5a2814303aa2d1c02b8abf03ca0ae44078ad505662b9c00c806f12be536c5818b2b02d600d41c5401f8126003c1598ae7245e45bc40787b7104e0edc02f81fb015a060401e8b2b003e03542118070807b4bb40fb806f0476257c581401981c209345a283b710a22c0c0d98dd703be002491f8071001e26c402b801912ea2afa01bc3930e6e228ca6a915b00dd005e04980131686005c6e182b3192600dc01e800f057601eca738bcc807b0edc0d8813f0ec100de0938092802f024c00983b7030e038400983b7002e00f46e040178126004c1db8017001e277415d80270c6e2f342fe94e500d1005e04980e1026a0edc0a1816900ae10240d88bcd00960acc39f873b1926005ca7280370c89004e05980e10126352c588805b001e14540398d4f00ea073c0f681df19ca31ac2988e5f018a1efc608916f07fa004a039c09316221cbc1cf853300f203dc0a5806f119218d4002405b9622050c6a581690362075409081f11a9d00868a7949502aa008200fc13502f6052c383810300e6035400f402f803a016c0174071882a01c203cc0931a9a353c03c8b1080ff25a404940798f82024c01394251376353c58885ff0c021ec43dd8533073e227c44e87370e6a1ea43ff4071812648bc3dd889d22de203c02f8b4504761ffc581864d12be0742034c093245e45bc40789dd030e342c126895f009f4524037404b81261c3c3b087df13b901060aa8004807b07bc4cc401f81c2001477f815f23d2077a00cc029133a02640a24017849a07e414f400d81c205a400b800d158a0374020806101da013c0e0808d25264a7c70683f0801b03840b481bd02860754100811f01ca11049b08071003212e400f848507d623144e7800c802f03840b48709000e066caac804907ce15c403480e500e2012c052848707da005c4ce803c80ef04d40708169081201c41e980a511d9006e0b4801a803f12dc00f4023804603c2038c1430af901ae0b48b5680ab05a4901400b81c2036400540539c520014019818d02463d340ae80551ff101168a7880d0f7e232c724806e8087017c0fd94e5125900860178020807304d4081870702fe07640f7817d011247a402140319a1a180c6014013802616ba017c1c30009006600c801507b654da016c15d1f3d0096070808b0015005e024822880270db403f4005800a0384009801701660004447802f257603e437f81631331004e0708013000a005c000818f018e07f401792bb0dfe057c0b18d9a802f01ac0024013800a004c0c780c7036206aa009c169000a000402283e50ae20c8a002c005020a004c00b911902da3ea200bc15d02b63e8a009c0130306074c09781432429004e0d880aa800b004c0478005004a021401981690072005c043888f0106087c016815d1eea3ecc06d8f60805b44ac85580db209100966ff815d1e45005e0b4803913fd0016009808501c2023c01284b1005e060c963898302e2001400b81690459005e01284b1010a1b940f98016804b3ed40ae912c802f005c0ae8fb31eea3d844448078802f44ac8558ff9209209ac03c401380260054227816923fa115c0708025005a17e480b800b01c2005c07d80911fdd00b60198dff00e23e62009c02d0026009603b80310306080404780530de63e3c7da92c7061205a4008802480a701dc0188201006637fc22781230f661bea018c4571eae0384047888f23fa3e040b484551f6216d403e84b11f6a12f443e820b25563d32017c0b303bd00b60b49006802703840478f9908ae080480b816908aa02cc8878013111e47f40ef90c310fa12c40e682911fde444c01680fb097a00bc293820b060a056406f401381c205a4059844f026a3bfc01980d107da048c22580290026014c077401380663bfc3d98f99040209640c891130db600cc047831521ba004c16b830904160ce484c87fd00620782047c08f20da05a404d9071011e41b473e8e7f030a057483280eb1ecd026e035808f20da) (ReplayFast.packedGroup 5 0x1e003800b87260012003c001101a227c3998b46800b00045a34003800600bc00d4003801200040768175165500060028009000e02cc00080590006033ca0e8143012205a403383f1015e06f40124003828602440b4813724de005402f806101ba07a401e807300d900060518009036200cc204805702d2050c017808b001a08043b0800101ca00ac00180510282066c1f584b90f6612145068049016a054c005816d00de025c32b8d3119f62db46cf400b80120284087800b0dba00b2005d03f20ce036c88b40078166001c005839101460024005801302fe022404d80190132008c3ef800f189a07ac0808027065e220401840138d260222005c00b0262004c00b817f00ba011404e8ff0800f001c09880130132005e0298ff4800f028c00487610112026c012800700420064330889f03b9001e004800b1a4e145400b95ad1bca016434c8006802f228c8b7819f06ce0114014400780563392002c009000e005c00280b30066058c0ba8075014634c400e80830129005e0598387000a00a400780170012028c0e1870702c605d403e8d310402007c01d40298146040c032805d03ae006c100802f045a014200dc00902c601f2002c029000a05fc00d83b7006a00e404740358722010472e4029800a0e4401a8075006e00a201ac005072200d401bc69300ba0024126800f00e20ccc0274035800a00440048391006a145c345806f286a00240078c65065e01c2017c0a3003900a6004801b1cbe0edc01a85170d1602041e2806e8037453c010400581460edc00d87610042453c002804129290016002800902ea367a002c0a3076e006c010914f0ec20e440d18133000a00cc0aa81a91cba033c03a8065005600040bb809f0312072400f805b010d00863d88069001d006e004870700360cbc199800f00d21ec4037889f005256b4010402980fe018c6874021804201f200dc39100e2003a003c1b10166002405180930286006c30a87a5000e015403c8a0c8037028c3b08093001a033400d8637014a04dc02680f30ae5006e051800901261d84006802f019a068c01480dd006e04dc00d8067011a314c24a81b4806f00340a1806b09ba00dc0394029814603342048169018202e40238029007e0184072811f07b201da03cc02f02c601e2051c6db00110206632801119c9007e22780d1032e020400f819c813f05540c48e5d033a0162004c0ed001102760078377182100e601c81bc81271c2438387608087010c049404d826a013204dc0e10215026606b809281230384058408f81c2034a013c0270125023609a80f4811704d422540858576024a041c31d012501ee496809280f3)) (q (ReplayFast.packedGroup 2 0x440428ae7157e18dc0f794e50acd001e9f68008800b00040598009000e001434c869700b200ac5814007800202cc58880070c420db4005880f22de012c007800382d2000a005c009016600049f680431605001e0048001000e002c00c800502ce1ccc451916f15aa01bc1b6804b036601ec007813f1689) (ReplayFast.packedGroup 0 0x76800101662c440018001000a003c034916f0f76203c44e80071606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42261 : (runProg 6 (evenMask 217) (s42261,get4 s42261 0) p42261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h82 h92 h99 h100 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s42261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R Z7054 u82 82),(R u1 Z3 1)⟩,⟨Z979,(R (R Z4695 u56 56) u120 120),Z979,Z979⟩,⟨(R u44 Z1836 44),Z5449,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2751,(R Z6027 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z173,Z3849,(R Z7496 u82 82),Z173⟩,⟨(R u24 Z1151 24),Z4857,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2115 109),Z5571,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,(R Z6350 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4239 u56 56) u120 120),Z7745,(R u24 Z359 24)⟩,⟨Z1366,Z5253,Z1366,Z1366⟩,⟨(R u109 Z2328 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6567 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z555,(R (R Z4453 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1530 93),Z5352,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R (R Z5803 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,(R Z6817 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7166 u64 64),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),(R (R Z4780 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1946,(R Z5472 u100 100),Z1946,Z1946⟩,⟨Z2787,Z6084,Z2787,Z2787⟩⟩,⟨⟨Z244,Z3881,(R Z7543 u82 82),Z244⟩,⟨(R Z1197 u88 88),(R (R Z4894 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,(R (R Z5594 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3016,(R Z6392 u82 82),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4298 u56 56) u120 120),(R Z7817 u64 64),(R u80 Z394 80)⟩,⟨(R Z1410 u92 92),(R Z5276 u100 100),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2361 109),Z5718,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3199,Z6668,Z3199,Z3199⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4498 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1580 93),Z5372,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z5850,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,Z6861,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7269,(R u65 Z62 65)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u92 92),Z4810,(R (R (R Z1041 u82 82) u88 88) u92 92),(R (R (R Z1041 u82 82) u88 88) u92 92)⟩,⟨Z1970,Z5498,Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z6148,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,Z4014,Z7591,Z292⟩,⟨(R (R u24 Z1227 24) u56 56),Z5205,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R Z2238 u108 108),Z5622,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3037,Z6444,Z3037,Z3037⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4353 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1472 29),Z5306,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5742,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3258,(R Z6710 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4550,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1648 80),Z5405,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2612 113),(R (R Z5869 u56 56) u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,Z6909,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3799,(R (R Z7352 u64 64) u92 92),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1105,Z4837,Z1105,Z1105⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5526,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2969,Z6212,Z2969,Z2969⟩⟩,⟨⟨Z329,Z4194,(R Z7707 u92 92),Z329⟩,⟨Z1319,(R Z5225 u100 100),Z1319,Z1319⟩,⟨(R u45 Z2299 45),Z5657,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3056,(R Z6528 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R Z534 u12 12),Z4401,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),Z5331,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),(R Z5772 u100 100),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3312 u120 120),(R Z6763 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z904,Z4618,Z904,Z904⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5427 u56 56) u120 120),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z5987 u92 92),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3519,(R Z6970 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7089 u82 82),(R u1 Z9 1)⟩,⟨Z988,(R (R Z4710 u56 56) u120 120),Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5454 u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,Z6035,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z181 76),Z3855,(R (R Z7514 u82 82) u92 92),(R u76 Z181 76)⟩,⟨(R u24 Z1158 24),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2133 u97 97),Z5576,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2993,(R Z6364 u82 82),Z2993,Z2993⟩⟩,⟨⟨Z366,Z4250,(R Z7758 u64 64),Z366⟩,⟨Z1370,Z5259,Z1370,Z1370⟩,⟨(R u45 Z2332 45),Z5701,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6610,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4462,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1552 u78 78),Z5358,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2523 49),Z5809,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3355,(R Z6834 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3689,(R Z7202 u82 82),(R (R u65 Z34 65) u97 97)⟩,⟨Z1004,(R Z4789 u100 100),Z1004,Z1004⟩,⟨Z1953,(R (R Z5477 u56 56) u120 120),Z1953,Z1953⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6098 u64 64),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z256 14),Z3886,(R Z7555 u82 82),(R u14 Z256 14)⟩,⟨(R u24 Z1202 24),(R (R Z4899 u56 56) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2186 u108 108),Z5602,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3022,(R (R Z6400 u64 64) u82 82),Z3022,Z3022⟩⟩,⟨⟨(R u1 Z408 1),Z4314,Z7840,(R u1 Z408 1)⟩,⟨Z1415,Z5282,Z1415,Z1415⟩,⟨(R u45 Z2383 45),Z5722,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,Z6674,Z3207,Z3207⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4514 u100 100),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5379 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2574 u82 82),Z5855,(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3425,(R Z6873 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7282 u64 64),(R u65 Z68 65)⟩,⟨(R u29 Z1051 29),Z4819,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1974,Z5502,Z1974,Z1974⟩,⟨(R u113 Z2939 113),Z6162,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4026,Z7618,(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),Z5209,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2247 44),Z5638,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3043,(R Z6494 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z489 76),Z4362,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1485 93),Z5310,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5746,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z6723,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R Z4574 u56 56) u100 100) u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5410,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),Z5954,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,Z6927,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7374,(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),Z4842,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨Z2973,Z6224,Z2973,Z2973⟩⟩,⟨⟨Z334,Z4206,(R Z7720 u92 92),Z334⟩,⟨Z1327,Z5232,Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z5661,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3066 44),Z6538,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4407 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z5337,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2500 49),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3316 u120 120),(R Z6793 u82 82),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z936,(R (R Z4659 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1763 u97 97),(R Z5433 u100 100),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2681,Z5998,Z2681,Z2681⟩,⟨Z3546,(R Z6989 u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R Z7120 u92 92),(R u1 Z16 1)⟩,⟨Z992,(R (R Z4717 u56 56) u120 120),Z992,Z992⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5460 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,Z6050,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R (R Z7520 u82 82) u92 92),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z4872 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u44 Z2152 44),Z5580,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,(R Z6378 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z380,Z4261,(R Z7767 u64 64),Z380⟩,⟨Z1382,(R (R Z5264 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5705,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3175,Z6620,Z3175,Z3175⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4470,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1556 29),(R Z5363 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),(R (R Z5839 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z6840,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7216 u92 92),(R u1 Z38 1)⟩,⟨(R u24 Z1008 24),Z4799,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1962,Z5489,Z1962,Z1962⟩,⟨(R u103 Z2830 103),(R Z6116 u82 82),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u14 Z267 14),Z3991,(R (R Z7560 u64 64) u82 82),(R u14 Z267 14)⟩,⟨(R u24 Z1207 24),Z4903,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u44 Z2199 44),(R Z5608 u100 100),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3028,Z6418,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R Z7845 u64 64),(R u65 Z441 65)⟩,⟨Z1424,Z5297,Z1424,Z1424⟩,⟨(R u45 Z2395 45),(R (R Z5734 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3232 u64 64),(R Z6688 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4526,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,(R Z6880 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,(R (R Z7309 u82 82) u92 92),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4825,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2007 103),Z5506,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2953,(R Z6180 u82 82),Z2953,Z2953⟩⟩,⟨⟨Z302,(R (R Z4034 u56 56) u120 120),(R Z7629 u64 64),Z302⟩,⟨(R u93 Z1293 93),Z5215,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2254 44),Z5644,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3047,(R Z6510 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z505,Z4374,Z505,Z505⟩,⟨(R u93 Z1489 93),Z5314,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,Z5751,Z2475,Z2475⟩,⟨Z3296,Z6740,Z3296,Z3296⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4583 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R (R Z5414 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2651 u56 56),Z5964,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3495,(R Z6949 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3823,(R Z7387 u64 64),Z160⟩,⟨(R (R Z1142 u82 82) u88 88),Z4847,(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨Z2048,(R Z5545 u100 100),Z2048,Z2048⟩,⟨Z2979,(R Z6252 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z344 103),(R Z4215 u100 100),(R Z7725 u92 92),(R u103 Z344 103)⟩,⟨(R (R Z1354 u82 82) u92 92),Z5240,(R (R Z1354 u82 82) u92 92),(R (R Z1354 u82 82) u92 92)⟩,⟨(R u109 Z2319 109),(R Z5669 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3079,Z6550,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z544 76),Z4422,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1505 29),Z5341,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z5785 u56 56) u100 100) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z6800 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z959,Z4671,Z959,Z959⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z5438,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u113 Z2708 113),Z6010,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3560,Z7011,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7146,(R u65 Z21 65)⟩,⟨(R u24 Z996 24),Z4730,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1936,(R Z5466 u100 100),Z1936,Z1936⟩,⟨(R Z2782 u120 120),Z6070,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R (R Z7530 u64 64) u82 82),(R u65 Z221 65)⟩,⟨Z1192,Z4886,Z1192,Z1192⟩,⟨Z2172,Z5584,Z2172,Z2172⟩,⟨Z3006,(R Z6386 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z386,Z4269,(R Z7807 u64 64),Z386⟩,⟨Z1406,(R Z5271 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2356 109),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3195,Z6654,Z3195,Z3195⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4486,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),Z5368,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z5845,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3386,(R Z6847 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R (R Z7247 u64 64) u92 92),(R u1 Z42 1)⟩,⟨(R (R (R Z1037 u82 82) u88 88) u92 92),Z4804,(R (R (R Z1037 u82 82) u88 88) u92 92),(R (R (R Z1037 u82 82) u88 88) u92 92)⟩,⟨Z1966,Z5493,Z1966,Z1966⟩,⟨(R Z2835 u120 120),Z6130,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z283,Z4002,(R Z7582 u92 92),Z283⟩,⟨(R u24 Z1215 24),Z5201,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u99 Z2230 99),(R Z5614 u100 100),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3032,Z6434,Z3032,Z3032⟩⟩,⟨⟨Z459,Z4345,Z7849,Z459⟩,⟨(R Z1437 u12 12),Z5302,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2411 109),Z5738,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3237,(R Z6700 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z776,Z4533,Z776,Z776⟩,⟨(R u24 Z1611 24),(R (R Z5399 u56 56) u120 120),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2602 113),(R (R Z5865 u56 56) u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7316 u82 82),(R u1 Z100 1)⟩,⟨Z1095,Z4833,Z1095,Z1095⟩,⟨(R u103 Z2013 103),(R (R Z5517 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2963,Z6194,Z2963,Z2963⟩⟩,⟨⟨Z317,Z4042,(R Z7692 u92 92),Z317⟩,⟨Z1310,Z5220,Z1310,Z1310⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5649 u56 56) u120 120),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3051,(R Z6518 u92 92),Z3051,Z3051⟩⟩,⟨⟨Z525,Z4386,Z525,Z525⟩,⟨(R u93 Z1493 93),Z5322,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u108 108),(R Z5758 u100 100),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3303,(R Z6750 u82 82),Z3303,Z3303⟩⟩,⟨⟨Z894,(R (R Z4605 u56 56) u120 120),Z894,Z894⟩,⟨Z1755,Z5418,Z1755,Z1755⟩,⟨Z2663,(R Z5976 u82 82),Z2663,Z2663⟩,⟨Z3501,(R Z6957 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3842,(R (R Z7490 u82 82) u92 92),(R Z165 u12 12)⟩,⟨(R Z1146 u82 82),Z4852,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u103 Z2065 103),(R Z5550 u100 100),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2985,Z6284,Z2985,Z2985⟩⟩,⟨⟨Z353,Z4230,(R (R Z7731 u64 64) u92 92),Z353⟩,⟨(R Z1358 u82 82),Z5244,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u109 Z2323 109),Z5688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u108 108),Z6558,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u76 Z548 76),Z4435,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),(R (R Z5348 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z5797,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩,⟨⟨Z968,Z4687,Z968,Z968⟩,⟨(R u44 Z1832 44),Z5442,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2726 113),Z6020,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3575,(R Z7026 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7067 u64 64),(R u1 Z5 1)⟩,⟨Z980,Z4701,Z980,Z980⟩,⟨Z1837,(R (R Z5450 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2754,(R Z6028 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z175 76),Z3850,(R Z7499 u82 82),(R u76 Z175 76)⟩,⟨(R u24 Z1152 24),Z4858,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2116 109),Z5572,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,(R (R Z6358 u82 82) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z360,Z4243,Z7746,Z360⟩,⟨Z1367,(R (R Z5254 u56 56) u120 120),Z1367,Z1367⟩,⟨Z2329,(R (R Z5698 u56 56) u120 120),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6568 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z557,(R (R Z4454 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1531 93),(R Z5353 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z5806,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R Z6829 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7169 u64 64),(R u65 Z28 65)⟩,⟨(R u24 Z1001 24),Z4781,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1947,Z5474,Z1947,Z1947⟩,⟨Z2802,Z6086,Z2802,Z2802⟩⟩,⟨⟨Z247,Z3882,(R Z7544 u82 82),Z247⟩,⟨(R Z1198 u88 88),Z4895,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2183 u108 108),(R Z5598 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3017,(R Z6394 u82 82),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z397 80),Z4302,Z7833,(R u80 Z397 80)⟩,⟨(R Z1411 u92 92),Z5279,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2363 109),Z5719,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,(R Z6670 u64 64),Z3201,Z3201⟩⟩,⟨⟨Z724,(R (R Z4499 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5375 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z5851,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3420,(R Z6862 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7270,(R u65 Z63 65)⟩,⟨Z1042,Z4811,Z1042,Z1042⟩,⟨Z1971,(R (R Z5499 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2928 113),Z6150,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4015,(R Z7596 u64 64),(R Z294 u78 78)⟩,⟨Z1254,Z5206,Z1254,Z1254⟩,⟨(R u44 Z2243 44),Z5633,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3038,(R Z6446 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4354 u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1476 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5743 u56 56) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3259,(R Z6711 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4563 u100 100),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5406,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z5870 u56 56) u120 120),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3464,Z6912,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,Z7354,(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4838,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5527,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2970,Z6214,Z2970,Z2970⟩⟩,⟨⟨(R u103 Z330 103),Z4198,(R Z7709 u92 92),(R u103 Z330 103)⟩,⟨Z1321,Z5228,Z1321,Z1321⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5658,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u44 Z3060 44),(R (R Z6530 u64 64) u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z535 u12 12),Z4402,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1498 93),Z5334,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),(R Z5773 u100 100),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3313,Z6771,Z3313,Z3313⟩⟩,⟨⟨Z906,Z4651,Z906,Z906⟩,⟨(R (R Z1760 u97 97) u100 100),Z5428,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R Z2678 u100 100),(R Z5988 u92 92),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3524,(R Z6982 u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7093 u82 82),(R u1 Z11 1)⟩,⟨Z989,(R (R Z4711 u56 56) u120 120),Z989,Z989⟩,⟨(R u109 Z1905 109),Z5455,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z6038,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z184 76),Z3857,(R (R Z7516 u82 82) u92 92),(R u76 Z184 76)⟩,⟨Z1160,(R Z4865 u100 100),Z1160,Z1160⟩,⟨Z2136,(R (R Z5577 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2994,(R Z6370 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u24 Z369 24),Z4254,Z7761,(R u24 Z369 24)⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5702 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z593 76),Z4463,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,(R (R Z5359 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z6835 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R (R Z7204 u82 82) u92 92),Z35⟩,⟨Z1005,Z4792,Z1005,Z1005⟩,⟨Z1956,Z5478,Z1956,Z1956⟩,⟨(R u103 Z2827 103),(R Z6100 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u14 Z261 14),Z3982,(R (R Z7556 u64 64) u82 82),(R u14 Z261 14)⟩,⟨(R u24 Z1203 24),(R (R Z4900 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨Z3023,(R Z6406 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u1 Z420 1),Z4318,(R Z7841 u64 64),(R u1 Z420 1)⟩,⟨Z1417,(R (R Z5294 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2385 45),Z5724,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,Z6680,Z3208,Z3208⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4518,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R Z5380 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z5856,Z2575,Z2575⟩,⟨Z3427,Z6875,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7285,(R u65 Z70 65)⟩,⟨Z1065,Z4821,Z1065,Z1065⟩,⟨Z1975,(R (R Z5503 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2942,(R Z6166 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z298 u78 78),Z4027,(R Z7622 u64 64),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),Z5211,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2248 44),(R (R Z5639 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3044,(R Z6496 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z499 76),Z4366,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5311,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2469,(R (R Z5747 u56 56) u120 120),Z2469,Z2469⟩,⟨Z3291,Z6726,Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4575 u56 56) u100 100) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨(R u113 (R u99 Z2617 99) 113),Z5956,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3489,(R Z6931 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3817,Z7375,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1114,Z4844,Z1114,Z1114⟩,⟨Z2041,(R (R Z5538 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2975,Z6226,Z2975,Z2975⟩⟩,⟨⟨(R u103 Z336 103),Z4210,(R Z7721 u92 92),(R u103 Z336 103)⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨(R u109 Z2316 109),Z5662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3067,Z6540,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z541 76),Z4410,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z5338,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),(R Z5780 u100 100),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3317,(R (R Z6795 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z941,Z4663,Z941,Z941⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5434,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2682 49),Z6000,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3547,(R (R Z6991 u64 64) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7127 u64 64) u92 92),(R u1 Z18 1)⟩,⟨Z993,(R (R Z4718 u56 56) u120 120),Z993,Z993⟩,⟨(R u109 Z1917 109),Z5461,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z6058 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R (R (R Z7521 u64 64) u82 82) u92 92),(R u1 Z200 1)⟩,⟨Z1186,Z4873,Z1186,Z1186⟩,⟨Z2156,(R (R Z5581 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2998,(R Z6380 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z381 80),Z4262,(R Z7768 u64 64),(R u80 Z381 80)⟩,⟨Z1383,Z5265,Z1383,Z1383⟩,⟨(R u45 Z2337 45),(R Z5708 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3181 u64 64),(R Z6626 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4474 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5364,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z5842,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,Z6842,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,Z7217,(R u1 Z39 1)⟩,⟨Z1009,Z4800,Z1009,Z1009⟩,⟨Z1963,(R (R Z5490 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2831,Z6118,Z2831,Z2831⟩⟩,⟨⟨Z270,Z3994,(R (R Z7563 u64 64) u82 82),Z270⟩,⟨(R u24 Z1209 24),Z5195,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2205,(R Z5610 u100 100),Z2205,Z2205⟩,⟨Z3029,Z6426,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z447 65),(R Z4330 u100 100),Z7846,(R u65 Z447 65)⟩,⟨Z1426,Z5298,Z1426,Z1426⟩,⟨(R u45 Z2398 45),Z5735,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u64 64),Z6690,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4527,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),Z5388,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z5861,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,(R Z6882 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R Z7310 u82 82),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4828 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5514,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2958,Z6182,Z2958,Z2958⟩⟩,⟨⟨Z305,(R (R Z4035 u56 56) u120 120),Z7630,Z305⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2256 44),Z5645,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3048,(R Z6512 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R Z510 u78 78),Z4378,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),(R Z5317 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2476 80),Z5752,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3297,Z6742,Z3297,Z3297⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4587 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5415,Z1735,Z1735⟩,⟨Z2652,Z5966,Z2652,Z2652⟩,⟨Z3496,(R Z6951 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3824,Z7390,(R Z162 u12 12)⟩,⟨(R (R Z1143 u82 82) u88 88),Z4848,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z5547 u56 56) u100 100) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2982,Z6262,Z2982,Z2982⟩⟩,⟨⟨(R u103 Z345 103),Z4219,(R (R Z7726 u64 64) u92 92),(R u103 Z345 103)⟩,⟨(R (R Z1355 u82 82) u92 92),Z5241,(R (R Z1355 u82 82) u92 92),(R (R Z1355 u82 82) u92 92)⟩,⟨(R u109 Z2320 109),(R Z5671 u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z6552,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z545 76),Z4423,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5342 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),(R Z5786 u100 100),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R Z6801 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z960,(R (R Z4677 u56 56) u120 120),Z960,Z960⟩,⟨(R u44 Z1829 44),(R (R Z5439 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2713 113),Z6012,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3564,Z7013,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7151 u64 64),(R u65 Z22 65)⟩,⟨Z997,Z4769,Z997,Z997⟩,⟨Z1937,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1937,Z1937⟩,⟨(R Z2783 u120 120),Z6078,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R Z7540 u82 82),(R u65 Z226 65)⟩,⟨Z1193,Z4887,Z1193,Z1193⟩,⟨Z2179,Z5586,Z2179,Z2179⟩,⟨Z3009,(R Z6388 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z388 80),Z4270,Z7810,(R u80 Z388 80)⟩,⟨(R Z1407 u92 92),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2357 109),(R Z5714 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3196,Z6656,Z3196,Z3196⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4490,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R (R Z5847 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7249,(R u1 Z43 1)⟩,⟨(R (R Z1038 u82 82) u88 88),Z4806,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1967,Z5494,Z1967,Z1967⟩,⟨Z2893,Z6132,Z2893,Z2893⟩⟩,⟨⟨Z285,Z4006,(R Z7583 u92 92),Z285⟩,⟨(R u24 Z1218 24),Z5202,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2231,(R Z5615 u100 100),Z2231,Z2231⟩,⟨Z3033,Z6438,Z3033,Z3033⟩⟩,⟨⟨(R u14 Z465 14),Z4349,(R Z7850 u64 64),(R u14 Z465 14)⟩,⟨(R Z1438 u12 12),(R (R Z5303 u56 56) u120 120),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5739 u56 56) u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3242,(R Z6706 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4537 u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u24 Z1617 24),Z5402,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2603 113),Z5866,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,(R Z6900 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7318 u82 82),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),(R (R Z4834 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5520,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2964,Z6196,Z2964,Z2964⟩⟩,⟨⟨Z321,Z4043,(R Z7694 u92 92),Z321⟩,⟨Z1311,Z5221,Z1311,Z1311⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5653 u100 100),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3052,(R Z6520 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z529,Z4387,Z529,Z529⟩,⟨(R u93 Z1494 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z5759 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3306,Z6751,Z3306,Z3306⟩⟩,⟨⟨Z897,(R (R Z4606 u56 56) u120 120),Z897,Z897⟩,⟨Z1756,Z5422,Z1756,Z1756⟩,⟨Z2669,Z5978,Z2669,Z2669⟩,⟨Z3503,(R (R Z6958 u64 64) u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3843,(R Z7491 u82 82),(R Z166 u12 12)⟩,⟨(R (R Z1147 u82 82) u88 88),Z4854,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5555 u56 56) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z2986,Z6288,Z2986,Z2986⟩⟩,⟨⟨Z354,Z4234,(R (R Z7732 u64 64) u92 92),Z354⟩,⟨(R (R Z1359 u82 82) u92 92),Z5245,(R (R Z1359 u82 82) u92 92),(R (R Z1359 u82 82) u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6560,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z550,Z4447,Z550,Z550⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5349,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),(R (R Z5798 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩,⟨⟨Z969,Z4691,Z969,Z969⟩,⟨(R u44 Z1833 44),(R Z5444 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z6022,Z2731,Z2731⟩,⟨Z3581,Z7029,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7082 u82 82),(R u1 Z7 1)⟩,⟨Z985,Z4702,Z985,Z985⟩,⟨(R u44 Z1838 44),Z5451,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2756 u56 56),Z6030,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z178 76),Z3852,(R (R Z7500 u64 64) u82 82),(R u76 Z178 76)⟩,⟨(R u24 Z1154 24),(R Z4859 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R (R Z5573 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,(R (R Z6360 u82 82) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u24 Z363 24),Z4246,(R Z7747 u64 64),(R u24 Z363 24)⟩,⟨Z1368,Z5255,Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z5699,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6606,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z558,(R (R Z4455 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1533 93),Z5356,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z5807 u56 56) u120 120),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3352,(R Z6831 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7171 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z1002 24),Z4784,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1950,Z5475,Z1950,Z1950⟩,⟨Z2805,Z6090,Z2805,Z2805⟩⟩,⟨⟨(R u14 Z249 14),Z3883,(R (R Z7545 u64 64) u82 82),(R u14 Z249 14)⟩,⟨(R Z1199 u88 88),Z4896,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u108 108),Z5599,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,(R (R Z6398 u64 64) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u88 88),Z4306,Z7834,(R Z402 u88 88)⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨(R Z2381 u78 78),Z5720,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3205,(R Z6671 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z741,Z4506,Z741,Z741⟩,⟨(R u93 Z1582 93),(R Z5376 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3422,Z6869,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7271 u64 64),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z4812,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,Z5500,Z1972,Z1972⟩,⟨(R u113 Z2933 113),Z6154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4022,Z7606,(R Z295 u78 78)⟩,⟨(R u29 Z1255 29),Z5207,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2244 44),(R (R Z5634 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3041,(R Z6447 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z483 u12 12),Z4357,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5308 u56 56) u120 120),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2424 109),Z5744,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3260,(R Z6712 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4567 u100 100),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5408 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R Z6916 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R Z7361 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),(R Z4839 u100 100),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5528 u56 56) u120 120),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2971,Z6218,Z2971,Z2971⟩⟩,⟨⟨Z332,Z4202,(R Z7710 u92 92),Z332⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨(R u109 Z2313 109),(R (R Z5659 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,(R (R Z6531 u64 64) u92 92),Z3061,Z3061⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4405 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z5335,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3314 u120 120),Z6774,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z907,(R (R Z4657 u56 56) u120 120),Z907,Z907⟩,⟨(R (R Z1761 u97 97) u100 100),Z5429,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R (R Z2679 u100 100) u120 120),Z5990,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3525,(R Z6984 u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R (R Z7094 u64 64) u82 82),(R u1 Z12 1)⟩,⟨(R u24 Z990 24),(R (R Z4714 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1906 109),Z5457,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6046 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R Z190 u100 100),Z3861,(R (R Z7517 u82 82) u92 92),(R Z190 u100 100)⟩,⟨Z1161,(R Z4866 u100 100),Z1161,Z1161⟩,⟨(R u44 Z2150 44),Z5578,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2995,(R Z6371 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u24 Z372 24),Z4255,(R Z7762 u64 64),(R u24 Z372 24)⟩,⟨Z1380,Z5262,Z1380,Z1380⟩,⟨(R u45 Z2334 45),(R (R Z5703 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4466,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1554 29),Z5360,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z6836 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R Z7207 u82 82),(R u1 Z36 1)⟩,⟨(R u24 Z1006 24),Z4794,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨Z2828,Z6102,Z2828,Z2828⟩⟩,⟨⟨(R u14 Z262 14),Z3986,(R Z7558 u82 82),(R u14 Z262 14)⟩,⟨(R u24 Z1204 24),Z4901,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2188 u108 108),(R (R Z5604 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3024,(R Z6408 u92 92),Z3024,Z3024⟩⟩,⟨⟨(R u65 Z434 65),Z4319,(R Z7842 u64 64),(R u65 Z434 65)⟩,⟨Z1418,Z5295,Z1418,Z1418⟩,⟨(R u45 Z2386 45),Z5732,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,Z6682,Z3209,Z3209⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4519,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),(R Z5381 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R (R Z5857 u56 56) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3428,Z6876,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,(R Z7291 u64 64),(R Z87 u82 82)⟩,⟨(R u93 Z1070 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R (R Z5504 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2946,(R Z6168 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z299 u78 78),Z4030,Z7625,(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5212 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2250 44),Z5642,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3045,(R Z6502 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z500 76),Z4370,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),Z5312,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2470 80),(R (R Z5748 u56 56) u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3293,(R Z6730 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4578 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5412 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2628,Z5958,Z2628,Z2628⟩,⟨Z3491,(R Z6946 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3818,(R Z7376 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1131,(R (R Z4845 u56 56) u120 120),Z1131,Z1131⟩,⟨Z2043,Z5539,Z2043,Z2043⟩,⟨Z2976,(R Z6232 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u103 Z341 103),Z4211,(R (R Z7722 u64 64) u92 92),(R u103 Z341 103)⟩,⟨Z1330,Z5234,Z1330,Z1330⟩,⟨(R u109 Z2317 109),(R Z5666 u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3068 44),Z6546,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u76 Z542 76),Z4414,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5339,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2504 49),(R (R (R Z5783 u56 56) u100 100) u120 120),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3318,(R Z6796 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z957,Z4667,Z957,Z957⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5436,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2688 49),Z6006,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3550,Z6993,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7129,(R u65 Z19 65)⟩,⟨(R u24 Z994 24),(R (R Z4719 u56 56) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨Z2780,(R Z6060 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R Z7523 u82 82),(R u1 Z206 1)⟩,⟨Z1187,Z4875,Z1187,Z1187⟩,⟨Z2170,(R (R Z5582 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2999,(R Z6382 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z383,Z4263,Z7803,Z383⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5710 u100 100),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3182 u64 64),(R Z6627 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4478,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5366,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R (R Z5843 u56 56) u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3384,Z6843,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R Z7238 u92 92),(R u1 Z40 1)⟩,⟨Z1025,Z4802,Z1025,Z1025⟩,⟨Z1964,Z5491,Z1964,Z1964⟩,⟨(R u103 Z2832 103),(R Z6126 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z276,Z3998,(R (R Z7565 u64 64) u82 82),Z276⟩,⟨(R u24 Z1212 24),Z5197,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2215 u35 35),(R Z5611 u100 100),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3030,Z6428,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z452 65),Z4335,(R Z7847 u64 64),(R u65 Z452 65)⟩,⟨Z1428,(R (R Z5299 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u109 Z2409 109),Z5736,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u64 64),Z6694,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4530,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1604,Z5397,Z1604,Z1604⟩,⟨(R u49 Z2588 49),(R (R Z5863 u56 56) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,(R Z6883 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7312 u82 82),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4829,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5515,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2959,(R Z6190 u92 92),Z2959,Z2959⟩⟩,⟨⟨Z308,Z4038,(R Z7631 u64 64),Z308⟩,⟨Z1304,(R (R Z5218 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2259 44),(R (R Z5647 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3049,(R Z6514 u92 92),Z3049,Z3049⟩⟩,⟨⟨Z512,(R Z4381 u100 100),Z512,Z512⟩,⟨(R u93 Z1491 93),Z5318,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2477 80),(R Z5754 u100 100),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3300,Z6743,Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4594,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5416,Z1736,Z1736⟩,⟨(R Z2653 u56 56),Z5968,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3498,(R Z6953 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,(R Z7394 u64 64),(R Z163 u12 12)⟩,⟨(R (R Z1144 u82 82) u88 88),(R Z4849 u100 100),(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨(R u103 Z2058 103),(R Z5548 u100 100),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2983,Z6272,Z2983,Z2983⟩⟩,⟨⟨(R u103 Z346 103),Z4226,(R (R Z7729 u64 64) u92 92),(R u103 Z346 103)⟩,⟨(R Z1356 u92 92),Z5242,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),Z5675,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3083,Z6554,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z546 76),Z4427,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),Z5345,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R Z5787 u100 100),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R (R Z6805 u64 64) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z962,(R (R Z4679 u56 56) u120 120),Z962,Z962⟩,⟨Z1830,Z5440,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3566,(R Z7015 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7158,(R u65 Z24 65)⟩,⟨Z998,Z4773,Z998,Z998⟩,⟨Z1940,(R Z5470 u100 100),Z1940,Z1940⟩,⟨(R Z2784 u120 120),Z6080,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R Z7541 u82 82),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),Z4888,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2180,(R Z5588 u100 100),Z2180,Z2180⟩,⟨Z3011,(R Z6390 u82 82),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z390 80),Z4271,Z7815,(R u80 Z390 80)⟩,⟨(R Z1408 u92 92),(R Z5274 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2358 109),(R Z5715 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3197,Z6658,Z3197,Z3197⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4491,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z5370,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,Z6858,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7256 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1039 u82 82) u92 92),Z4808,(R (R Z1039 u82 82) u92 92),(R (R Z1039 u82 82) u92 92)⟩,⟨Z1968,(R (R Z5495 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2895 49),Z6138,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z286,(R Z4010 u100 100),(R (R Z7587 u64 64) u92 92),Z286⟩,⟨(R u24 Z1222 24),Z5203,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u99 Z2232 99),(R Z5616 u100 100),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3034,Z6440,Z3034,Z3034⟩⟩,⟨⟨(R u14 Z466 14),Z4350,(R Z7851 u64 64),(R u14 Z466 14)⟩,⟨(R u29 Z1468 29),Z5304,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),Z5740,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,(R Z6707 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4538 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5403,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5867,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3460,(R Z6903 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z7319 u64 64) u82 82),(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),Z4835,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5521,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2965,Z6202,Z2965,Z2965⟩⟩,⟨⟨(R Z323 u39 39),Z4046,(R (R Z7696 u64 64) u92 92),(R Z323 u39 39)⟩,⟨Z1316,Z5222,Z1316,Z1316⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5654,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3054,(R Z6522 u92 92),Z3054,Z3054⟩⟩,⟨⟨Z530,Z4394,Z530,Z530⟩,⟨(R u93 Z1495 93),Z5328,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3309,(R Z6753 u92 92),Z3309,Z3309⟩⟩,⟨⟨Z900,(R (R Z4607 u56 56) u120 120),Z900,Z900⟩,⟨Z1757,Z5424,Z1757,Z1757⟩,⟨(R (R Z2675 u100 100) u120 120),Z5980,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3505,Z6963,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3845,(R Z7493 u82 82),(R Z167 u12 12)⟩,⟨Z1148,(R (R Z4855 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2083,(R (R Z5568 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2987,(R Z6290 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4237 u56 56) u120 120),Z7742,(R u24 Z356 24)⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z5692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6562,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z551,Z4449,Z551,Z551⟩,⟨(R u93 Z1527 93),Z5350,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z5799,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩,⟨⟨Z970,(R (R Z4693 u56 56) u120 120),Z970,Z970⟩,⟨Z1834,Z5447,Z1834,Z1834⟩,⟨Z2734,Z6024,Z2734,Z2734⟩,⟨Z3582,(R Z7035 u64 64),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7087 u82 82),(R u1 Z8 1)⟩,⟨Z986,Z4706,Z986,Z986⟩,⟨(R Z1894 u39 39),Z5452,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2757 u56 56),Z6034,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z179,Z3854,(R (R Z7512 u82 82) u92 92),Z179⟩,⟨(R u24 Z1155 24),(R Z4861 u100 100),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),Z5574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,(R Z6362 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z365 24),Z4247,Z7756,(R u24 Z365 24)⟩,⟨Z1369,Z5257,Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z5700,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6608,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z564,Z4458,Z564,Z564⟩,⟨(R u93 Z1535 93),Z5357,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z5808,Z2522,Z2522⟩,⟨Z3353,(R Z6833 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7172 u64 64),(R u65 Z31 65)⟩,⟨Z1003,Z4785,Z1003,Z1003⟩,⟨Z1951,Z5476,Z1951,Z1951⟩,⟨(R (R Z2810 u39 39) u56 56),Z6094,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z255 14),Z3885,(R Z7552 u82 82),(R u14 Z255 14)⟩,⟨Z1200,(R (R Z4898 u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z2185 u108 108),Z5601,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3020,(R (R Z6399 u64 64) u82 82),Z3020,Z3020⟩⟩,⟨⟨Z406,Z4310,Z7835,Z406⟩,⟨Z1414,(R (R Z5281 u56 56) u120 120),Z1414,Z1414⟩,⟨Z2382,(R (R Z5721 u56 56) u120 120),Z2382,Z2382⟩,⟨Z3206,(R Z6672 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z742,Z4510,Z742,Z742⟩,⟨(R u93 Z1583 93),(R (R (R Z5378 u56 56) u100 100) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z5854,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3424,Z6871,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7278,(R u65 Z66 65)⟩,⟨(R u29 Z1050 29),(R Z4816 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1973,Z5501,Z1973,Z1973⟩,⟨(R u113 Z2934 113),Z6156,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z296,Z4023,(R Z7611 u64 64),Z296⟩,⟨Z1278,Z5208,Z1278,Z1278⟩,⟨(R u44 Z2245 44),Z5635,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3042,(R Z6448 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z488 76),Z4358,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1484 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩,⟨Z3261,Z6713,Z3261,Z3261⟩⟩,⟨⟨(R u80 Z823 80),(R (R (R Z4573 u56 56) u100 100) u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5409,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z5951 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3467,Z6924,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3813,Z7371,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1110 24),Z4840,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u103 Z2027 103),(R Z5532 u100 100),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2972,Z6222,Z2972,Z2972⟩⟩,⟨⟨(R u103 Z333 103),Z4203,(R (R Z7711 u64 64) u92 92),(R u103 Z333 103)⟩,⟨Z1323,(R (R Z5231 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2314 109),Z5660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3062 44),(R (R Z6532 u64 64) u92 92),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4406 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,(R (R Z5336 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2497 49),(R Z5776 u100 100),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3315 u120 120),(R Z6778 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z908,(R (R Z4658 u56 56) u120 120),Z908,Z908⟩,⟨(R (R Z1762 u97 97) u100 100),Z5430,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R (R Z2680 u100 100) u120 120),Z5992,(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3545,(R Z6987 u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7106 u64 64),(R u1 Z14 1)⟩,⟨Z991,(R (R Z4715 u56 56) u120 120),Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5459,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,(R Z6048 u82 82),Z2777,Z2777⟩⟩,⟨⟨Z194,Z3866,(R (R Z7519 u82 82) u92 92),Z194⟩,⟨Z1164,(R Z4867 u100 100),Z1164,Z1164⟩,⟨(R u44 Z2151 44),Z5579,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2996,(R Z6372 u82 82),Z2996,Z2996⟩⟩,⟨⟨(R Z375 u16 16),Z4258,(R Z7765 u64 64),(R Z375 u16 16)⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨(R u45 Z2335 45),(R (R Z5704 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,Z6618,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4467,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1555 29),Z5361,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R (R Z6838 u64 64) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7210 u82 82),(R u1 Z37 1)⟩,⟨(R u24 Z1007 24),(R (R Z4795 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1961,Z5480,Z1961,Z1961⟩,⟨(R u103 Z2829 103),(R Z6114 u82 82),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z265 14),Z3990,(R Z7559 u82 82),(R u14 Z265 14)⟩,⟨(R u24 Z1206 24),Z4902,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨Z3026,Z6410,Z3026,Z3026⟩⟩,⟨⟨(R u65 Z440 65),Z4322,Z7844,(R u65 Z440 65)⟩,⟨Z1420,Z5296,Z1420,Z1420⟩,⟨(R u45 Z2394 45),Z5733,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z6684,Z3211,Z3211⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4525,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5385,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),(R (R Z5858 u56 56) u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3430,(R Z6877 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7307 u82 82),Z88⟩,⟨(R u93 Z1076 93),Z4823,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5505 u56 56) u120 120),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2952,(R Z6178 u82 82),Z2952,Z2952⟩⟩,⟨⟨Z300,(R (R Z4033 u56 56) u120 120),(R Z7626 u64 64),Z300⟩,⟨(R u93 Z1292 93),Z5213,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2253 44),(R (R Z5643 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3046,(R Z6504 u92 92),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z501 76),Z4371,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),Z5313,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2471 80),(R (R Z5749 u56 56) u120 120),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3294,Z6738,Z3294,Z3294⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4579 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1725,(R (R Z5413 u56 56) u120 120),Z1725,Z1725⟩,⟨(R Z2650 u56 56),Z5962,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3493,(R (R Z6948 u82 82) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7383,Z141⟩,⟨Z1141,Z4846,Z1141,Z1141⟩,⟨Z2045,Z5540,Z2045,Z2045⟩,⟨Z2978,(R Z6238 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u103 Z342 103),(R Z4214 u100 100),(R Z7724 u92 92),(R u103 Z342 103)⟩,⟨Z1352,Z5236,Z1352,Z1352⟩,⟨(R u109 Z2318 109),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u44 Z3072 44),Z6548,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u76 Z543 76),Z4418,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1504 29),Z5340,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z6798 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z958,Z4670,Z958,Z958⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5437,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2693 49),Z6008,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3555,(R Z7000 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7136 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z995 24),Z4723,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1928,(R Z5464 u100 100),Z1928,Z1928⟩,⟨(R Z2781 u120 120),Z6062,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3875,(R Z7525 u82 82),(R u1 Z207 1)⟩,⟨Z1191,(R (R Z4885 u56 56) u120 120),Z1191,Z1191⟩,⟨Z2171,(R (R Z5583 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3005,(R Z6384 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z384 80),Z4266,Z7805,(R u80 Z384 80)⟩,⟨Z1404,Z5267,Z1404,Z1404⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5711 u100 100),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3183,(R Z6628 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4479,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5367,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z5844,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,Z6845,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3730,(R Z7240 u92 92),(R u1 Z41 1)⟩,⟨(R (R (R Z1036 u82 82) u88 88) u92 92),(R Z4803 u100 100),(R (R (R Z1036 u82 82) u88 88) u92 92),(R (R (R Z1036 u82 82) u88 88) u92 92)⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R u103 Z2833 103),(R Z6128 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z277,Z3999,(R Z7578 u92 92),Z277⟩,⟨(R u24 Z1213 24),(R Z5198 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u99 Z2229 99),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3031,Z6430,Z3031,Z3031⟩⟩,⟨⟨Z455,Z4342,(R Z7848 u64 64),Z455⟩,⟨Z1431,Z5300,Z1431,Z1431⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5737,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3235 u64 64),(R Z6698 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4531,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,Z5398,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3455,(R Z6887 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R Z7314 u82 82),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z4831,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5516,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2962,(R Z6192 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z314,Z4039,(R Z7689 u92 92),Z314⟩,⟨Z1307,Z5219,Z1307,Z1307⟩,⟨(R u44 Z2263 44),(R (R Z5648 u56 56) u120 120),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3050,(R Z6516 u92 92),Z3050,Z3050⟩⟩,⟨⟨Z524,(R Z4382 u100 100),Z524,Z524⟩,⟨(R u93 Z1492 93),Z5320,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2481 80),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3302,(R Z6747 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5417,Z1737,Z1737⟩,⟨(R Z2654 u56 56),(R Z5974 u82 82),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3500,(R Z6954 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z164,Z3830,(R Z7396 u64 64),Z164⟩,⟨(R Z1145 u88 88),Z4850,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2060 103),(R Z5549 u100 100),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2984,Z6274,Z2984,Z2984⟩⟩,⟨⟨Z347,Z4227,(R Z7730 u92 92),Z347⟩,⟨(R (R Z1357 u82 82) u92 92),(R (R Z5243 u56 56) u120 120),(R (R Z1357 u82 82) u92 92),(R (R Z1357 u82 82) u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,Z6556,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z547 76),(R Z4430 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5347,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2510 113),(R Z5788 u100 100),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3324,(R Z6807 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z967,Z4683,Z967,Z967⟩,⟨Z1831,Z5441,Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6018,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3572,Z7022,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7165,(R u65 Z25 65)⟩,⟨Z999,(R Z4774 u100 100),Z999,Z999⟩,⟨Z1943,(R Z5471 u100 100),Z1943,Z1943⟩,⟨(R Z2786 u120 120),Z6082,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7542 u82 82),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R (R Z4890 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2181,Z5593,Z2181,Z2181⟩,⟨Z3012,(R Z6391 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z392,Z4278,(R Z7816 u64 64),Z392⟩,⟨(R Z1409 u92 92),(R Z5275 u100 100),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2360 109),(R Z5716 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3198,Z6664,Z3198,Z3198⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4494,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1569 29),Z5371,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7266,(R u1 Z45 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4809 u56 56) u120 120),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z6146,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z289,(R Z4011 u100 100),Z7589,Z289⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5204 u56 56) u120 120),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u99 Z2235 99),(R (R Z5621 u56 56) u120 120),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3035,Z6442,Z3035,Z3035⟩⟩,⟨⟨(R u14 Z476 14),Z4351,(R Z7852 u64 64),(R u14 Z476 14)⟩,⟨(R u29 Z1469 29),Z5305,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),Z5741,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3244,(R Z6708 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4539 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5404 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2605 113),Z5868,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R Z6906 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R Z7345 u92 92),(R u65 Z117 65)⟩,⟨(R u24 Z1099 24),Z4836,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2019 103),Z5525,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2967,Z6210,Z2967,Z2967⟩⟩,⟨⟨(R Z325 u39 39),Z4190,(R Z7706 u92 92),(R Z325 u39 39)⟩,⟨Z1317,Z5223,Z1317,Z1317⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5656,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3055 44),(R Z6524 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z531,Z4397,Z531,Z531⟩,⟨(R u93 Z1496 93),(R Z5330 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R Z5771 u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3311 u120 120),Z6759,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z901,Z4615,Z901,Z901⟩,⟨Z1758,Z5426,Z1758,Z1758⟩,⟨(R Z2676 u120 120),(R Z5986 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3506,Z6966,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3847,(R Z7495 u82 82),(R u76 Z172 76)⟩,⟨(R u24 Z1149 24),Z4856,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2110 109),Z5570,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2988,(R Z6292 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z357,(R (R Z4238 u56 56) u120 120),Z7743,Z357⟩,⟨Z1363,Z5247,Z1363,Z1363⟩,⟨(R u109 Z2326 109),Z5693,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6566 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z554,Z4450,Z554,Z554⟩,⟨(R u93 Z1528 93),Z5351,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z5802,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩,⟨⟨Z971,(R (R Z4694 u56 56) u120 120),Z971,Z971⟩,⟨(R u44 Z1835 44),Z5448,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2742,(R Z6026 u64 64),Z2742,Z2742⟩,⟨Z3585,Z7045,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42261 ok42261)
