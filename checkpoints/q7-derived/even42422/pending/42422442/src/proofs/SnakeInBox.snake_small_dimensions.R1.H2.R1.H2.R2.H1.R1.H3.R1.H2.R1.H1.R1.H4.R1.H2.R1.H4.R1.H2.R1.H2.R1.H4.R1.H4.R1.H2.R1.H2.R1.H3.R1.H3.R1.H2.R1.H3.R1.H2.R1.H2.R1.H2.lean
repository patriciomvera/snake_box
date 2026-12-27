import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 131955086458956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 1130512368053829652) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211025) (lf 8707691946493453205524) (lf 7584211025) (lf 7584211025))) (node (node (lf 11476770955) (lf 131952334995484) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 9298239963929923944478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272585) (lf 1062946279485440048) (lf 6510272585) (lf 6510272585)) (node (lf 9298276040562678857908) (lf 9076861023945032040484) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 819742003734659206) (lf 1135012667535679552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11584834534455200006170) (lf 7896107283534492270646) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 827459) (lf 8707493781512778776584) (lf 827459) (lf 827459)) (lf 1024113)) (node (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369576581) (lf 1044920334828765192) (lf 15369576581) (lf 15369576581)) (node (lf 16712016103) (lf 9076473701182937939980) (lf 16712016103) (lf 16712016103)) (lf 3457327))) (node (node (node (lf 729663413244969092) (lf 1335324) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 96218744414351) (lf 136353804124246) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771784) (lf 891797948437413910) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192107185) (lf 7674584207470803320854) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828891447050372) (lf 1116982328389730334) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 963864884029276204) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413)) (node (lf 1117028513516142774) (lf 8707908146763358076998) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1269787) (lf 1008922875703066708) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 8855337980866691924032) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 6493992579054663139336) (lf 7315726437) (lf 7315726437)) (lf 7584096321)) (node (node (lf 12416508041) (lf 116559910174766) (lf 12416508041) (lf 12416508041)) (node (lf 126458200129735) (lf 792718755963994124) (lf 126458200129735) (lf 126458200129735)) (node (lf 9224444023324234301610) (lf 8707655913298387664908) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473723))) (node (node (node (lf 1220741) (lf 13691543628) (lf 1220741) (lf 1220741)) (node (lf 1369155863667154990) (lf 900825483422728220) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16309182611) (lf 1130504672546062372) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 9076870023447705403414) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 9150404811357684154414) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1130531063778312272) (lf 6510321693) (lf 6510321693)) (lf 991349)) (node (node (lf 12819095703) (lf 1135043453861691459) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 1117004865827618892) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8781478916191355863048) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 1044936279761125512) (lf 138550545711156) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027399367) (lf 1107970729880502284) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091565) (lf 6051198666989325418510) (lf 139104396091565) (lf 139104396091565)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 89620801110044) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 783713201815928862) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1130517866820010022) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 8707691955289546227748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 918834390481076278) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 7084369478396991160372) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 1130534364192292972) (lf 778327) (lf 778327)) (lf 136905708339384)) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 6789041407241773760524) (lf 16040911015) (lf 16040911015)) (lf 3490079)) (node (node (lf 33538124849165) (lf 123158187999296) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 1062934733740933134) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 8707601871202370748430) (lf 7449731119) (lf 7449731119)) (lf 3195235)))) (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 14362001486) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 1062934734143586324) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 9076689878363098628116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 774708756708950046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 7379508371979579588652) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967253) (lf 1098975076504469552) (lf 8120967253) (lf 8120967253)) (node (lf 66528440148023) (lf 8707691961886615994416) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851398) (lf 963880277192015939) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548443) (lf 1080963973643878454) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 5534689829625983565832) (lf 1892581) (lf 1892581)) (lf 991329)) (node (node (lf 12282290311) (lf 116559775957036) (lf 12282290311) (lf 12282290311)) (node (lf 116561924391044) (lf 1071941932593037320) (lf 116561924391044) (lf 116561924391044)) (node (lf 136905372803273) (lf 7305649320498383061004) (lf 136905372803273) (lf 136905372803273)) (lf 3244337))) (node (node (node (lf 2483101701) (lf 11544059948) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 138553498501216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 1044920335768289302) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 9076545764274534137878) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961448981879698046982) (lf 783720904101576748) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508503) (lf 9150593961442522431532) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 1130517868967493702) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 9076843033735778336848) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 1135023662652096579) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7822338331533634011208) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 6494001586253917896712) (lf 7315693605) (lf 7315693605)) (lf 3219847)) (node (node (lf 11879620745) (lf 136351119769646) (lf 11879620745) (lf 11879620745)) (node (lf 126458200121478) (lf 891797947766325260) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129722466349) (lf 8560117989505461846028) (lf 62129722466349) (lf 62129722466349)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 14228414548) (lf 1543577607) (lf 1543577607)) (node (lf 132503030849709) (lf 954875276826345500) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443416787) (lf 1130517866685792292) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 7674593222366639472676) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 1116988376039227438) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9298059828740921819182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 1130534362313244752) (lf 8389369933) (lf 8389369933)) (lf 991337)) (node (node (lf 15101075615) (lf 12080021532) (lf 15101075615) (lf 15101075615)) (node (lf 4228309039) (lf 9150666036628746534988) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 8707754990291166740488) (lf 7047274535) (lf 7047274535)) (lf 3244303)) (node (node (lf 3154485291) (lf 12214452278) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614601) (lf 738675560569667598) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127393965) (lf 8559955861018387841038) (lf 139104127393965) (lf 139104127393965)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 100066497314844) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 1130533259983028262) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028053) (lf 7674737337554715590692) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080563219) (lf 1008906383028650038) (lf 2080563219) (lf 2080563219)) (node (lf 12416639157) (lf 7527172400960118521908) (lf 12416639157) (lf 12416639157)) (node (lf 778271) (lf 1108015261108060268) (lf 778271) (lf 778271)) (lf 2056427)) (node (node (lf 10773348927598900822020) (lf 109961766567966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575601) (lf 1130485978969063432) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266164902) (lf 8707502790911056789516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)) (node (node (lf 130303739125925) (lf 112163608428616) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 1107970730014720014) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957436268774) (lf 9076861011850404134926) (lf 131957436268774) (lf 131957436268774)) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 61027123585063) (lf 16912449614) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 1130538756333289492) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 9076843000750429503508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 42334217805837) (lf 900809546275553310) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460757) (lf 7379562415175108132908) (lf 134702859460757) (lf 134702859460757)) (node (lf 794697) (lf 891813891691561016) (lf 794697) (lf 794697)) (node (lf 136905775538391) (lf 9002902917461288992816) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 188437) (lf 954875282128011340) (lf 188437) (lf 188437)) (node (lf 1564827) (lf 8855401025763917086774) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 8707529810309797806088) (lf 1925351) (lf 1925351)) (lf 794689)) (node (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1107970729612066824) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 9002749775282748817420) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 900806791724777500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131956429430988) (lf 1071941933532561430) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587536) (lf 9076590800270807924758) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96217938911367) (lf 94568939372588) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 9150395804158429397038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 1130533262130511942) (lf 1728667) (lf 1728667)) (node (lf 8121147509) (lf 9076897090125446414440) (lf 8121147509) (lf 8121147509))) (node (node (lf 10478164998020038606868) (lf 1080987066810892384) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 8265105225299742343240) (lf 8389107757) (lf 8389107757)) (node (lf 1908965) (lf 7305703361494888349704) (lf 1908965) (lf 1908965)) (lf 3514795)) (node (node (lf 15637717129) (lf 109963242962996) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453641) (lf 1044920335097200652) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873101) (lf 8560181039900245147660) (lf 132507057873101) (lf 132507057873101)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 15033720928) (lf 2617368583) (lf 2617368583)) (node (lf 12953460909) (lf 138546787237916) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206549) (lf 1071946881670430756) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867061) (lf 7674638258362913259556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190509587) (lf 864790088998453300) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 963865983540903982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037)) (lf 136905775554793)) (node (node (lf 15033958558) (lf 13690830876) (lf 15033958558) (lf 15033958558)) (node (lf 516143) (lf 1080981565829988430) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 9076734907762302648328) (lf 7986798631) (lf 7986798631)) (lf 3440925)) (node (node (lf 11745452171) (lf 131953610063926) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 1130500273023090702) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368015970476) (lf 8707538820807587446798) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359067))) (node (node (node (lf 1122313) (lf 109955995164700) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 8855337962174994251806) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951430) (lf 828759098861748272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641074869) (lf 9002902910864219226148) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 30238650327059) (lf 954868679756505152) (lf 30238650327059) (lf 30238650327059)) (node (lf 16711622839) (lf 1135006070466002996) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1130538762775740532) (lf 1843297) (lf 1843297)) (lf 1139548161054703836)) (node (node (lf 125906229502117) (lf 117658348077086) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 792718755695558664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13282160193960349040712) (lf 6493920523659648335884) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211559)) (node (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480331) (lf 1130493676355878932) (lf 15906480331) (lf 15906480331)) (node (lf 131957436235950) (lf 7305649324896429572116) (lf 131957436235950) (lf 131957436235950)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 136353669906516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 792718756635082774) (lf 62128917192783) (lf 62128917192783)) (node (lf 7583965233) (lf 6125057705276382412822) (lf 7583965233) (lf 7583965233))) (node (node (lf 94567463469188) (lf 954852741804097566) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424759956) (lf 7527172396562072010796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 1130531062167699512) (lf 778333) (lf 778333)) (node (lf 136905775308983) (lf 9076734934150581715000) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3825377289) (lf 1117004868713644108) (lf 3825377289) (lf 3825377289)) (node (lf 2056371) (lf 900825483825446976) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 6789077433839769534472) (lf 1925283) (lf 1925283)) (lf 8389533761)) (node (node (lf 15637733541) (lf 105564793733166) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 698140415009931276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 8707610877302113878028) (lf 15906726091) (lf 15906726091)) (lf 3506487))) (node (node (node (lf 10000375941) (lf 12885450816) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446959) (lf 1116988373152940060) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 747687708499165220) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 9076734915458884042774) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 95668115988618) (lf 1116987273641484332) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 819750794927980590) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1130537660177088582) (lf 1810525) (lf 1810525)) (lf 8121147497)) (node (node (lf 10551816850382935736334) (lf 1117024657037197379) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 9298276015816687157320) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 9002803816279254106120) (lf 15906676901) (lf 15906676901)) (lf 3227913)) (node (node (lf 15637880969) (lf 117659824472116) (lf 15637880969) (lf 15637880969)) (node (lf 7047094345) (lf 1071941932861472780) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091621) (lf 9076842996352382992396) (lf 139104396091621) (lf 139104396091621)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (node (lf 1080969475564880044) (lf 7527046288075924013086) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839151175) (lf 1130504672680280102) (lf 5839151175) (lf 5839151175)) (node (lf 112434528969722038816768052) (lf 9076590807967389319204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 1080962877555081268) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 8855401021365870575662) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353229) (lf 1099005862830047336) (lf 16980353229) (lf 16980353229)) (lf 136905708437736)) (node (node (lf 1351843) (lf 15033171996) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 9298276022413756923988) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 9076861008551869251592) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1130512367651176462) (lf 15772262603) (lf 15772262603)) (node (lf 7584211023) (lf 6789140487533087719438) (lf 7584211023) (lf 7584211023)) (lf 3539291))) (node (node (node (lf 109960357789828) (lf 116553870237724) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 9298077834343338311710) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 936845489918836784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513076) (lf 9002947946860493013028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118208171532435) (lf 1080969471201927232) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095056) (lf 6124949611188743929864) (lf 123709958095056) (lf 123709958095056)) (lf 9335178535360133824700)) (node (node (lf 10846928735012479320070) (lf 138549069316126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295867593) (lf 891797947497889800) (lf 14295867593) (lf 14295867593)) (node (lf 136905372803303) (lf 6124994649384040972300) (lf 136905372803303) (lf 136905372803303)) (lf 3326247)) (node (node (lf 8707709976289488486564) (lf 13690847308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1130500273425743892) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946225) (lf 7305703368091958116372) (lf 62129856946225) (lf 62129856946225)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 936833944576983060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210993) (lf 8781478922788425629716) (lf 7584210993) (lf 7584210993))) (node (node (lf 13624254603) (lf 136347495456796) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 6715398563727063498796) (lf 101716973740181) (lf 101716973740181)) (node (lf 794711) (lf 1130533260654116912) (lf 794711) (lf 794711)) (node (lf 2023543) (lf 7305703377987562766374) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 918844280247222339) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 8265042165009354391606) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 8781280757807751200776) (lf 827427) (lf 827427)) (lf 1024097)) (node (node (lf 12282355879) (lf 109962706092076) (lf 12282355879) (lf 12282355879)) (node (lf 15369674957) (lf 1130531058946473992) (lf 15369674957) (lf 15369674957)) (node (lf 136905372803301) (lf 6125057699778824273932) (lf 136905372803301) (lf 136905372803301)) (lf 3506479))) (node (node (node (lf 1089541) (lf 548892) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 138552827412566) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 1130512368188047382) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192074449) (lf 8560027923010472411158) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112161729912964) (lf 1116979577060089886) (lf 112161729912964) (lf 112161729912964)) (node (lf 34638441930791) (lf 1080958476085739564) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 1130537659237564472) (lf 1810587) (lf 1810587)) (node (lf 1117028513516011702) (lf 9076843028238220197958) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 237595) (lf 1117009266760155220) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 9150485886046581620800) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349)) (lf 3162371)) (node (node (lf 15637880999) (lf 117659421818926) (lf 15637880999) (lf 15637880999)) (node (lf 117661167575174) (lf 1130500272888872972) (lf 117661167575174) (lf 117661167575174)) (node (lf 1941613) (lf 9002803818478277361676) (lf 1941613) (lf 1941613)) (lf 3506491))) (node (node (node (lf 1351813) (lf 13690830915) (lf 1351813) (lf 1351813)) (node (lf 1369155863667154988) (lf 954873077803057180) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1089988771796639890) (lf 891802896575283236) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662547) (lf 6494001601647080685604) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 918829992434565166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322647) (lf 9297978763947629002798) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241820749) (lf 1062963871671484496) (lf 6241820749) (lf 6241820749)) (lf 8121131065)) (node (node (lf 14966579351) (lf 10603446300) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 1135019264605536332) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 9076626821371245559816) (lf 7449944167) (lf 7449944167)) (lf 3244301)) (node (node (lf 1044936280432230536) (lf 105565330604086) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15638012103) (lf 1130538755796418572) (lf 15638012103) (lf 15638012103)) (node (lf 132507057627309) (lf 6493920524759159963662) (lf 132507057627309) (lf 132507057627309)) (lf 3408207))) (node (node (node (lf 10134610055) (lf 94568939094044) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 7379508364282998194206) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164807) (lf 1044926383417786406) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 8781478931584518651940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 918834384642531382) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639541) (lf 9150404814656219037748) (lf 8120639541) (lf 8120639541)) (node (lf 6376054815) (lf 1099008061853302892) (lf 6376054815) (lf 6376054815)) (lf 136905574121656)) (node (node (lf 10773132750418740527108) (lf 95668115193886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362543153) (lf 698136016694919176) (lf 4362543153) (lf 4362543153)) (node (lf 16577781959) (lf 7305550241306580729868) (lf 16577781959) (lf 16577781959)) (lf 3522847)) (node (node (lf 59926403915789) (lf 131954281152576) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802504266) (lf 1071941932995690510) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110620845065368920025317422) (lf 8781388847497343172622) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 15033172046) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 1071941933398343700) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695729) (lf 8781587009179482718228) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 794709) (lf 1130537658700693552) (lf 794709) (lf 794709)) (node (lf 65428660084791) (lf 7674737344151785357360) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7896026205551422750854) (lf 1080973872671359048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 1135007169977630774) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 6051198663690790535176) (lf 1925349) (lf 1925349)) (lf 991297)) (node (node (lf 15503646887) (lf 117659287601196) (lf 15503646887) (lf 15503646887)) (node (lf 125358017413252) (lf 1130534357481406472) (lf 125358017413252) (lf 125358017413252)) (node (lf 16712081641) (lf 7674584201973245181964) (lf 16712081641) (lf 16712081641)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 11543273516) (lf 1409392645) (lf 1409392645)) (node (lf 8781442908838841073806) (lf 136355548954736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 1130531059885998102) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 6789194535126662774806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961593097067773902854) (lf 810742501865848876) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 65424633258023) (lf 9298167914032467279916) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 1044943975603830854) (lf 1826971) (lf 1826971)) (node (lf 2039929) (lf 9076861048134287851600) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 1117010366271782998) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 1135017065582280776) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 7305658325498614562824) (lf 7852564517) (lf 7852564517)) (lf 3293443)) (node (node (lf 15637815461) (lf 138550143057966) (lf 15637815461) (lf 15637815461)) (node (lf 1646665) (lf 1130512367516958732) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 8707691942095406694412) (lf 68726792233005) (lf 68726792233005)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 14227767363) (lf 2617319431) (lf 2617319431)) (node (lf 12953460911) (lf 1117004865827602460) (lf 12953460911) (lf 12953460911)) (node (lf 14295916693) (lf 1044925283906158628) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056519836713138) (lf 8560036937906308562980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8855355985369596788782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 1098992668690514000) (lf 6241755165) (lf 6241755165)) (lf 8121032761)) (node (node (lf 1573022) (lf 12214255644) (lf 1573022) (lf 1573022)) (node (lf 4228309023) (lf 9298239989218691383372) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 9076689871766028861448) (lf 7449927751) (lf 7449927751)) (lf 3424531)) (node (node (lf 11745468587) (lf 116560447045686) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 747682759824424974) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368016167116) (lf 8781316789903305113614) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293521))) (node (node (node (lf 13355901063) (lf 100060054863900) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 7822320294045380313118) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1071947981182058534) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104933028021) (lf 8560181053094384680996) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691241495) (lf 1116992774085738550) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297269) (lf 7822320306140008218676) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321431) (lf 1130538762238869612) (lf 15101321431) (lf 15101321431)) (lf 2072701)) (node (node (lf 12148121765) (lf 112160789856286) (lf 12148121765) (lf 12148121765)) (node (lf 12953559225) (lf 738675560167014408) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 8781289767206029213708) (lf 1908841) (lf 1908841)) (lf 3260709)) (node (node (lf 97318390243469) (lf 13422411848) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 1130538755930636302) (lf 14027432139) (lf 14027432139)) (node (lf 1080995317913796782) (lf 6789077440436839301140) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 61026049777679) (lf 117661971955796) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 738675561106538518) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161873) (lf 9003074038853966594068) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652997285959254020) (lf 900806791725080606) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322458773) (lf 7822284272944942678060) (lf 134702322458773) (lf 134702322458773)) (node (lf 991329) (lf 1130512370469748792) (lf 991329) (lf 991329)) (node (lf 136905775538359) (lf 9076689893756261417008) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3825393673) (lf 954875276826345539) (lf 3825393673) (lf 3825393673)) (node (lf 2056383) (lf 9150548930943806783542) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 8781316786604770230280) (lf 1990887) (lf 1990887)) (lf 8389599345)) (node (node (lf 11879637157) (lf 138550008840236) (lf 11879637157) (lf 11879637157)) (node (lf 47834058006599) (lf 1130538755527983112) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 6494001588452941152268) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 810742494416699420) (lf 1450033) (lf 1450033)) (node (lf 131956429430984) (lf 1130534358420930582) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587504) (lf 7305739397988488773654) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 783713206178758790) (lf 1008900885470511148) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 9297969756748374245422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 1071965573368102982) (lf 2056395) (lf 2056395)) (node (lf 66528440393785) (lf 9076870070726705397868) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164998020038606860) (lf 1117015863829921888) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 9150548940839411433544) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 7674638242969750470664) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 12416589961) (lf 112162266251316) (lf 12416589961) (lf 12416589961)) (node (lf 7047028807) (lf 1130531059214909452) (lf 7047028807) (lf 7047028807)) (node (lf 132507057873069) (lf 8707754992490189996044) (lf 132507057873069) (lf 132507057873069)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 15033172035) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 1117009263874179100) (lf 16174686381) (lf 16174686381)) (node (lf 16443416725) (lf 1130537657895387172) (lf 16443416725) (lf 16443416725)) (node (lf 66528305913909) (lf 8560081973902582349860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3557007381) (lf 918833290969448500) (lf 3557007381) (lf 3557007381)) (node (lf 1515577) (lf 1116988373153202222) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1130533264412213352) (lf 16980386013) (lf 16980386013)) (lf 136905775554745)) (node (node (lf 1835200) (lf 639004) (lf 1835200) (lf 1835200)) (node (lf 516127) (lf 1117024657037197390) (lf 516127) (lf 516127)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663)) (lf 3473693)) (node (node (lf 15772016811) (lf 136351656640566) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 828747553117241358) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298226494919463764140) (lf 9076473702282449567758) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391835))) (node (node (node (lf 1188989884648439812) (lf 112155286855708) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917328870719638) (lf 1130504673351368752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461493) (lf 8560226089090658467876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832446984211) (lf 963875879145463872) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526453) (lf 9150539922645040398388) (lf 12953526453) (lf 12953526453)) (node (lf 794705) (lf 5239505895649074839560) (lf 794705) (lf 794705)) (lf 1139548161054703804)) (node (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1130500272620437512) (lf 581699) (lf 581699)) (node (lf 13282196222757368004680) (lf 6789068428839538032652) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227943)) (node (node (lf 130304812884133) (lf 131954818023496) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 747682760227078164) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877742) (lf 7674584206371291693076) (lf 131407344877742) (lf 131407344877742)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 138552693194836) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418185) (lf 1130500273559961622) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225344864161882050265136) (lf 6493992586751244533782) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 112159649513604) (lf 963859941058854942) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002839869819446395028) (lf 900814488709169196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 1062950677531951160) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 135805995245751) (lf 9076861034940148318264) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 172041) (lf 1117004865827602499) (lf 172041) (lf 172041)) (node (lf 1400987) (lf 7822320312737077985344) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 7305586267904576503816) (lf 1990819) (lf 1990819)) (lf 8121098337)) (node (node (lf 12416589991) (lf 109962840309806) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 738675560435449868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 6789194529629104635916) (lf 15906726059) (lf 15906726059)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 13422362659) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 1135002771930857500) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309199059) (lf 792723704772952100) (lf 16309199059) (lf 16309199059)) (node (lf 1085497268139327664) (lf 8707908120375079010326) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 95668115988614) (lf 1135001675037114412) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1107994370387132486) (lf 6510321749) (lf 6510321749)) (lf 66528440295481)) (node (node (lf 10551960982613777399830) (lf 1135039058432458864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 954875276826361932) (lf 12685058221) (lf 12685058221)) (node (lf 2007269) (lf 9076590792574226530312) (lf 2007269) (lf 2007269)) (lf 3293449)) (node (node (lf 828759099600830600) (lf 123157382692916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416009) (lf 1130534357749841932) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823949) (lf 9003074034455920082956) (lf 132507057823949) (lf 132507057823949)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 891803996086911014) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028083) (lf 7305739405685070168100) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966046916740) (lf 1116991674574110772) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543159) (lf 9150666020136072118318) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 1108013062084804712) (lf 1826911) (lf 1826911)) (lf 1121531563521933496)) (node (node (lf 1368227) (lf 16107044892) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9150593984532266614870) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 5460875833932270125068) (lf 15638257831) (lf 15638257831)) (lf 3408159)) (node (node (lf 26941055082509) (lf 12885540928) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 936833944174329870) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 7305649321597894688782) (lf 7584210991) (lf 7584210991)) (lf 3318163))) (node (node (node (lf 1138699) (lf 117653516083228) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 963857187447881758) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1130517867491098672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618382004) (lf 9076734923155465437220) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100615985488007) (lf 1116998271643877440) (lf 100615985488007) (lf 100615985488007)) (node (lf 1116998273120780468) (lf 9150449851752004452406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 843877) (lf 6493884492663606050824) (lf 843877) (lf 843877)) (lf 974959)) (node (node (lf 10847144912193109418018) (lf 95669054717996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15369609417) (lf 1130512367248523272) (lf 15369609417) (lf 15369609417)) (node (lf 132506789404873) (lf 6493929530858903093260) (lf 132506789404873) (lf 132506789404873)) (lf 3375405)) (node (node (lf 8707655931444491223180) (lf 116561923440716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611405) (lf 828747553519894548) (lf 15906611405) (lf 15906611405)) (node (lf 7584211049) (lf 7674638249566820237332) (lf 7584211049) (lf 7584211049)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 138552156323916) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 1044920335634071572) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856716849) (lf 9002839851673342902292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13624270987) (lf 138549404860444) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 9150368781461153497132) (lf 99517816152213) (lf 99517816152213)) (node (lf 712777) (lf 1071953478740197424) (lf 712777) (lf 712777)) (node (lf 8121147479) (lf 8707908129171172032550) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386419851410) (lf 109962102161480) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 9150485880549023481910) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 9076428662987640897544) (lf 843843) (lf 843843)) (lf 1024065)) (node (node (lf 11745419399) (lf 112161729380396) (lf 11745419399) (lf 11745419399)) (node (lf 14295867525) (lf 1062934733338279944) (lf 14295867525) (lf 14295867525)) (node (lf 16175145189) (lf 6493992581253686394892) (lf 16175145189) (lf 16175145189)) (lf 3178801))) (node (node (node (lf 872488965) (lf 10940039198) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 936833944711200790) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 9076536757075279380502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1135001672419491884) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1130538758749208632) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 9076861042636729712710) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 253979) (lf 1117009263874179139) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 9298059838636526469184) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 15637733513) (lf 123156980039726) (lf 15637733513) (lf 15637733513)) (node (lf 126457260597382) (lf 828747552983023628) (lf 126457260597382) (lf 126457260597382)) (node (lf 68727060930637) (lf 9076590794773249785868) (lf 68727060930637) (lf 68727060930637)) (lf 3522875))) (node (node (node (lf 1105927) (lf 1335374) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 1008916274136809500) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 6789149506826970382372) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 7379562416274619760686) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1130533262801600592) (lf 8389369941) (lf 8389369941)) (lf 8121131113)) (node (node (lf 122606218043535) (lf 11543085084) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 8855392030659290234956) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 7674737322161552801800) (lf 7986815079) (lf 7986815079)) (lf 3162383)) (node (node (lf 1044936280432214152) (lf 109963377180726) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490512009) (lf 698140415144149006) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590605) (lf 6789068429939049660430) (lf 139104127590605) (lf 139104127590605)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 95668450738204) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 7379517371482252951582) (lf 16308936883) (lf 16308936883)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706483601589) (lf 9002839860469435924516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 116560313360516) (lf 954863187500105782) (lf 116560313360516) (lf 116560313360516)) (node (lf 8120705081) (lf 7379562419573154644020) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 1130537662727225452) (lf 778319) (lf 778319)) (lf 2072827)) (node (node (lf 10773348927599370608674) (lf 98966650126366) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 1130481580922486792) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 7674485122781442850828) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 90673421238059478307651596) (lf 136352327729216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249052440094493458444) (lf 1130534357884059662) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090799) (lf 9076536752677232869390) (lf 132507192090799) (lf 132507192090799)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 16107044942) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 1130534358286712852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194641) (lf 8707908119275567382548) (lf 7584194641) (lf 7584194641))) (node (node (lf 24740957888523) (lf 810737553727979550) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025301) (lf 7822230229749414133804) (lf 134702591025301) (lf 134702591025301)) (node (lf 696393) (lf 1107982275759226928) (lf 696393) (lf 696393)) (node (lf 7986667575) (lf 8707755012281399296048) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675913) (lf 1117002666804314179) (lf 1543675913) (lf 1543675913)) (node (lf 1564851) (lf 9150539923744552026166) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 6789068426640514777096) (lf 1990885) (lf 1990885)) (lf 925793)) (node (node (lf 15503515783) (lf 123156845821996) (lf 15503515783) (lf 15503515783)) (node (lf 125358554284164) (lf 1098963530357309448) (lf 125358554284164) (lf 125358554284164)) (node (lf 16175145161) (lf 8560027917512914272268) (lf 16175145161) (lf 16175145161)) (lf 3326257))) (node (node (node (lf 2483134469) (lf 11678277678) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651726) (lf 138554572243056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329734856) (lf 1062934734277804054) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057660081) (lf 8707655918795945803798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593105863866925062) (lf 864785690951942188) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424633159703) (lf 9150666019036560490540) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1130531063107223622) (lf 1728715) (lf 1728715)) (node (lf 8121147509) (lf 9003074085033454960744) (lf 8121147509) (lf 8121147509))) (node (node (lf 10478020865789331144716) (lf 1117010363385823299) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 8855392028460266979400) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733)) (lf 3326211)) (node (node (lf 12416491657) (lf 100067638165556) (lf 12416491657) (lf 12416491657)) (node (lf 5436416071) (lf 936833944040112140) (lf 5436416071) (lf 5436416071)) (node (lf 110016824881924623630630956) (lf 9002839847275296391180) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (node (lf 16174686383) (lf 1135019264605519900) (lf 16174686383) (lf 16174686383)) (node (lf 16443482325) (lf 1062939682415673380) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 6789194542823244169252) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1135002771931029550) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 9150503890549486485550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 1130537660848177232) (lf 8389369885) (lf 8389369885)) (lf 991289)) (node (node (lf 1835166) (lf 12885426204) (lf 1835166) (lf 1835166)) (node (lf 516151) (lf 9298276018015710412876) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719)) (lf 3375389)) (node (node (lf 11611234443) (lf 117659958689846) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1130494775464869902) (lf 15638077641) (lf 15638077641)) (node (lf 9298240007368016167084) (lf 6051207674188580175886) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342673))) (node (node (node (lf 13356032135) (lf 105557613084700) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 7896107270340352737310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068439) (lf 1130534359494672422) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641205973) (lf 8707755005684329529380) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838725143) (lf 1135007172595253302) (lf 5838725143) (lf 5838725143)) (node (lf 12953526455) (lf 7896107282434980642868) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 1130537662861443182) (lf 15101321375) (lf 15101321375)) (lf 8389566573)) (node (node (lf 11611185285) (lf 10603839518) (lf 11611185285) (lf 11611185285)) (node (lf 12953559217) (lf 747682759421771784) (lf 12953559217) (lf 12953559217)) (node (lf 108807751488355205487820872) (lf 5534689831825006821388) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309861)) (node (node (lf 130304007577765) (lf 116561655005256) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 698140415546802196) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080995317913796782) (lf 6125057704176870785044) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 123159530176596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 747682760361295894) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161841) (lf 9076861015148939018260) (lf 7584161841) (lf 7584161841))) (node (node (lf 9887797112474035109892) (lf 918823944785068062) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6936804533563976614036) (lf 8855301941074556616748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 991305) (lf 936849887965347896) (lf 991305) (lf 991305)) (node (lf 136905775440087) (lf 9076861030542101807152) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 188425) (lf 1008918477656555596) (lf 188425) (lf 188425)) (node (lf 1466539) (lf 9298239977124063477814) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 9076464691784659927048) (lf 1892515) (lf 1892515)) (lf 8389599329)) (node (node (lf 12416508069) (lf 98967723868206) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848834) (lf 698136016963354636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 7305658327697637818380) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 900814488306286620) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898653896) (lf 1107970730551590934) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8892402629997261095088) (lf 9076626829067826954262) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 86871016292486) (lf 1080958479508570156) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 7084369475098456277038) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 1130534361642156102) (lf 1663131) (lf 1663131)) (node (lf 8121147497) (lf 9076897092324469669996) (lf 8121147497) (lf 8121147497))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 9150593976835685220424) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 8707655911099364409352) (lf 16443613413) (lf 16443613413)) (lf 3178761)) (node (node (lf 15637881009) (lf 12080234548) (lf 15637881009) (lf 15637881009)) (node (lf 4899528713) (lf 1062934733606715404) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639757) (lf 8707908114877520871436) (lf 139104127639757) (lf 139104127639757)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 16107462768) (lf 2617434119) (lf 2617434119)) (node (lf 132504104607917) (lf 1117024657037197340) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 792724804284579878) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 8781442902787499622436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704491029) (lf 954862087988478004) (lf 5704491029) (lf 5704491029)) (node (lf 35737953558581) (lf 8855392014166615818286) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 1071984265065775208) (lf 14832804045) (lf 14832804045)) (lf 136905775456441)) (node (node (lf 303139) (lf 14227767324) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 9150666041026793046100) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 9076842994153359736840) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 1130504671069667342) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007367613317292) (lf 6125057700878335901710) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473755))) (node (node (node (lf 13490004103) (lf 10939383836) (lf 13490004103) (lf 13490004103)) (node (lf 31339638464533) (lf 918821190637289502) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 891809493645049904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664330421) (lf 8707800041680603316260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 1008911880586788928) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184565) (lf 9298113875234985246772) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321425) (lf 5460866824533992112136) (lf 15101321425) (lf 15101321425)) (lf 1139548161054572732)) (node (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 828747552714588168) (lf 614467) (lf 614467)) (node (lf 13282196226605860044872) (lf 8559955859918876213260) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3260711)) (node (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 1130494775867523092) (lf 15906513101) (lf 15906513101)) (node (lf 1974385) (lf 8560027921910960783380) (lf 1974385) (lf 1974385)) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 123159664394326) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 828747553654112278) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 6789140491931134230550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 7822320301741961707564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1130533261190987832) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 8560226107782356140102) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 466965) (lf 1135019264605519939) (lf 466965) (lf 466965)) (node (lf 2056363) (lf 7896107289032050409536) (lf 2056363) (lf 2056363)) (node (lf 1089999768121016482) (lf 8707538817509052563464) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 8121098305)) (node (node (lf 11879637129) (lf 112161863598126) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 1130493675819008012) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 7305703363693911605260) (lf 16040943819) (lf 16040943819)) (lf 3391803))) (node (node (node (lf 1155205) (lf 13423108168) (lf 1155205) (lf 1155205)) (node (lf 1369129474381430828) (lf 900818886352863260) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309215443) (lf 1130500274499485732) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 9076843001849941131286) (lf 1990771) (lf 1990771))) (node (node (lf 783713206178758790) (lf 1135001672419401772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 8264961095818015064110) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1130538759688732742) (lf 6510321741) (lf 6510321741)) (lf 8121147449)) (node (node (lf 10551960982613777399822) (lf 1135039055815114819) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 963882476215320652) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 7305739390291907379208) (lf 16443547813) (lf 16443547813)) (lf 3326217)) (node (node (lf 1044936280432230564) (lf 131953475846196) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 1098963530625744908) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 9076861010750892507148) (lf 132507057823917) (lf 132507057823917)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 8855211861385427648542) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 1130512369261789222) (lf 5839052823) (lf 5839052823)) (node (lf 136905641320661) (lf 7674674287159932289060) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558232961156) (lf 1135006073083625524) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023607) (lf 9298239972726016966702) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510338127) (lf 1130538761970434152) (lf 6510338127) (lf 6510338127)) (lf 136905708437688)) (node (node (lf 1400995) (lf 16643981340) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 9298276037806919712880) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 5534662810227242549260) (lf 16577847527) (lf 16577847527)) (lf 3440927)) (node (node (lf 59926672416805) (lf 116561118134336) (lf 59926672416805) (lf 59926672416805)) (node (lf 128656552321162) (lf 1044920335231418382) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129856700463) (lf 7674584203072756809742) (lf 62129856700463) (lf 62129856700463)) (lf 3514795))) (node (node (node (lf 1006739467) (lf 123156241842204) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 9150548917749667250206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510272597) (lf 1044931880975925296) (lf 6510272597) (lf 6510272597)) (node (lf 9150688575524852891828) (lf 8781695104366632828964) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118208171532423) (lf 1116998268757762112) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 900819986267308086) (lf 516147) (lf 516147)) (node (lf 876645) (lf 7305541231908302716936) (lf 876645) (lf 876645)) (lf 1720439936224313406)) (node (node (lf 10847144907794593103878) (lf 98967589650476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758963845) (lf 936833943771676680) (lf 13758963845) (lf 13758963845)) (node (lf 16175145191) (lf 6789077436038792790028) (lf 16175145191) (lf 16175145191)) (lf 3457325)) (node (node (lf 8707709976289488486540) (lf 117661435084876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832738445) (lf 1130504671472320532) (lf 14832738445) (lf 14832738445)) (node (lf 62129856913489) (lf 8560081965106489327636) (lf 62129856913489) (lf 62129856913489)) (lf 3277175))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 61026184060967) (lf 14227767374) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 1130531059751780372) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194665) (lf 8707754996888236507156) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624500363) (lf 138546787147804) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447573) (lf 9297942734051098345516) (lf 103916265447573) (lf 103916265447573)) (node (lf 991319) (lf 1130534360165761072) (lf 991319) (lf 991319)) (node (lf 8121147447) (lf 9076861025044543668262) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870385950048390) (lf 954873077803057219) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 9298059833138968330294) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 8707502788712033533960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 991345)) (node (node (lf 15503581351) (lf 11543363628) (lf 15503581351) (lf 15503581351)) (node (lf 125358554317000) (lf 1130533257969762312) (lf 125358554317000) (lf 125358554317000)) (node (lf 16712016101) (lf 6789140486433576091660) (lf 16712016101) (lf 16712016101)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 10603749406) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 136354475212896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 1130517865746268182) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 7305658333195195957270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43433863667727) (lf 1134993975838007326) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 9150539918246993887276) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 936857584546742342) (lf 1827019) (lf 1827019)) (node (lf 1117028512710705334) (lf 8707908152260916215888) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302683) (lf 1135023665269669972) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 9150539929242110165056) (lf 4362575901) (lf 4362575901)) (node (lf 7852630117) (lf 9076536749378697986056) (lf 7852630117) (lf 7852630117)) (lf 3195139)) (node (node (lf 12416589989) (lf 131953073193006) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575462789254) (lf 1130504670935449612) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68727060930605) (lf 7305739392490930634764) (lf 68727060930605) (lf 68727060930605)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 639043) (lf 1006706695) (lf 1006706695)) (node (lf 106114751783085) (lf 1135017065582231580) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433429) (lf 936838892849070116) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 7305658340891777351716) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8855337970971087274030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 1071971070926241872) (lf 6241820701) (lf 6241820701)) (lf 66528306077753)) (node (node (lf 8191210140077751713934) (lf 11677319196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532543) (lf 9150539935839179931724) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567)) (lf 3211535)) (node (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1130485979371716622) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 7674512145478718750734) (lf 139104127590573) (lf 139104127590573)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 98966985670684) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 9150404802561591132190) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 1062940781927301158) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028069) (lf 9076626836764408348708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 954863182198366262) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 9150449850652492824628) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 1108015258624950299) (lf 6375989279) (lf 6375989279)) (lf 2056435)) (node (node (lf 10773348923200854310916) (lf 100066161770526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575609) (lf 698140414741495816) (lf 12953575609) (lf 12953575609)) (node (lf 15503777959) (lf 8559928838321111941132) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 97318390292621) (lf 138551351017536) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 1098963530759962638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 8781478919489890746382) (lf 132507192058031) (lf 132507192058031)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 16643981390) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1130537656821645332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194609) (lf 9003056024455457079316) (lf 7584194609) (lf 7584194609))) (node (node (lf 42333143932939) (lf 819744752982736926) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 991317) (lf 1130538758212337712) (lf 991317) (lf 991317)) (node (lf 113038991888536552793096246) (lf 8781541988576371720240) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3825393685) (lf 112161125417036) (lf 3825393685) (lf 3825393685)) (node (lf 1564843) (lf 9298113876334496874550) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 8559955857719852957704) (lf 1876131) (lf 1876131)) (lf 925761)) (node (node (lf 127005875364007) (lf 131952938975276) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358554316932) (lf 1130537656016338952) (lf 125358554316932) (lf 125358554316932)) (node (lf 16712016073) (lf 8707601870102859120652) (lf 16712016073) (lf 16712016073)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 12080930868) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 138555109113976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131955422757064) (lf 1130533258909286422) (lf 131955422757064) (lf 131955422757064)) (node (lf 132506789224625) (lf 9002803823975835500566) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938911371) (lf 900814494413422636) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 9298239971626505338924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 1062958374113345606) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 9076861061328427384936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164980977407000588) (lf 1135024764781297750) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 9298113886230101524552) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 9076545756577952743432) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 15637880997) (lf 105565196386356) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874311) (lf 1130517865075179532) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091627) (lf 9076626823570268815372) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (node (lf 132504104607919) (lf 131948912164892) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832803989) (lf 1130533259848810532) (lf 14832803989) (lf 14832803989)) (node (lf 68727597867093) (lf 7305703376888051138596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946329107) (lf 819754099167117364) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651826838) (lf 9298077843139431333934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1130538760359821392) (lf 15101305045) (lf 15101305045)) (lf 8121032761)) (node (node (lf 15033958558) (lf 13422362652) (lf 15033958558) (lf 15033958558)) (node (lf 4228243487) (lf 1117009263874179150) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 8707800026287440527368) (lf 7986798663) (lf 7986798663)) (lf 3391773)) (node (node (lf 15772000427) (lf 123157516910646) (lf 15772000427) (lf 15772000427)) (node (lf 14027399305) (lf 792718756098211854) (lf 14027399305) (lf 14027399305)) (node (lf 8855504637150434525356) (lf 6789077437138304417806) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 109962102112284) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 8265042151815214858270) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205941) (lf 8781541981979301953572) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838921751) (lf 918839882200670272) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 9298059832039456702516) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038111) (lf 1130538762373087342) (lf 14967038111) (lf 14967038111)) (lf 14020088509751603462204)) (node (node (lf 12148056197) (lf 116558836432926) (lf 12148056197) (lf 12148056197)) (node (lf 12953526449) (lf 1130494775062216712) (lf 12953526449) (lf 12953526449)) (node (lf 13282196226605860044900) (lf 6051198665889813790732) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162407)) (node (node (lf 103915728511117) (lf 117661166649416) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 738675560972320788) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268718) (lf 6493992585651732906004) (lf 131957436268718) (lf 131957436268718)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 131955623329876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434573) (lf 1130494776001740822) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 9076897043945958047764) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797121270128132100) (lf 918821190502998046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 9298023798844391161900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449786155080) (lf 1130517868027969592) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440055) (lf 9076689898154307928120) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 466967) (lf 1080976068271767619) (lf 466967) (lf 466967)) (node (lf 1466523) (lf 7527172407557188288576) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 6124994647185017716744) (lf 1990891) (lf 1990891)) (lf 8389533793)) (node (node (lf 11208532105) (lf 100067235512366) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 698139315498287116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 8560036924712169029644) (lf 16040960235) (lf 16040960235)) (lf 3424567))) (node (node (node (lf 1122437) (lf 12886237248) (lf 1122437) (lf 1122437)) (node (lf 62125695688749) (lf 900815587817930780) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1130538756467507222) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 9076689879462610255894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95667109314694) (lf 1116987276527599660) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 7379517380278345973806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956932425629850) (lf 1098987171132375110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 991351)) (node (node (lf 1302559) (lf 1117024659922944112) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 9298239987019668127816) (lf 12953559213) (lf 12953559213)) (node (lf 1941733) (lf 8781442887394336833544) (lf 1941733) (lf 1941733)) (lf 3211529)) (node (node (lf 15637815433) (lf 116560312827956) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 1130533258238197772) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 9003056020057410568204) (lf 139104127639725) (lf 139104127639725)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (node (lf 16174817457) (lf 1135039055815114780) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 1130500274633703462) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 9002803831672416895012) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 9150539919346505515054) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 1130534363923857512) (lf 16980353237) (lf 16980353237)) (lf 136905641238713)) (node (node (lf 319523) (lf 14362001436) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 9298239993616737894484) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 9003074032256896827400) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 26941055131685) (lf 109964048269376) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 891797947900542990) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 6493992582353198022670) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 13490004101) (lf 116559171977244) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 8855355976573503766558) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 1130512369932877872) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618513108) (lf 8781587017975575740452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100615985488019) (lf 1080969474624847936) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 9298239976024551850036) (lf 16711622837) (lf 16711622837)) (node (lf 15101305041) (lf 5534653800828964536328) (lf 15101305041) (lf 15101305041)) (lf 1139548160517701820)) (node (node (lf 30239724199943) (lf 136350046027806) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 1130504670667014152) (lf 680003) (lf 680003)) (node (lf 13282196226605860028488) (lf 8707529812508821061644) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3309863)) (node (node (lf 6936768500368374268044) (lf 138551887888456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432077) (lf 792718756500865044) (lf 14027432077) (lf 14027432077)) (node (lf 62129856946281) (lf 8707601874500905631764) (lf 62129856946281) (lf 62129856946281)) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 109962102112323) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 131955757547606) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540220488) (lf 1130504671606538262) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192107217) (lf 7305649325995941199894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112161729912970) (lf 1008895937332641822) (lf 112161729912970) (lf 112161729912970)) (node (lf 9002857885867424645268) (lf 8265060173910305767468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 1071957876786708536) (lf 1810643) (lf 1810643)) (node (lf 1117028513516142806) (lf 8707800060372300988486) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 466953) (lf 963886874261880899) (lf 466953) (lf 466953)) (node (lf 2056347) (lf 8265042170506912530496) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 9076473698983914684424) (lf 1876069) (lf 1876069)) (lf 8120967233)) (node (node (lf 15637815463) (lf 11677581358) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 747682759690207244) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 8560081960708442816524) (lf 15772246187) (lf 15772246187)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (node (lf 1369155862660497452) (lf 900819985864507420) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 810743601377476654) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 8855256906177794457646) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 1044949473161969744) (lf 8389402717) (lf 8389402717)) (lf 8121131113)) (node (node (lf 10671546511) (lf 1135043456478969976) (lf 10671546511) (lf 10671546511)) (node (lf 16980091053) (lf 1080976068271784012) (lf 16980091053) (lf 16980091053)) (node (lf 1876133) (lf 8707691939896383438856) (lf 1876133) (lf 1876133)) (lf 3178765)) (node (node (lf 1044931881714614408) (lf 136351522422836) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 7047028745) (lf 1130537656284774412) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091597) (lf 5534689832924518449166) (lf 139104396091597) (lf 139104396091597)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (node (lf 3691405331) (lf 9297933719155262193694) (lf 3691405331) (lf 3691405331)) (node (lf 7986667543) (lf 936839992360697894) (lf 7986667543) (lf 7986667543)) (node (lf 136905641320629) (lf 8560118002699601379364) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 116560313360530) (lf 1135006070465912884) (lf 116560313360530) (lf 116560313360530)) (node (lf 8120639543) (lf 9298276001523035996206) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1071986464089030764) (lf 794719) (lf 794719)) (lf 1121531563521933496)) (node (node (lf 1466531) (lf 16912449564) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 698134917183275016) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047)) (lf 3473695)) (node (node (lf 59926672416781) (lf 117660629778496) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 8560027918612425900046) (lf 61030076637231) (lf 61030076637231)) (lf 3162467))) (node (node (node (lf 9597722763) (lf 123151745310748) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 9150666011339979096094) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 712789) (lf 1130531061630828592) (lf 712789) (lf 712789)) (node (lf 9298262528114529304756) (lf 9076843009546522525732) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 1135012670153392192) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 7822320307239519846454) (lf 417835) (lf 417835)) (node (lf 942181) (lf 8559919828922833928200) (lf 942181) (lf 942181)) (lf 1024121)) (node (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369674953) (lf 1130517864806744072) (lf 15369674953) (lf 15369674953)) (node (lf 136904835915977) (lf 8707538819708075819020) (lf 136904835915977) (lf 136904835915977)) (lf 3359023)) (node (node (lf 8707709974640019669132) (lf 123158993305676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480269) (lf 891797948303196180) (lf 15906480269) (lf 15906480269)) (node (lf 62129856913457) (lf 9076590799171296296980) (lf 62129856913457) (lf 62129856913457)) (lf 3342711))))))
set_option maxRecDepth 524288 in
private def p28602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x404e2ab8ffb0a2e18f428385df1cee404630e85eca01f1a941628e209feb39cc7928ff4a01b081c728500b8ab231246238073022a046c0118fc31c4237cc1e18531071a0e2c1d38439089e0fcc23584b69ebf14c47af50098e9e1d6a803c55907860e9a802c1570aa20ab40bf4ff59fea39ca801c1570aa605fa7ffc36304813fd67fa86cd1cba3ffc0d18e489fff39a47fb8fef0d9a39747ff9001836a39427ffc6cd1cba0afc2a98157009a0dcc08d84871be60e6477c87b7027e1f6c6ee87771ffb08140be4ffb86e6055c2a9817f07320a8422b86a49feb39d47f68ff11c923fd47fb4ff9840602f27fbce690aa6055c0268e7b1fd21edc3d887db10061ddc39a817f00e60a84156811b004638846f980c51df2028c0838143089611c27fac6d513ea16340da8a2b0c1e39427f9c7b71fba05f27f8c1a31fd93fbe08a8e209fdb047c72e4feb8072028a7f4c3730a9e116c1cc4fe78d9215ca7f2c7b70fb61fac364856c9f8b3f143bc4fe3823637ca0f7c1ef03ce0c827f0c0ef07313f7e0898e209fbb1f6c3bb4fd38f6e3f4c2b641f183e23f6e1ff809c9fb314842b94fd78aba1aa47eac5170be53f4e3ed87ea800f3d743f1400580d239240358e690aa6018c6ee80030002001400382051f6605f409b87790f4e1ee41cc845708b6041415f8e7a9fa3009c6f980c51f86008c6248c4701ba112c22783790136020c25b846d1f793f3e103817c9f9b377409f810488f3283c2ec8a2a88ef11dc25284789dff01b477f4fcb887211d27e4c6410a7614727e3c2ad1f6d3f163d387ed0add3f0e01480251b153f062a7846107313efe01c801b01020a0c1904fbd82863e7a7ddc7db0e750b3e2b18061074d0b36166830d059d3ee6027807d00153d560aa8f549f6f055c7d54fb582ae0a9c0bf8f690ae93ece0ab820502fa02a47d8c7730e931fec3a44faf802200340804fad801a040a7d5c54900aa05fa7d4c6410da61a9214fc06707490a6e14f830505351a061e681098a621642082c109002e041233dc0c501b51756340850d0cf517462ea850b0ba11df63fb877c9f4f151c2b94fa58a7e05ca7d1c44b096d17ae2cb85ea83230d741af81909f430d6c1634f9f818a040a7cec7a70fd9059e0aa802d03c6059a7cdc5970ba51a9e062807f00411a8e35185130d4d3e660ad8f978aca06427cac4cf09a20e3a3d2c3010f5e1e9240bc2b3102e1e5e40087969f2701fc04d4f918256026a7c7c43b0c953e3603f80b485070a0c06d4f6d809a3db27c5c2a702fd3e262a98f8786e60e5a7c2c37300b20e627c1c76b0ff31fcc3fc4f81808203727bfc15b0ac214727bec5ef0e693d861d88f609ef70c2425b4f79840a267a7bbcf771382193c4db4f778ca2194c50d4f7580e61d9e3b388050e6d3dce3f387898ff61e227b8c5711edf05f47b4c5ef0fc51f2e3ed87ca8f0b200c3c24f619ec23da403947c79eba1f1a7b6c373072e3dae03987b11ed3200c39a4f37802e3cda7b3c1cb044d328e6518275181d3d9628e86e71ec7191c25b4f6186e6055c3b787b102fe1a241cc4f5f80820e321cac37307293d7640187b09eb705540b34f5980ba01e27abc2270bd9190e3738643096d3d5613a8525005e05a27a9c6750de9028e06280dc813f027c00780a29ea304941a580eb02753d3e092834f014e04f2213c589084e18ea7a6c6e509ae19a437c46f789b21bda072c6e50dea1bdc32085350a39037e06f801101c93d2e02083888e53002c39487269e9316741ee4f4780d611bc7794f458a620e1a7a1c5ff0a8615d27a0c52502cd113631380ba8893112422684b69e7f150c2fd85749e7b1a3c27f85729e7704fc79cc1031e6f006c05a4f3584c20b22797c13f1e5e02ca799c0411e63114c0704f2f8036040a796c8030fc53cae06281069e53056402180209e4f10e425b4f2587863c4a791c53707f60e3a3f8c8030fe12f8e5f28be3096d3c8678c87e49e3f0f041d24f1d8a7e010c1c54f1b827e040400d80b29e3320143b34f17827e02e278ac3c71e2715641d24f11807e0a4c0704f03827e3c0a044c12b01113c3e3f987ce9e1b157c785c567045105b60b680209e13006c0854f0786ae0dc2782c72f0ebd3c0e05a801b02013c062cb85e89dff159c1d24efd82b6064277dc0c902013be606281009def072c122822c9deb072c1164ef38ac60ea2778c56707513bbe0ad856703211d0e3fd87428f83204c3e047ef8ff61fba776c4d3067a1f1637286f68e5f1cbc3e24eeb84960dc2774c3371da53b9e3c888010ea13b9617c858f0dc13b8e093812b0169202e3c8880110153b860e582289dbf155c2c84edd891e2cb276dc5130a2e17a276cc5090a1617a2406c73110193b5e2ae86a08feb1cbc3fa42d185a20c541184ed582ba057c1904ed3839607f2768c30704513b3e3d5874f90121d3a766c16b067607da3c7c8090f1d3b2e41e80209d9301ac1d24ec783960cec1904ec5824613340984ec393d6029c4b447df84ba0aca3d6c53b071917c63b285ef90061dba05dc5ef0a2217c205cc0b9002a02ea399c7330f591c9639287df0a0d206610b88190f031fdc3c0477f90261dfa760c43908a9201e40488069d7f016c05a475990261d623b0c7dd0ec1204640988109d7b0c141644ebb867607e2398c7310ea93ae64c8809114053ade2d0831b096d) (q (ReplayFast.packedGroup 6 0x3fcc812462ba04a0a0c22b8d23000a15ac73483d506e6151c02683990f6e1f6c3f59043023639e46f9862b1f4e147c02090368c57046c6f980050d561ae48098e7a872f01040028c49188e15cc7ec851f0a4639d473c8453071e3c8c3154283850e39446918005204a413481882831cf615141cb80c5166601ac0cd8f2b1c920a840ab804b02fe1de43d387ed20952cce1cb8005050639ec2a29031209a4094691856b1cd20f540268fe908b61edc59987db05e21fac79585732086003428f90371cf10e5e7f18d22850740c48269025050e39446918c49188e0afc82b8df3018a3cac0828015001a01140358069028239a472483971f2e0a0c0f7c1ef0131415e08d8d229d9f3b3c1b25055822a348a280c3730a01414e32184b70887032c2214fa3889e3e8a828c0050ae63f642918e751cf23f242cb8fbf9e7e39da1cbc157000a151c1b9873d0e761e9c3ed87b90fda1ddc1cb8fd90aea05f473a85f504063efa3a2c5450e8941260ab821302f917ee2fd8570a01f055c0bf4ffb82ae15248074ff3850e066c7284fc382ae3ee41098ff29f7f177473b855d0bd53e5e7e180729e7b01a40ad82c51f2d1d163f687ff1e790a1e8128d232092115c7fd8e69000a0efc119856b1892311c0df815b00da045471082bb1dde080c08d8df3018a3be409b8141027e3774023874500e6008c7e180211f7e0a1c33d47458e6a200c3a280a900f6413e0208020a09b1b240024ffb800a0efc1b98547009a0e643db87b10fb6200c3f5873520863fec73c504b8ae6148c73c828d1e6541260028d23046615ac81281bf1fc60454710806905763caa7e7c1571f9d411e2a48ffca08b18542ba50438a461afc7d350138c8214ec809503f80da3bc27cec73d1f3a15c2814cf9d0e7939ce290860b0ae1001673990290ab200141d5903f2076348a231c46908c5410639d823f0fb61e2a81fce732052156400283ab022a3b24710503d80d611bc1d3503b80c20e9281bc453071940ae1d583a4a05339cc81b8d23037240dc6918e5d205240aa81cc361029540de73483b5000940d64018744a0671e1411f502d817a080c11f502b9cd200141d583b50f36348a811c157204540060e882269fdf04fc081479b806e01e2015c8130f360c02002c02b000a0184691806b1fdd149e2ac8526800b00ac739902b037239cc0158e69205a39242a98d23205640c480080631bba01147fe876f10061cd400280729ffb055c7fe50319fde348a817c6410d3d40b60d1902ba04a3974814c05d022e3882812ce5d023e348a7fbc52d0b2e18742e74fb98a96102c7c34f39867a0a526c5c2a52005140622e8398805714046918e7300561d1e2ac83cb07491cb634c82cc805714046918e73005606e42c78e5d023a37cc01980788e4f01647fb4507866e07da0c0c69908ed00ae2808d231ce606e401540818aa601640ab837300fa08147dc872d0e561c9c3d387db100a1ee43bb87470732060407a80a8805739a472e81a5036e392472880590aa6409403b8117023a38846f980c52052216401080811b1600ac6ee813f1e723be428387b6810301ec7288e4900fe02046ee82051f6626a409b822706ae052a814c55300b20dcc16f848720063f741cc50259cba27d403c82df05ca0b8c01990251389409e05687490f6502fe25684a708e100ae2a9805902ae0dcc102807d02fa3ecc3b88779026e20143d387270f720e6422b8f9f020637cc05f802b001540964d889d704c20cd414a502382fa09043c2c7850edd40861838226a03f00c403c4f099e1202ca807c2a502fd164e01e8592a0170bcc0a54ff79fd23f747c5c1571f153fc609f80b49fdb14540104f3986e60e6422b8f389fbf0dcc1568fc120063f767ee87b68d1704fc7c645df8a5a00f41e1859387fe0e2a1fec3fd07e612da293c5310d15118e23184b68a0f1f6c15085928a07080c05b45019ce6141c28184fb0a4e39d42808e7b1fe2392402585df1fed18ae1f884b68a0318ac28045278a02149c73c86d71fd93f460268fe88a03140c27d85011fa23f7c73d8ff11c92012c2efd00b0e761f6c3bb817f02fa0a9c2ef8e5ca00f19141904fdf89f614047e885031fe23924025900b0e761f6c3bb817d0bbe401c72e846f1fbd3f468078fd11fee3fc4724501d827e3e7a7e8ce690a023fc4724811f1cba013428f81b51ca24074039811500463f0c71083ff1fa20e2a80ec50309f61cec3ed877702fa080c1038e77202f18742f545019e4a39a4280900f8ab6155c7fb8e488a03013473a85271cf23fec39e87a70f723fa473d86410a013fee039811f022a046c0118e5d1c4237cc146867a8a03140427d873d0e761e9c3ed87b90eee0e647fd845708ba403c724501388a60a3433e500d80fe02da0f3c0390102079c04c45079ce63c9428345df8bbe080c2ac81b51ca2081c2f58e769feb055c0258f8b8aa23e2a3f0c5970b9d1a2e1e185908a0f3fd473990171c92141c7fb862b8daa3fb22efc61d0c56403473b45938eee400a283ce690a5a141c0118fc31fee0ffc1c581151fa23882283c55302ae01341b980731eda1cdc39e873b100a1e9c3ed87e10f721ddc1cc900302fa080c8098e7b0d16141c2c985df1cee18742aa85eca027154c0ab817d04060dcc809501b88ae40661508106a02f3fc4739423d86c608f280ac6410d41) (ReplayFast.packedGroup 6 0x411c7a0800520d227ac2038e6b1c8e400c7b08e4f1b1215247f187730bde1f243f18575006e3ee42498422a0d7148c3098570a0d3411c7a082cf000a06cc834804f20d6101c7378e6b1c8e396c7fd82a50bde1f8c4f789c501da0b344b4855d06ba0b1c0a3826909da1a7c4f886ab083215da835cf4113d541a60d980051c3e388c70c8e1d080e3e247248f5d0fc60b7c833c6130aed41964f780ef13893f461528fd0a0c700dc81ec53107153f4672782050c320d8c7e850318a92154c7354f6f840a3dba7a0c0052062411c0dc8f40a06300141678e5d2062045c81e50618f6e03b41cd4e5d806e397282fc6cf0aed417670e8e231c36151c367861720b73e1c0038576a0b30a947244ab995a203d455c5057894a13e2817c5570da240ba828c7e30aef15dc27d85749cdf10242038e6ea09b114c3d6504780c20e8a75bc6bb1d6d41160308f2ea07b0eb472d5031875a387a812cc43188a12da168c35b05a11cae807872b0eed406e20389eaa0271d2405543f381060fcc7a450039cd6376c7238e4f1ec215247f185ef0fc615c429085931cd93f8e02890469fc315240be47cb8f961faa7eec5470c2e3e1c3e384209c9339247ee8e7a9fbf0d8c8114fd184821e140bc4fc38dc619043704df1823a37c27e0cf691c913ee61ef83e11cda3ed629b838a9f670e5c6f78dc11bda3eae7c485531f4b08147b44f018aaa3c027c7c407080a378a7b7c0ad1f6205f27b4c7b9206e05f27b0ce4f0c2e39aa7a9c2a102093d061dc83ad1cd50e9e2b383a69e5f15641d34f1b8aa23d82781c0511f653ade2a48fb49a4700e46914d8b8a923da2599c5491edd204e2a490449013152459948058a963f0a401c0631e3520060318f2e8ffb018c78147fb8dd23ada3fbc06920251fce1d990428fbb011c82347db80963ff23ecc0591fbd1f5e1b98fc08fab01646c547af82aa3d023d3c6e51ea504c609181308273049409c413d824a04f20b2c15502c9058e0aa816282d305540b44133824604ca09ac123026904b6091812c825f048c097413b824a04ea0bcc15702f10e661b9839882fb055c0be417b82ae05ea1cdc37307351d8e3d787628eaf1ebc3ab47a18fba1e823c6c7a70f191cf63d3873c8e571f6c39547b78fb61eda3dfc7f70f7d030e40080c28f2320043c8479f90121e7a391c8090e451ef640487bc8f47204c3d1479390261e4a3e9c7f30ff91f263fd87c88e8320143a0400b9006002a24dc7d909351f463ea849a8f471f4424d47a18fae126a3cfc7d309350c063d183008f3b1e7c180474b8f420c02391c79d0601030e3a580c280171c8c005472b8e56002a7c4c55300b2101c7c34f4f8abe0e82777c0531f7139ee02c90029cef0ed47e8419182b60642734c1591f4939463738f8e82cf14a40b34e4980b23e2237bc6e50ded37ce2738f4e8c971b9c325417382b205ca2d0c6e90b411bd637286f48de71b9437946f18dca1bc2136c15f04d9051e09381468df31b9437c4ddd8ac640f23bcc06d1ddd0e5e02980591ba90a461fb838a800b1de4734829100b239240298ddd072e001402e8df31e06388607f8183017137ce1cb87791cd20a440298ddd0e7600123f6c43908e1114622880a28f9f09bc33d4779872e0f141cb8005059f01743cd4201857e3ea20bfc54902ae1f3c0bf4005800a37ca0fdc1fb060e0802002c397034238841cb80051c92055c2a48055052201846f981b31ca239ec7d587790f4e1fb43ff8fe1059e39da7f0cfe1052139ee1cb8055052201841568e7b0ac60e947f0c3c5072d3efe1e280789cf3158c1d24e77874a00142b1855f1cf639dc35c85ff0d1e13fc2b742cf859e0e5a72ec06100f137ce71081171cb90b3e22b845f059e39ea691c0db1893006c04c4c4780c21ec62af83a4858715143e78fc6852341341cb8d23052237cc08e81b31cb90a461cb87b11c4201740028e6907663f8c2a38c49188e00cc0628fe10a4639e422980e1051a0a4472e8727203639ec40187e305863b547df42c3858605040804fe18f623884062839700ba001473483b31fc63cb62a3901b1e5a3e9a691c0051cd20ecc2a38e511fc23f8c0028e510f62388473483b302ae151c1b98d229fc3200c3f190448f63001473483b31fc6044408b876f1fbe37cc72e85231cf639d473c45938a6e164a3b7c1570a8e0dcc7d387e310061dbc3d88fe102fd3f8e1cb8e4900be3f8c1d5879a8eab1d5418087dd0f453f8e72490511fc606841cb4fe3872e37cc7348e5d022e388406290250f6e1f6c3f58fe32062001282ac5970be5404e0629012a0a30e5c72481a1023a3972825c13f016540de3d387789f7f00141d9854720a215747df501b82ae0dcc3b787b102fe406c1cc50318a8e4112812c39700be00141d9854706e60e647f484571cf6404e16281069fe700cc7ac43db87b6100a7f1c19d1ca13dbe0ab8f43040e3dba7e6c0371f2f016c03c4f71801e02da7b4c157040e17fc7b84f3b9ed215c2691c76f0f6205fc0be83990542081422b8fcc96671aec7c587cf9ed215ca39dc05d1e7518ae3658fa6872f348c00283bf05050a1e03683a48507348c5998e49009600145998e490a9218ac812828308ae0a1c7288d23209a415c6f990551c42119423583970fd21fac3f987db0f9e1cec1b78f971fd611140a984f1092d39d636990129667))) (q (q (ReplayFast.packedGroup 6 0x15c41e486171d55020671f807d1bbe020409b83cb1d0e37960d08df08797067474a8f030aa6152475283cb1d5d02066ef83ab033a3a5471f83c51d4a11dc22e811712e23a6c0748de5010206847434de5805a06b474049ef93de03b44b44ddf9c7e377c6f289ef090e045c83289f505e23a6a6f2ce3f208e3a941d981171d5e06e474d4ddf9c7e11dc0308ddb80f200cc0888e14833b06746ef474780c21d1a0cec1b31d36376c0ce8e15036e06a47578e810a923d542928de49bb70eac6ed8de900a2067470a81b71d5e0ecc2a48ea500c206cc0d48e9b1d023d543b285ef02fa084c6fac7b11d6506760198ddb1bd237d471f805d018a387c752805300f20eac0db819d036606a47578e871d363a0436785251e59387e02e8fbe9beb06cc6f8c1171d35376e0d48e81036e3abc2928df103663a6c0ce8e8700b63f341d583c51d4a1b3c6ed805902fe1f8c15289eb1c7e006c7964df18a92377a6f2cf190fca1b2c2b94de1879201e26efc19d1d0d376e0d981a91d363a0436785250ae5376610f900c81e717bc4f58e7b0036406203dc55300b2055c1b985ef1eba27ac73d839900f603cc0054dcd8aa6016410384051f8127ae2a980590bde140e281817c8a0308942b08efc88a3015c28042cf8cb61472064c2cf019211446e681a1022e3762228c2cf13d603240d281a11bb2377c6ed86cf08a2379422d86e1144111466ec87f708a10b3e06481a5059d1f2e30c841e859f03240d082ce8d4b0d541b8442180a63bbc1049026859f0b3c72f8421000a101c06481171c46282422d811d1cfe1fdc6fa42cf800a108420382cf07561b243e544218192068470f80c900be0b3c1d580050842391c2b083a91cd63d846f085770fce1e243e4805f0ac20ea472780371cb60eac35282031ffd1a962b083a91cb63bf46f886a509e6108c1ef809b013e006c06d80dd04c20cec22982968d4b3624279842307c2415473644219c3e0b3c1d5800513d639ac7b08de10aee1f9c3e486a5084139260e9851c9c8f3bc47374e4588be1a3a70fc19d01911f1e3e38f868bc708242f14e1d88a60e3a70cc209133d37b619a867a9bc7101c5044de19cd61b3c72d4dd589da13e26e0c4d109f13116278814c9667134c37846a589062822310c45d141118262af83a8872f01547fd41ef8f461d32064c2cf075601dc03a80c90b1e0f2c0db858d037207bc1cb86cd1c890e5e1cb86cd1bb10e5e002839703e21b3472d43978d9a39320f7c00503de37547238407141d07be00281ef1bae001430c8a2a83df07bc10281f110b226a472d8df1022e387c0628f9f020e00841ae900083df393c72684070c12392470d82a1020e031408e8fb281930b3c1d58005019207bc6ef8e4b1ca607c41e28e6a83e301447d541ef800a0b3c06486c907560f140f78dd51bae376c2a48617072e15dc59987e30bde3d7473d817d04060a846f18fe91fae37920f7c1ef1c86391c30b840700a6151c82d41ef83de37b472741ef9fc6185c2f79050819303240f781f08c13101c82c41f18366045c72f41ef819206cc16781ef1baa376402a85491ff61ddc3db83ab078a14046ed41ef81920b3c00281ef0366045c72241ef809e06cc1d583c503de396c20387d91f1220147248e671eba398c150855d0fc61fcc73286410d4a1aac83341ef809e3fec2f787e303dd03261678005019237346ea8ddf078a376c1cb81b31bb20f146ed807507561b3c3938de503e2041c0628451823a37020f8c2a11c9205fc7c785210aba37842cb86210bd103260d982cf075600140648e231c3238741e28e1f1f123d743f183ab03df1b3c83340c993d611440d982cf075600140648e6b1c96397c20380530e4e3e2440290311c9239fc3dc8e7d054240dc0be82031fad03260d9807500ee0eac00280c91cb6391420385471f1239247ae82a10fc6041c00d81f103de3982064c3ab000a0324723840700a6151c7c386cf1889032681880c883df14843048570819301d41d580050d9e07bc15080c9020d07be0288e7081931b3c03b83ab000a006c09480c903e23d04150810503de37b67c48c459eba37b20f7cc45028207ba7a0c05102fe403c29087771cda1edc7c44e71a01e17bc6f6c7e320cd11460d982cf075600144f5905d0756406c03a80770d9e04742288d891b0635bc20380c520323922228c07d08a2391c6f6840700a6151c7c38f9f0f6604dc809445180a23d046218c451be203147de8107054205fc28f85230a4239c4736845308a20e3c1f89052a0bb396c7228f411b0d406e7358e4b1e8236327e8c5971f913ee63f590669e83014403e84071f1239243d982a10e92041409b80aa93d70f1416747cb8c2613cc21087cb0aed0b3e00282cf1e8227ac7dc8dcd00be0e9c6ed8057034a06840ce8ddf1bb2375c2a3861720be1f8c7ae85009f7327ac0d28fb88f8f1f1c20f4fb9800a0b3c7a089eb1f72017c1d381a120363f42822c5230d8e15ca7e8c1171cb53ee602f83a71c3e014c20381a1033a41724f5cf41059e27ac7e890451bb637542a98dcd00aa06e46ec8fb90fa941b61b88305058d3f464f58f41059e0014836901b0372411470f8e471cb6013c7e8506d836e27aa580d06d14da03ac580506d81de03b453249eb93d60b3c7a090471bb63734834c45d13dd400e07783989f731ddc3db850093d7) (ReplayFast.packedGroup 6 0x1c6ac87eb1f763ec46f480630aea012c7ff8e868aeb001c6ac80011b7a079c3f58fbb1f6237a43f18eb30e7e3abc2ba8e8120a2398474a50518a4a150c2ff80811c4517ee75981e70e7e3abc2ba8e810a4a150c2fd4fb1804a011c0394575a04e38fc0038d591d6615d4743804b03ce00046de8e6f1bd23ec439a85ef0e7e3abc7f082031e2d15d639f8eaf1d6615d42ff81931d2915d67d88fbb0fd6079c759873f1d5e150c2ba86cf05093ec68138e3f000e35647d880450096011c7438de91fff04fc0038d590236047c70a8e9b05763be27d8c1e7000e35640008ffe9de300940394e61a04e38fc759873f1d5e150c2f787fd1e2e0a8410d900f1d0d348e021838c8fe3012401287eb1f7601ca3e3c0250a8617f4345cf9d00e5079e39f8eaf000e0efc6ac40018e7e3abc0038d59077e1cfc75781e71d02149475985430d1600047dd87eb0bf51a2e0038d59008a01240238e3f0d1637a2000c0010bc7001c0398d5889fb045471f41e78002001c6ac81e71bd2011c03981e71bd21f1c7528eb30e7e3abc2a187351f763ec43f887eb1d2a17fc2b884fd0a3e178c80d84091d55079e0f38e150f8e3a940338f8d051f001c6ac810d1de1079e0038d5900761f1c752815903ce37a4033807f0042031471f8049000201cc39a85ef0e7e3abc05b82031fc2044c7438285832a3a6a0f3c03b00020a140f38e94850b001c6ac80471d661cfc75785430bfe082403987391f761e243f5823f0ae207542918e6905263ad20f3cceb19d207ac0f38d23051e0a1473083211c7e0da40a0814a9f63001c6ac80470e7e3abc75987350bde064c743863584263f82000c7c71d4a1cfc7578eb3000e35640008023000600a4740853f20363aac2fe90510c6a37a482981931d0e084c0568fb11fc1414e759873f1d5e150c0038d591d2a3dbc74381951cc518d629f901b00fe02640f58635141941463e38ea5000e35640148e810a7e406c75580271c2a3acc2048de900fe019c794904b818a40c671f9027800e04546ac501b87820a4280cc0c520270a2406d47c7807a001c6ac804d1d661cfc75785430f8e37a44028eef08163a1c3db87eb1eda3acc6f4840b0e7e3abc0038d590052404c7408eab0bfa28340c98634a0271cfc75780071ab200a40138e811c2a14fc1fb838f2003114c3f98eb48f8f01fc0038d59009a3acc39f8eaf0a86026c1ef83f71d5617f420287c69fe3018c7f84f69823638527a0c531079a0a4239fc0071ab21cfc75283b51d661cfc752854b000e35640268f411d2a14c47b48e87040e37340be8eab0eee0f347dd82911fff01cc0128dbc9ed33acc39f8ea50a96001c6ac804d1e8206647408fff00523da47554fff8a620f341488dbd1d2a001c6ac8e81005201cc39b8f1903b6388c0b1852b03463ad474d82751c2a3fee020904c852300f41484fdd87ce1efc3e84fcf80963f067328e869f7f001c1dd8d588e7f1cfc0338f249f6714c472f4df18a9a3f3a39fcf411d2a3acc0038d591bd23e3c74d873f0bde3ecc0d18e868e7f3e3c74d8fbd000e35647a08e95008e1cd439f80731be236f403e8e7d1be236f41d58fbd0a6201040d7838b1d020f7c0ed80969be30eac0038d591cce385401c83bb1be13ef60038d59005206bc7404fb38a9a1f6a7b9c2771ee53eae0358f129f4b001c1da8d589f3f3a6c7c7c007023e3562737c54d004a39ba7b9c52b02d13dc62a580251ed310147b645a187b216827b0c26105953d060038d59036a398a781c06320953bc609f8e3e9cff080c7e04e7d9cce3852738c54d009639be10980731cd73df40be4e67800e046c6ac4e65800e35640d18e63823e3a6a730c0071ab2044c0868e9b0512385272fc3c30715396e27881529c9703ac4e44e479ee201e2711c02d03b63d6a70fc055054a403a6fac6150add379611f8f730aed140e24e8474833b14241d240819e321f942b8407b880e3f72003c037000e01ec752850301023abc02e80e187a201e2040ce8100ba067474a856b0a8e0ecc292803701023a6c3678573037a1f943f1815b1e323d747aa8e15018a01e41e780211d563794137827701c2114c75a4de582ca05a40ed80011b7a3e1c03f84071bd1020629283b30a8e01740ce8e9500f206847438059079e3aac30b81f1010215c2281c07b1d4a001c0d88eaf0a0606b474d45038a06065c7434503806a1b3c1d9805d00f201642a3805d033a3a541e78eab0c2e07c42bb80819bd21f8c7ae80f308ae0e6203dc0371c3e001a027c5ff1be9001e0038ea500c201ec6de80311f7d001e71f80811bd2013c03d8dbd0722117423b85031bca3a1c0d28eaf0342065c2a383b31d363a041cc86cf0a4a001a6f2c45d009e00c40ce8e95040a154c6f28eaf1f4a0f2c6f8ceab0a620a426f2c55307663da41cc45038a060f3c7554ddf8d9e3a6a281ce3f08ba378c6f4408180f636f471f80811d02377c1d585031d0e06840d28e9b1d5e1b3c29283c51d4a015c22e85470732001e0038fa68a070eac28183c51d49140e02a807f00b611742a983990f7240dc2814ddf80f636f402d901e879711741d68398810306b46f8407b9c7e02046f4807b0795376e01a80788797016c6ed407b810237a41d5805b1c7e067474a8de51d0e045c74d81ad03723a04757802d03b614942a487af0eca3c6403d87e51d4a)) (q (ReplayFast.packedGroup 6 0x18c2f187370e6a3c642f78f5b02d205141948e95033e06d46ec8e871d3636f473d817d04e207641518432828b000404a874b04be3a942f187350bde377c7338e1500c639f473181e71c42078402780071ab233ac674879d1b7a01fc05e8145007214c41f98e3e9cfb399c70a81e70e9614ac7fd8eb48bc7398c71081e10bc5398e00080950e96097c7d28ea483cf3a040f3804e9c7f3e8c1c6474b875607840038d590e9601cc710c04f000e35647de8e629bd30314794474b809e0f0c75287350bde377c7ae83cd1d560eac0f080951f1e3a6c0d18e870aa639ec1e5874a9bbf078404a80010406089474388018aa605f23a5c3990e9638fa3cecf751c451dee101874b8542096622b845883cf06bc7cf41e1809e001c7e78d58809f025400080071ab2013c02280490096013471f8e871d4a158411287791c420ea2027ce7d000e35640f38ea5009e07846de80251d5e00042af809500ce40ac12f83c11d5601cc7dd8fb883c30784740803f02b20254033807f20960082027ceaf0d56377c0f08e81007e3abc0ca81a705123a1c74a8549009e1f8c3f385ef0f120962027ceaf03c23a040ca8e870a92069c74a81e71d4a0254033804f1d5e00042af809500ce40ac0f08e81000e35642b885231d6a114c78880c509f9096680782a105f60d8430a8e6903aa090a0f3c0071ab21d2c0138e1503ce3abc2a380071ab20edc3a580271c2a1dec1cc87e30bde09620f3c1e11d02001c6ac8eaf076e151c0f3477b83c23a040038d591d5e0edc2a387b70fd6079e0f382892002037a0f3c1e11d023abc74d904503cd1d2e0038d591d5e0edc2a385e30e6a17bc7ae8259073119f635585768a0301942804459827e112e0318f0884b3115c0f08e81012a001c6ac844b08b238fc12c81951d36046480e8e1484b302547438e7b05420414795825888b3001c6ac811301de3a6c73d81951d0d112e04a806500c63a1c71f828f81de39ea0f0c28f03c10d2629280290e6e1cd478c85ef0f5e05a47f0832903920d22147c09500c640c212cc28f1c2907860038d591d5e096475283b70a8e013404a844b1b7a113c22c8e8703c21d942f78f5d1cf60e6422b80ef01e638fa22cc0071ab201341db844f1d2a02540008501044a066c74d81131c7e3884400444f80523dd4315444b800e058404a844b000109660b080950002001c03382591b7a112e03f8dd9037e089405b42599d5e00042af809500ce40ac0038d590052058412c82330c5607140df876d0a023eec15d8073009238fa12cc001012a001c6ac8e95043e02e409f84fc83c33abc0038d5900521ebc0ec81e103aa14940b48001012a3a5410f8161014a175c67381750a9207041a485ef0fc615c42fa836f04b10d262a4804b1fc2403c12e83490867085c3c0874a84bf019c3d8420f827e042a105c5170cf9030e29280290a92011c39b87351e3217bc3d781690fba3f84807825d0652082c107802b0ef6079204ac0951b7a097c7578f411d563efc061425f800e35641df80c3818639f402080071ab237a40238073022a047c0148e3f1d36406474041e79d6a0a4c22980de8187079c74380071ab237a402387351f7617bc3f584331d5e15241df87dd0186403c74a8f6904be3a6a219c7351eba02546de81e71d0e37a40038d591e823aac7df8f891d4a0f0c789806b09f9030e7dd87eb03ce3a1c0038d590a920efc7f340959cfa01040f38e871bd2001c6ac80951d5e1524061904d1d6a148c1df86c51f6240a42b940c383ce3a1c0038d59012a3abc2a48de907563ec439a85ef008e403c7dd87eb04be030c74d425f83ce3a1c2a48e7d00820a943678e3f0ae6031429285231d023ad41498f308187079c74380071ab237a404a8eaf0a923ec439a85ef0fb63a547dd87eb1ed23f9a04acde9000e356401281e71d0e10cc7528553076a02541e68eab080e3db204ace7d000e35642198ea5076a079c743855306e614c46f4807d004a01040668157008e339c1c583df1f621cdc39a87410e5217bc7ae8097012a05f473d845107320cbc105820f04be1164061879c886714c473e80010aaa01041e1838d089610cc2538f13074201ac23a44339cfa14c402083c3071a113c72f80010aaa022c6758ce908063e8c31183a109d610ca7b4c525034e3a02691c53f1a45399631186808c8b13cc21141e783ce399475745758642191413642859f763ec20f3c2851d4a001c6ac8de903ce3a5402385749d6700f41c4457580021584036902b000e35642ba80731f761fac0278e618d9215da027c04f0c2e0f04755457580021584036902b000e356401480251d0236f40ca853f1d36406c75586170ae90a160038d59076e151c6f48047050a1cd47ae84511c7e01a41cc84571cc23a6c15d8f2b1ed139860038d5903ce3a546f48047076e0a147dd87eb0d9e1cfe30a85768aeb15d4142c0071ab201cc014811f050a3a02315c5251c4517ee29f8043071d15d63678fbb0fd615da143c547076e00a410ec5250d15079e0f3819f1d5d079e00085611bd2001c6ac81e7043a0eac1db82871d4908760038d59008e064c740802900e5079e0f381931d01079e00085610a4a066c74d81e71d4a01b4815819b1d363eec3f5821d0bea417a10ec001043a02ec00041e79f761fac0038d59076e18aa000c5fb204e38fc0f380011b7a) (ReplayFast.packedGroup 6 0x23e444808f0b5b00dc5b8804102362fda047c889011e16b23b6cee317c116b601b8b850082033e08d8c08811f222401b8309063607f444485ad011e033c0ef876d15161ec45bc8a9f181614a402081671e321f9454a8b810c16151c1d98570952b0f7c25184b11e8a2a5422a4a9f811e222406781df0046302c0b387690e86025c7718b62812f01f404b4a8b9112023c067876d0756302c29483cd07822e045bc860b0a8e02040b3476d83be0c2418d81fd096a12ac251840316fa0f8427c84f3153d033e01b8b5e811f16b4444808f0eda2ea42af8a8b1e3e033a545c03f02362e5a067c08f175a18444448023024e3ffc5cd8529019e1da43c4903904851db604788891dc62e541da80230d162ec402680730e6e1cd478c85ef0eda06645cf85531ff91db65cd8529019f3ffc7ad8b9a811f16b44448023011e1db454580cf0d162a367718bdc8d1701343058521076e151c34540cf809a0dcc0ef802300fa2a340218041189630140aa81670eca1da40058743019e024a546c60b0a420edc2a38f9d1f612a2e51981df1956182c54587710f0e08fc101804117fe40745eb8fe318b6043408c85611dfa308415d8c90951712d409484ab094612c40958f1902ce3ca48124a338abe3c7a3b6c08f03be2224184831b03fa12d4251840320ce0f8465f80430c1600140aa862b0eca1da43c4823f040640745ed804720a9023e0ef85ad1112008c184831b03fa12d4251831717de05840aa85291c461d9482d8a8d08061db41b9804d0f3a0ec46658041053a300c13d8a331516023c067800a8edb12d425184030a52388c3b487430eca05540ef802306120c6c0fe876d07563d3482ac023130a251441583e1011e010400580cf18053d360048047012e0f847a6476d8a52388c3b68fbb0ed21d0c0ef879d1f62002404b83e117b6329c1e1825e951b2fbc2948e230eda3eec2d68889004604ac0938f15151a1e747d8804d00962f5c82a8c5a951b416c1da830903be0c6c0fe8cb702c20c2425183170962010414e8bff08aa09ec2238a8ca0b714a471187690e8615540ef80230a5e416c04b800900fa1e741d590670c46164436b83b5023e324412f8bd2a0cf077c184831b03fa12d42518403130941961da83bb194d416e294802306120c6c0fe83e10082416c1d583cd07861e740268ca6a0b70f840ef8a950236300a7a6cbdb04be329a54ac3df1e8a155418483110c461a0436b8f4d06e2183c557870515292fbe444812902563ca4020811b17dd39962aa8e64a0ab089405e4c0b808600dc5b545ad86360c442d687ef9dc608b23c2c2bb020116b6444904b1ffe302c2fc90550b5a2dac3f7878518711fbe82590550b5a2dac4448c0b0bf2008c3f78efd20b6068c08f8c3ea0b72dac0e282bb182604340208bee8fdf15042b3855b1886312c0268521076e1a2a2d6d05b1112412c60585951ffe17e429481670ed21fbc3c485ad0e0a090a82dd0551112412c6058fff00462e6c5af85291eb61d942f7905b173e012c6f8505b8bf22e6c29480231eb63c643f2905b1762068c82ec11f1749416e2a183bf0ae1415601b8888a0a7082411f4c0b806e01045c4811b18151e16103854d009608fc3c2817c9fff414c7ff8bb4a0a7076c0ef8c4ca04f409c104820518d5409e25a84ab094612c45e5820717c54076095812701792226184831b03fa04a40958127204e32045d0904b1876078c010815b0a2a222462a901d02ce31d43b2855300b217bc0be8203017a22c40538bcea09704a40958f28a04f409c094812b209607740ef8b9b02b20082826cf7d00e5412e184831b03fa04a40958829004140c67718226a04f04a40958bb50042056462681db06120c6c0fe8828a03b0e94800c3c5078606fa7ffc1dd17353f9e7718b948f4f135c19e87a68b77024409945b18b6216ec28e4fa5882a12f4048813307e63e927e7c4ef0d3203fc23a4fc18b121a541ce85e7030e15a27dfc6e90b3a12da7dec4c1149d03f607c80fd00413ee61498f749f6b07441164fa5897a3a1a7cfc5b90b5e1472339c6630ce61472253c4ad094e11d23f0c61f0fc13e3e28b867e9eeb14f40b9422f8b161b82115c22f061e08aa7b4c18305993cc626987c49033178440c86fc9e2319541404f0986721f1275ac49f08e93a6e19784fd0caa1d5c4078e9a841714d410585ce9d5f075c13e47838cd60a5a10bc2170ec21e0a09ace9b101a04d2755c18304513a960e4823703c93a6e2d584c90ddd09fe17f81d704fd3a562c581c49d0f0f5c1f34e818cd61bd273ec5bd0b66147270ac33f1c29399e1c884709cc71a6423a4e3f894e100a713c33f09a61bd2710c7970eb938562698cea9bbf14ec1c54dd982d60a5a6dec43908e5356618682989a570f5c2074d17819a0a62675c5c10f89339e782840e967f157434f4aa38ac60e82527c0d30261202e40582808e970c3c0fc45e386ae08b2139c273005513f619484c30122036409a4433826a0fce3df87528547158c81d427187ba12da0f3c1f7039e172a0f0c455028b01047da40958306089a027caa3167e0244527404980d60e8a003c0070092016402b8d168093001c69580551a35001e024804b009a389a000c001012a013c3a5825f1d4a001c2a98fc0800f001c6ac84fd1cfa079c7108001012a1d2c12f8ea503c2013c05285d719ce)))) (q (q (q (ReplayFast.packedGroup 6 0x31445f181db017a01cc10190408a9f300c5d4441b825204ac7948c3e809f22bc0a7804f17520ec4046814502c20f7c04782c30e8a14b418484a31eda15042a585530a9e2ee45cf8bc10b2e18740ad80e50b95013e4578025011a05140b083df0586053c3a2808f063604a4184812b1e5207dc7fb881f009e181420d8c51196601347b684fb0f39207e09581291e5212d425584a30962207c81281db20ca332a40fc12b02523ca41d88ccb03b6207a665c58d153522be0b083df011a0b0c0a2814f0e8a023c18d8129061204ac5af8b791e5207dc5b58ff703b6388a0b0c129025622bc0b08f2916d505864578309063605840fb8b5f011a076c0a78b791996388e5c48405130d332e184831b02c207dc5af808d03b6023c1618145029e1d1429681290256165c30e85551fee17346c5876906fa3c8401047698612128c2c88769037522be0a2814f20ca22ba5cdc12b024e1814829823f1ff22f5a457c08d028a0b0c0a78745115e2e6c5d44c03880a2ee25cdc1290256300c7948b9a98070134047852d011a0c6c1848161005207dc03987350e723d743e48ccb1772165c30e8ff70b9a362c5cf8f891fcd22be6018e2306120c6c0b081f7130a0c2418d816103ee02340a282c3029e1d14094812b1e160084457858d1e43186445a4f0b86120c6c0b081f706fa260a711c08d028a0b0c0a78745011e12d418d83090956128c258904b03ee409440fc04d004a14b47b8807318a21cd42cb861d1fee3d7440f4ccb8c0a101420f4c0398061cd47ae808d03b607540a2808f0586053c3a2852d19963dc48258c510b2e18747fb881f8b9a362c61c8f89103d362e2aa81290612128c095815b1efe00841be87ef0b21332e0ed812902563ca46214c03811a076c0a282c3029e1d14778804d0096316c0cc8c42951b31440d78c9e8e8b04a40958bb10e8a076c7948c4a8e8b2ec45c08cbf19561d1402683b1004a01cc39b8741012e2a323a2c04d07620094094812b024e3ca462581db00e61e7439c84fb0f123db42038417205a2f720a7c2c30e8a053c5c0812b0252056c0108041199528ce32d864a829f1d140d1814506120c441b884a3095613e4093814e911301cc7be8df08233300c08c8c948fdf196c37a47459e4a04a40958888828b0b0c0468745028a2ec466a8b81004a1fbc6c58f0b18c6012c6f887771f7601cc1d58a3317ba388c0208a9e9e1704a4095815b209d388e8158fb09b170b0c0a28b811997046c60247ef858605143a2831b062232ac3f78cca807f04a401f901299970b0c0a28b810e8a33540468bb10256049c1da8421017a2f72444cf29037d05b65cf8c6b18b610845e54145863604ac0948309028a07dc0ac816c828b0514047468186120c441b842398d0208e44c0823713c508e611a8239131d1a064bd89a7047626620a2c6290a5a128c25883f5079a05141c385cf0ba2144444486808ed31b5c37a4745811e1da43a24c3f805200945cd4c0b807e3ee2339c6730de92fde0268f6b1ced2fbe30f85ea8ed30c2418d81f702b204a4095816c8587023c18d8129061204ac3b482c31e5207dc3a242c385860efc1dc8b7c8ed30b0c1df904b05860eac0468b5f17122dac2ff81db0c561da43c4905316c628cc1d98b7894670c6c188812b024e02f4785829e912317bc3ee486f8abe17a23a2c5370e89207e7718bc88f0b145c2e94287809a0a1a39fc0591b15108603e840b08410b0e046812902560b0c5af8f2916d618ac8288f1917121f94364812b02523ca45b585250aee3e9c30b8b7914662df2161c6c9011a023c18d8129061204ac79481f705862e6c29280290e7e1f9478c816904de045408d8b99172e1dbe020867a8e7f04ac0948f29173614942bb8f431f4e185c5dc8ba914662eb2161c73f0c563c64161473f825604a479485370e7e3eec3f585771e86185c62880050e8b0fd43f0473f804a04a40938073023e04540258c3f18261e1461c472b9e4231c22d6c04d07310b0e3f2873e81d3165c7bf408d811a0c24188812706e2052a046c5ad18fa023c0948127011a040c08082a105760afc62a8c8d01d2388c5f786b902fe012c66540e9991a1ae42a48457025204ac0938fed0042056461d852502fe1d140289037179e3fe40bd408d825204ac605808d0042056c62a408d983201542d68c7d0a92023c6058fed17420c6c094830902563ca401081f7187600b429282c3191a023408a811116e22fdc1e28e7518ea3224362876e811b01540ab8127103e21bc4578891011a03a4075872a9fdb0eac1dc8f9d98f23d3629b887c9c470efc665c03716e10b0e35c82c298173064605803302222fda605cc0b183131c62a286b90ae5302e08a8b7097df14940218c3a90fb0fd41c545ad825204ac2d680211742056461d802d02b616b454f808f10fa0eac80083d118ea2dc40268bef0e6a01ca43ec15b18aa056461d8309063607dc28c852d02520c44251831710fa18a42e685910dea1b5c36886690cd631c41648c8d01c60a9c5fb8275119d21f60ac8309063607dc28c852d1742128c43e85cd0b220e3448ac6690de921f663c84ab0946162c27c84f310fa22cc49980910dfe24542df893497df056c62a80590aa604a409385ef1eba11441cc8c1908ae042c1508e7a953f04a40958fec952b14442e94a8b824e040a444c66908a9) (ReplayFast.packedGroup 6 0xb0e03181af0585112e0ab8b85004a012c03987351eba17bc1a480c117c204a40958549201e3ca40338063195e400c616434982ae2e1401280c1024231342258cd1077a14944588c6700961f1c039844f069122c60608be10116086e095812700ca023c10d80b2889703045f0808b0896319c0cf80650011112e457831b01160c240ff844a915f055c43ac3bb1709112e0ab8b85009600940608be1082212d4251808b080601cc39a85ef1eba013c09383c3195e154c73d83cb073205f41508c2d08ae080c2254621809601ca0abc0c1115e2f82060c411096a128c045840301822e140ab8407195e018401b80bd078a143c1c5415781822e1425584b102ae018402e8caf185a11cc31046cb875e33420abc0c1170a104425a84a30116100c045831b02520c2409580bd1e5221d448781ff012222c2060c411096a128c045840306360c240608157001207f403686cb195d141608a8c2c82af055c64d80c1004a04a41dd8193033e3ec46268cd10e6e149478c81691ee63d541378ce31e6630220abc19b01830eec7d88f7d00fa011c6338ac7185a055c0128fb10e6e1cd47ae800b1f1208146578c811542403c7db850519a21ca40608c09082212d4251808b080614c40208e5e954300941528c9b036a33440d38c4d0c262a82563cc67008e0eec7d887351eba3e246578b5f0bde403c1508ac696bf15242a88cd119d20f0c6ee4ac78e6a3d7409481271f1232bc0358100815339ac7d8400b82ae40d42f7817d02f202a428280f100152a861de854904391b2e20386ca827b13a409e4a839ffe078c61d4a5b8a4215c2457c05b1dc521f663c8cc71be2317a40fc11518611e1e63e83b718e91da630787418812101c65946cb92a6261c04889f88ce73ae44ae460f896a12ac25184b117b62f8c2028bd680f70ebc03d42c3985a08f60898c9a840300241008b6300ca2db40318b670c1e0b0c0d78b75054a2d7c5b8823d170a077c184831b03fa0c5c18882c712fd0b0e004820116c6019411e8045170a2d7c0338b7916da154c5b581670eca17bc161423d96e21b2c11e8603171108f62cb860f0aaa1b2c2fa852d001208045b1806316ce01945b6806716f2006418d8309094608f40d781f70b9a1da41d587d901ca2e4211ec5970aaa14b40328b71202206ec33981d500c62d9c0338b7900ca2db45ba87d50ee61e24101823c8ce700642cb800d0612128c2e6867302e51b2e307800904022d8c0338b7900ca2db42a9806316ce2d7c5b8804509560c4418b84b10d96076c5b581af16ea0b1c15287410c3a11cc22e8b108e832db45b88b89040e3f7a365c60f001208045b1806316ce01945b6806716f22dc402284ab096218ac5c4861d08e6117450f462b840e40cc6f8460f801208045b18b5f0c1e080c365460f96c601945b88b8103862d8c0328b6d008a019c5bc855302fa1dcc3c4860f170a1dc478c862b16d614e400681270e821d160ea900b02e51d065b1806516da01140338b790aa605f43b987890c2a08fa365c127017108065b8800904022de40368b6d040a0c44052831b044e2d7c18486cb03fa2e140ef897a8d971b2c5b8800904022de40368b6d040a0c44052831b044e1d0430e862917122df4204899e8e8308045bc86cb07861d04365852d04022de42ac8b71001201b45b6820500d62d9c18880a50636089c02283090b221d145ba81af0daa0bc40fb8b91055a2a0a3a2c20516ce0a940bc87730f1208f23a0c6cb04022de45b8800900da2db4102806b16ce0c44052831b044e2d7c18b81db16d606bc5ba82c7054a265a365c00904022de45b8806d16da081418880a50636089c5af8045024e2e042a48fe30ee61e243078b850d9640e481146cb8bea17fc5c4855f0bd5183e0ef860b047d08061c88009095612c41008b6d00d22d9c239845d0c1e378c5be460f801208045b6806916ce117425584b1072211cc5af8b7106360c24093860f040608245c486cb03fa2e140ef8a5b014e2a82365c56117dd183e1008b6d0c1e0614004460f801201a45b3845d095612c41c88473134508061c880a5001205d403783110636089c5b882050aa62d7c03e80451ffa3dbc3bb85ef080e102c3db87e316fa2e243a083991fd2115c5c8855d0c1e2e043f98b8d04022dd436588128c1f157431183cd0bd62b1c3078b848e830ecc5c086230175153e08a8b98883704a40138c3f20262e5a161c12702fa058e10180b88127045460c4009811e002404981618a6e00dc1e7887c829f0f1412f4145896a12ac25184b11752076c812411997ba081463140bd825204ac01b8020812712ac251812709f20532046c4071791013e4f4894f0122260a004c08d06360c440958127028a053c0048ca7009e331c049822918be02f41038bdb0816267a049c14500122df40a7808d05861d14094812b02b6068c8278118809f023c2cb808d058605140a787450c3a15542f6831b062240c4047808d058605140a7874506360c24027819903ed013e30e85970a5a3fdc6c585cc80130584457841b009e105c209808d028a0f7c161814f0e8a023c25a831b02520c242558311094612c409581271e5207dc7fb854f103e409465981db173610243c3878b17ae1d0478c8fbb017a058c03982290012056c049802101a601045ff481f896a12ac25184b10256049c0268405080e)) (q (ReplayFast.packedGroup 6 0x17b2046c03f0012011418d8311187e106c03987371e3206340468185044d06366558c75028a1ebc621408d801201c40df818d008a30fc01f841b00e61cd47ae84230a8e3db4046839f050e0e1422785ff17710236038808f0b2e17b42fa861f050e02341414423801201c40df818d00d2011461f808f007e106c03987351eba006463e8c4b17622f74614879d08421f5c2958cd519b63f4466c441b876a0efc655439f97923bbc62843858f0e31d45e78c7d190a150c2058f6c807f0024038806d007e06fa121c3c11e99086e2a68df102fa084c5e7403f811e00fc0a8c3c1058500fe038800900da070c18880670636089c035838502a20efc614803f021a30120a8c06700d601b40228151176230a45ee8c630232086a0a8c00d008a01b403580670016049c0a8902712c6266c4cf839f1346090c0768bc484870ebc2048735112231aa005cbdb184a2eb462f83af004a01f4102800a82a3006404785970a72157c28e806700d601b4022861702a22f2c5e28b950a92009403987351f7617bc3f58fc70ae22fa4291864117cd054630b8045001a0ebc39c8789011e14e400681270e8a12ac251812704860d8427c8150875f01cc7d8841a870b0024033806d00d600640478c55179e31f45d08c1918f2152401283bd1ce23ec464287351f76165c2af85ef0fd63f1c6468fc920d63222161c3f51e3908f662f820517b508c60b68c54843f15842f5412187f23e42078c55d0bd9034601980dc819f0eac03940bd8406087a047c0bd1986048405e8cc3011e0f3c5c280cf01a2313402180bd1986023c1e78b850252047c06d8289193503460688c09008202f4661808f079e2e1401280d118120f346688525078232bc1d580f119c61fcc3f287f11e3230b43e7816881e30344604812908a60372068c0bd1986023c1e7811b1709023e068808f046230b402e806b01e108c6068808f0586018465783b3022e33440dc8c9a824303045da40f1995e0ed45c240d1811e04840368caf06e601a4616806517c203445c28045017a330c09380c1176a00947d8807d12d220ec39b81890e5203c44e2412181a22e14047812117c2018c282412198ce03445c28127011e011405e8cc3024230b40358caf0aa603045da80251f623db44b48735014e087e2f7817c82430484633421b804a3ec403e800b80161cd2090c0d1170a023c02280bd1986049c0608bb5004a3ec403e87351d86002a068c08f095612c4030805d195e30b42399068811f023c5c280d100f1023e3b6812b02520344010815b18ce023c668831b0622029476583b7195e1ec466f8231042620b2068c121176a04ac0948f29189a023c668803700822e14604821b070a3b8c5f083bf008e01f401681551f6220fc4a789ed0e6e0344394421b806e2e1418d8121061204ac0948f2903fe2ed40478cd1077e013a0abc97d012226ca090c0bd0182330a061c5f11eb5030601e83f71f2102a618d83090256026c04f803b03f1023e05e8cc31e8202f466180c1170a3c54657804d024e2ed4047819f18ce154c7718be101863b0c05440c3876a2e14060c31b061204ac0d881b7001207e40188098817b04a409580c1176a087c5f0803d01860484657840702ae02f410d8021120a06dc365421b8186055c10d81b719a1086e061805d185a017c6338157043e2f840908caf080e0ebc82c81b3193502f6061821b00ea02f210dc21f17c2048465784071089055e0608bb502ae0c6c184821a824303045da803d01860f140308a9f0749030e0608bb5007a087c5f08157189a04845c28029008e08f4211834918ce112c64d887500e639c439b87350186337c78c85ef19a218947b98f8b0a4e338c3688ce8889708f45c287c7077a112a3e3c0c1176a00f4211834918ce2e1411e821f17c2011c0ab8c4d0052048403980c3089706d46684423970a32bc1d8821f17c2101c11e8157189a00a47b685470aa633440cf8c66847b2e141dd812b01822ed401e831b02ae0c240fc80a107be3134640821f17c2011c0148121062201cc39b87350e723c642f787890f9208f4657861908460d2463382271fc63ff41028cd109f605e4120823f078605a412e83250686075c51b802b09821d340994349825204ac0ad806d004108f60ab8c4d0052320410f8be1008e01cc39c87c9025603045da803d06360c240fc80a107be101c3e5421f86923b8c0328c67047a3204093844b043e02e2225ccaf0aa60164771805b170a0ec40938cdf080a39fc05c434981822ed411e8c8103d604ac0938067048a02ca11ec15701822ed418d83090466086e0fc81eb825600f404c4157825204ac79480c1176a00ec0958157185a086c2254157847a32bc0ab8c6701822ed418d831106922f8420381eb1902089c7bc41eb807604ac0f5444b990207ae0f580988693016c161c1151709086e11e8caf0436055c633806303e22f8211ec06b00ce01845c2804517c230b410d815718ce03045da803b047a33440898c9b034e320410287dd0c2e1dcc3bb87891f7608fc03981d5004e39a41448c08847b30b45f08c6706360c4418b83c3035606bc640822719360b1c10282a5156d086e43a904b00c232bc1d781b119a1055e825805f00d22e1461681950479030604580c117c222bc0ab821b18cd055e1a48157170a03045f0808b0896334416181ab011d) (ReplayFast.packedGroup 6 0x24e0c6800900c212ac258805d08e6023c0b68093036202f2049c31100be0c6c02d822700c231d462a841b012502f6004806100b60c4402f831b044e409c05e899b1346267c1c98144846315742f94031801a00c4004421b80b220120b1c23d18f102f618d830912f606c40fb409398ea0164642812700b601745e7821b1832102c109877720c2298201fc5c30135002e047803f075e002c049842120c9024e00583ab01260ebc01f808f063612ac18884b10ab20d2405e800900d6019c1138163204e108c1d0899f046211d414183bb198d0a0e188831b044e0c5c14182c7132e0a3c2048c25054a3252147cbc5054a2f4a141c6d5092a26a2118cc5f1796102463540bd817a002a0c6c593011d002e047803f075e1084225800a82c7156480b400b82c6024c1d7808f007e14b4004800b0462397c1d7809302c600240058045011e00fc5d4802500e61cd42f7818d00ca316c6f8816d1965063618d831117ae06346598769045a3862005c045194e0d240358067184a002c0898c9484630f7c0048093075e023c01f831b06220a0c11885590692019c113899b202e409a118c009008a058c049803f011e2ea40b6802500e61cd439c85ef0f9208c2141c3df001201140b18093007e0f0c5d4802500e61ce43e486190c8908c60228cb30c0a37c420f8c5b00ca1da20b1c03f02c600942258c3f035e41720b1c3af011e08c4090828f046201341c88093075e00fc0b1819909f601cc39a8f5d0506183c3b48eef198d0a0e0268073011e04ac14181d51fb513ee093844f80ca3e320b1c31b0622049c11480b908360e447b6860f0ed2058c62f428f8462023c01f852d0b2e187414783ff0b950a3e0478231075e04ac04d85c9013108c6047803f02da08c20c6c5550b2e187418d83111eae155430e8597031a0022118c04d00e61cd42f78009012600fc147823100d2113c27d854b177230c43ce81131519113e02680730e6a3d747b68399089e1174618444f881611745e2428f809a01cc39a8f5d0bde0024032806308360e641478df108ba3052147c04d00e61cd47ae800900ca106c1cc80630bde31ac1478c308837152c2a98c6a84630e4411890271001024e2118c79011e0ebc0498c75083600fc2258ba11ee205b4642444b811e0ebc03e4423811e0ebc01f8421879a3d3220dc3ab07623e72049c41b00d6024a20dc03f011e177c00443af801a00f400442838e6e1cd478c8f5d1f0e13ec2a58f5b18a105b630e8f0082c7012c0ba80730e6a17bc7ae8df110fa3e2465940f181ae03544a440bd811e0eac2c940ad824e3e32046c3d50b2500fe01f808f007a01f61ff8f9080df0034771403f8012011401f806f00ca018c03e841b015a02345cf8c5b182a00942a3842100e50236004806f00ca01f401f841b015a018c05e8025004e2e845d48b99011a2ee45cb873f0226148c5d28e75177902f60048063008a01cc39a85ef1fc202f41038092817b0024031881e815b00240228c7d1762318c66a8025111101f601f841b00de01f404785970012018c032803f008a02b405e8ba918b6308401280730e6a17bc7f08fc7040603c465d40bd8012011401f806f00ca018c047859700fa02b42a78127004a01cc39a85ef1eba108c60a81631fc102b66558bb118c630a401285530fb201cc66d8735017a03c203ec08f0b2e0024037806300ca00fc02285f50c3e02b40b6807d076a1434004806f00ca01c40df800900de01940068071011e0a0c78e81c30b7e170c4fb817305ee0e1637f89f4850700fc03883d482db00240378065003201c4047851d0a7206fa056c08f0c3e17d42ae80ad19562ea462d8c21194e32ec01283bd209a3f1a056c08d004a02b41da8c6318521f6466d40ad876e01cc39a8fbb1eba1fac2bb80ad182a309478d8c34815b1504228408d97622e645cf8bc1076e1f6203eccab1752316c6108ca7004a0ef403987351f7617bc3f58fc70aee32ec35f8641196d01be01f8009008a023c046806f195631d45eb8ba900fa0ebc7d887351f7617bc81a87eb1fc6316c0b680ad0406082465985610bd6187c1c2416d97ae31d45d4808f075e3ec439a85ef1fc6316c7dd87eb001201140b685970ac20a0c1c2cc75194e185c1c243af877a112c653416d97522f5c0478cb30e82329c2258e6f075e05b2225c3ab05850ebe2ff8fb11f761fac1c2c577032a1b3c648406f807e0024022800d070a0edc2a3806f00d20ebc01280731eda1cd47ae844b08a22f12225c00900d2023c203840b0846309461885970ac20a0a211c54708a10ebe2a383b7172a2e641d784218e6a3d7422843af97320ebc0898ba480df151c1db8009008a023c18d8311044e01bc0128ba1172a2e7c3ee880503e21ddc5dc8bad0f6e165c30f839901e2116c5e0406f80e200240378547076e011409380730e6a17bc7ae839908ae10842118bca88430edc2a38009008a01cc39a8f5d0732115c2f783110636089c038806f024e108462a84239ea639ea210c547076e3db4203808f1fc605b462f861f01750e16004804518fa2ec45ee8025076a01cc39a85ef070a30a40348c630aa61f6a1c2c08f18fa2f745d88009076a108466a8597007e01c4073806f0ac20e141cfc2030be50e1604783b5084233542b08597008a00940398735206a01f40568407197e0a0e30f818d830a))) (q (q (ReplayFast.packedGroup 6 0xcac5ff8ee71829325613482c8888311043254817869a1b1c34680ef102d2e365c681ba9923006c04d4c8d866e317a363c4e10d8d322632686ee843f0cfc10f4c8582b2056c0de4c818d321b8247ac8f512692456177837085ff135c48a421585fe096c10a4bdd81b22f7263ec251066e313263cc5bf0de131d600e80130131314626c8c50984306f461081c298d7168c7844c6789ae1bd2631c33918bf0d5c1258c5b85f20dc262ac3390de931462e286670de10b3e26c86f70dea16d42e282ce989b0d5417683709897194c1404c438ab2147261fc305059530d633486f096c7003405b47cf86ba2d8a20dcea50f9e106a618c25d0eaa106a616c35309d2092c1ab818305da30b43b0881b06e20c1418382c9100a08a2616c2ed04960d4c274813d027602940738c299852025209cc34b0f261d64157813902ea02941134c29862a0eba612c74d0ea200ac3c88eae83af075c0154c21806a3dd210ac2c902ea0852158c1d706010a3e15886fd02ea175c1474c198c9a1b6a160c2c1044d305606c8f10981314bc33f4c05899a177a601c66d0dc52ffe19584c701b204c2019c03301b51ce61a5873897ef142433c4bef8ea21e4413e4be9802e036a5f3c0f509c60acc710813a97c3093c7834bdd9dce0a025edc66d0a392986266833314c208f25ebc3c908e52f4e00e801301350236046829c979f003406e4bcb86ae3baa5e4c4e906a604ea09ec35302792f163388d1697833ebc7ac4bbd873a0f525dcc34306c92ed6114822b03a23afa5d6c5830dc523d638288f4975305740ad8228974b3a2472681e31b35113e116844f04512e7e29c85cc9737061c11546c78d1a1bf2110c2211f4103ee07d80f700411ace3598daf0d8e36e2359c6b30d5e36a25ccc33d1d01135626a8f26972b10fc25b42ab85561c8a5c6c58f00f121f61ae887c97130a5429e829896bf07245af4b85899216943774b818fca15ba5bec58b0dc52066272881896f3206c37e4b7585b60d925b6c06302012dae277814696cf16243714b6389de03fc0a34b5f8bba085a5adc58b0c7529863ab8a609663048c3aa4ac7873a11da550c4c715412ae62638327154303540984a9f86760944546c2f312611d2e3a5837094f70d5c12383708cbf0ccc76244b5887a1a4432f84b494cf38bc3768e2c94c3203c377403f807e07da52dc05d0201293e18a81f6946f003c05949ef8f261d324cdc25112630dc41ac814c921f17741cd48b1875615ca457c1c5037a017c7cc489183160b22444c35f1d8d05c62de817090fb1a6407f82ca90eb03ac159483b89d23d4232ccf830cb1098e1318296825b3b3c096481f8aba1aa2402c6830bae1bf2400c4391f7d1fc62df86f68fbb163c37147d78b1618ca3eac30d05291f1e05887c68f9f1df43a947cb807203723e4c315060e0c6c3ce47c7815e008225ac2650c95100e498851c869f0cec7638ed504ca147210bcdf3069e085a1d4c00d006e0ea41ea41eb894612d40f584028f3b3b5472483208f0f38840c2476d8b1a18ea3b4c16b037d1d162c486388e8303d409c473f8036041a39cc0f509c604ea39bc51d0e52063c16447298d261a5c28e46cb819a096c14c46358b121b8230ec16b038905c619d824902e218660e581f88c1f17942f3851c883f136420f428f86ae0a3a2f8c54914b517b61978fa48bd70ed45fb427f865209fa056c5230159177e1958a4e87970cec6ec405780ae0f2a2ddc0631fdd153e02586348a8701447fe4505865e106a141c33d050508f6199823c89f7016440044f380ae1f5a0c6c5390319051629d814488970ce479843a787a2418a036c06d074d108e0218e68883f1b941fa83eb1ef61f1220dc4cb0b7510262658ecf0b750fee78e859303ed0fc626280d5066604c21d7c1831f410c5e268842909f10ade15b851d0dce099476342b7830e179c77042b589c603b409d428f849e3b441b8409586b60252141c66b0de508f62668132843f172437b42018bae18da0c6c03b03ea05ca0c4c3f107f612da0c2c2b705fa0ad20b1c04b1fc105160208e1c82430174795411981da03bc53340bd8b2e21ba056c5450d5e15ca049c00d074902360d3829880fb3cec0be40458d8a15ca018c3f50b95002e047800b0062080404680450bbe2de2022c08d0062002c0498b7d008a2d8c5b88201011e04a425584b10256049c1c88407075a07c45b6815b007a164c010806916ce11cc22e8a7b0b1a06240c2807d15710236018800b01260804047808d001600c40498b7d17022dc430b804516c60804047812b015a0d245b682051fc61dcc1ff87890142075411f40ad807a0802049c00b0062023c100803d024101f61018209040a2e2410f8b6c808b002c0188201011e01f40068121001600c403e806716f2018c5b3845d00ca2db42a984ab096211cc0228b7109462df41d68dcd07961f645c487b90f6e2e4481b87eb0aba39ec3ea82a116ea3ea427c8b8d09e61fcc3608b311702163c5ad407d801600c40568200806300c4047809300fa0022049c075011e0c6c255831109620634004806100be016c02e822708e6024c05e811918fa31d460c814520d104660c680090622017c18d805b044e02f40498061095612c402e8473011e049c08c814513de30541028bc4828b05841dc8162817b018425584b100ba11cc4cd84851345) (ReplayFast.packedGroup 6 0x12840ac81650a7e338c28e85410abe097c73986cf0aee3d0c30b8ce1048633220b2c1650dd21b9c0ac853f0a3a15042ae828718b231bc73986bb18d215dc0b0861718c10a1e12f8e730d9e15dc30b82870e4e32c40b08ca8850f00040b08cce84bf329463886b90a4215dc30b825e82cb05946498cb50d9e3d0a0b2c54702ca32847398ce102c2332430b905e82cb151c7a185ff0ae214840b28dcd0d9e097e64e8161192d05963678c5881033d742f78fe318da3bbc62e407d885610a4313861f0c46027c143807d19fe311c6d880811ace097c04f8db51b3e36340ee852902ca36a41b1803707160e2429d84cf1b6e1bc43768277152e3afc5474165806e05940d08d9682cb367c2a985430ee23c640b28f5b04de00bc6ba8be90f35097e214842b1e390206311807d0852027c21582871f9a33fa03ec2870852027c30f842b0bea35ec040807d086633cc12f87e48867340429084330fcb0ecc67e44339dfe33e410286c91ec501f61438429013e187c0408d010a4235ec21585f500fa33f412f8eff19e628d467c407d850e10a404f861f010234042908d7b0bea151c03e8cf3146a014c67c84330d9215b43f18f5d073211447f4845719ee34141628104886702041438f5480fb0a1c214809f0c3e020468085210bea1f9403e8cf9044a10ca03ec05900f91f961438081040610ce7aa80b8810310ac7e6808087cb07747ad4081886610ac6238429013e0a1c6bd861f0bea02041f28037071614ec3f2851f1b7636cc6cc86bf0a8e3f147f147e58a42311c1d98d950a923f8c2f787e30d9215ba1f2c3b31ac50206214809f085610442fa8a990a4a02042a48a350ae235a43f281dd1e320f92040c5251b3236540ee854701020f9254cc42908562a6478e8d8e953317d42908a991b2a358c51ac05114692a66290842b0bea151c54c8d5f006a15c43f18f5d1eb211446ae4a998a8e148421585f500a628d46c180351fca3d642288d78946b081403e44338856017a1f2ca99146a2a6c0b28f5b07ae132c195802f08660f926bdc61f0c4e10ac2fa8cfb1b4214846bd8d9300bf017c3cd4d7b9b36311c6ce85491b4a1b242b687e31eba11446bd8f5900223b9a6d2c05d1af61b247e984509b37311c1d98d9c8d1704546bd4287885610a431182870c4e01c47ab42bd8a763c9a143c429013e188c30f862708563bfc7b282871b3a36cc1df82bd023e369a15ec983032a07746c44287885610a4313861f0c46027c2fa8f650a8e0edc1438da10a4215c43f18f5d0d1616b422b804d1fd2114408d8da51af635c415e80691e551a2e08f8d9a850f10ac21486270c3e188c04f8f65076e17d4143898313d23dac0ca8d8f0d1616ac01389f71ade134c7fd86f09ed701c478e81c49ecb3bfc6da8db1076a3d940ca811f1b513d966cf8d8d03ba260a7aac429013e188c30f8627085613b468084f71ea93d8e2a4856f0fc617bc2a184fb19e6097c67e4f5599fe3d547abcf1d037d3d563648b61024e3bfc2b08cfd0a8e0ecc7ec87e31eba114467b813f19e6014c1cc8fe908ae341479e82c50bca1aa439f83dd1ec53d4e17a8be09d033a0451685ab14013a062d485a7140901f62a4807c96bf13a41a88df30bc21d845bc42c1862a0b023b9c0a716bd1d0e19e84d31d0111a62348aa2812f150c04b87430ee53d3634c81009e77154c7c24f3389d636f275fc3351d7e0dc25e7c017179d1d2e19b874a9e630c3c1b84f2d86721bca793c4cf1d813c9632f900902753c862ef900905693c6e2df8c349e230ce43f84cb3830632ca785c55907413c1e195813080f7014c03d4e23867e388a3a0c34b0e8111061958fbc84d709ac2204eeb8636002c2d1830903f93b9e02c8f2c81e7018c0794409865e1022771c34d15693b4614b8ffb05293b2e19781329d8f14ec1c74ec5802a003404c4ec38ace147275fc30d06060a5a04ec01b00220272063c0c701b919960ac8ebe84cb09943324ebf82ba07e275cc5a300153abe298838c94930d541ab87788977130425e84bb14911e1628687849d4b16e42df838e837705640dd4e898716004c28e4a958a1e14642e94a4d8a122a5225fc4bf098212f452646658cca394273fc5370ba506ee0ad81ba9ce314dc1c34e6f8eb23d42564c49115911cfe00a873e97b719745ed4c3589ae30d220dc0910b52106a612c12301b230945ff4bef81b22fbc5ff487590ea097466a87949cd7194c5ee42b986420ae41134cd986963362734c53d0cf1397e17682f304d928de02d8a3700f1392629c817296db02cc5b64e2f857e0bea5b1c00f16c502d6007800d016902ce00d80170165388e2e386670de538863648e5297cf0d2c5f3413981d604e2363c34d0d8d38763268bdc9c3313bc7e54de38d32040a6ecc339122b0d5448a4db984ba2f72665c33905fd099e1338cca9017202c6684daf8d061b626c5c161037d345e348843d08e133a634886951cf9338e2b18f6499bf00d47ac4cdb90761a1c66cc75d0f2e21d266ac1c906521c8a43ac25d05ae21d2668c32d0ddd332e17883ae998f0b5c140481785ae205a661c5810dc132fe321867e997706540fb47ef867e1fba65bc33f064132ce17882c897bb0cac5ee8bfe816f006c00b80b6995f40242ef42b385ae0aca655c74f0bbd329e77385de8eab09743aa4c9b8656034c5f785de982b)) (q (ReplayFast.packedGroup 6 0x17d4090825f18d2305c6368521054615cc3f18f5d09e608c2151c3b7046308c462e425f8bea048435d854500963e2c2f787e3022630cc6178fd9076e08c461141218dd21b9409042318dd221ba109c1ab00a62e0c5b78b69050e084c1088b8b0abe2dec1d987d884273f1c2f787e30eea1f4c15386bb0a9215bc27f8e4484231ba437285f50bee2e1c090c1ed173d001e029800702420e5c5c94121850e158c09041ad822630aa003c28700a6001c5b781978226305a003c053000e15745c98121822630da003c053000e02040d5831906260b1c2b48121054a047c5b44121895212bc2398541201e17bc3f185090356014c37486e50d461aac0d681970242091412685cd02262e0c5c58b870a4217dc2b741ad80a6308c0898b7a82431a8c3558541201e17bc3f181ab0466014c0cb81210bea06b4089820d87662e0a0d6c0530aee06b20cbc6ab16d230ac61983b71e7d0486090819702262e2a0cbc213041a08440cb41ad82262e0a0cbc5db10322c22090c6e5157e1c04561408186320c4c1638053063a12a437284af02b2070c2998081050e16042be85550ab208a423d8121194a31bc6478c3719de0a941038ac10dfe2b0a090c31306320b1c0908197063a0c4c1148c7718ba32d415382070351065e18e83130452065c60b8c6d055211840d485db1621065e1538197186606a41038c1a83532b043428aba832f0a9c23086bd1625048618e831304520c641638c7318b2307c6498ca1055a1184118410f96ee045460f40818dd21b9c2ab851c80a7065c0d481ad00a60eac0408121021e0a8c18c8313058e0eac01a831d0dce12a425784730d5214fc1c5855d0452097c1d98c7718ba308c65a82a50bfe081c1dc8abf157632a421484811579097e1d98c9282ef316465087711be105963558df4821f04840408053035a065c0d88165095212bc23d831906260b1c1d583b31a46324c62e8c23197a05dc152845f021e2c4c60084530dbd08c61038aba82ef1ae43678ca48103014c04081b1035231fc0d68c9906c606c40cb8c65035a326461582a506260c740d4803500a60eac18c82c71f2e089c63f8bdf040a0c2c1b88ab482cb014c03083ab1bb5058637485fc8243014c040c3ab19bd014e0d8805301020594656408180a606c40b085ef035a32640cb8c65035231fc0408c2b1eba01642a984fb1cf63cec6f8854304060a8409084571fae335a0b2c053036205842f781ad1932065c63281a918fe020461586e702ca2f7c10280510a8605e47c585410542188c66e41658362065c0d481ad00a631fc0b085ef193231940408c2b1e8e05da040c6e900aa387c1528df10a8205e41cf8cd680a705842f781ad0352065c37483130632097c02982c7010215247f181650dce12a42578c1f178e016c1188c37072e308c23980590d5237c42ae8c32846312a42578683054e1c9c23a817b1846081c3048c3282cb015470f8fc702fa37c46508ca5040608c2040c053032e305c0d6811718b1014e0298541050d014e0cb81a9035a058412f85ef0dce014c0408fe302fa403c10182a1024205943f2c5630c4711bc35441659eba17bc6f8900f054205f41018fe309661b9c25484a1095e0594354855d10062f8a0b2c4570732200c5ec4121854206b4090814f90062f52090c1610bde3e2c4018bea8103014c0cb81a9035a058412f8f5d024231741cc84570102053c374831d0626157431185f28103020439d8bcc829f065c62e81611eba3fa46374121832e06b462c803506260c641cb82c9050e048408e8bf482430174090839d00f1014e0a78397029e065c0d481ad02c2097c2f786e900a6016451a81650fca081c1188cb48fcb05ec150880282cb0c74189816480a7065c0a781a9063a0c4c02981658fca08a2029cc5d00a63c5c5e6414f832e06a40d6816104be17bc0a78165146a31740298bcc946b3f8c02c8bd882cb0c6418981648ee3324c02c8c58829f053c0bbc3190626065c0d6816585921ff20a7c14f032e06a40d6816104be05943f387890bde00d418e8313044e05dc3b88fe317d60a9c5ea477198b21dc463083c91eb11dc630b82db048105de0bb8770829f0c641898197035a0b240d4816104be17bc374831d029e089c4cb87711fc6081c2fe8be48ee31ba45e682090bfa31b20a7c3190626065c0d682c903520c74401814f045117f62af85f284bf17bc189831918ae31cc2a4825f0592323c1538f8b1cf605ec0288c7717a20f140a78c870bc22bf212fc5ef1eba097c63b83978ac60a1a12fcc73072e306c27d8e7b1e76080c15084571fae321c10d873b17a105860d681a9032e06c40ac87e304be31fc62b8c730ee2323c2a4904519161ba436785771fb23f24641855d02c2321c2fe8c7a8ee3152435d85771fb2320c143816118f61c9c219c5fd18ee157c643425f8fc606b40cb81b102ca3264632825f195a1c9c0d88197035206b43f1816504be32b466e84330ee21f962ae82868ee331942a9805902fa1ddc3db8f3b063a0c4c1148cd704362f7c05c813f08ba30aa311c73b044d10ce0d88cdd032e31943748203040e08c466b42878dd21b9c0ac853f0a39097e0d88197035a06a46328c990dd20c7425986e7063e12a418984a10632056429f83c519c6147466e82c90abe0a9c1148cd7040e2ada0b2c0350dd212cc373831f0952) (ReplayFast.packedGroup 6 0x15c430b843280ff1ba4259831f0952128463d8ca9199a338c2af8ccf19921abc2ff856e804f044c1df802680c714842918ce5199a054465c40278226001c0d386e909661b9c18f84a909421b940ac853f050e009c031807f0abe338c6438c8f015a322c1458e690d563cfa03fc06318ee410c64580738a7e1b9c372828b0cfe114c08d8bf880c70a1c3f18f5d00c6321c2af855d18ee39dc64740638a9e2f443f18f5d0a7e1524025900f0542058c10186e909660c7c25484a102b2200c60d8fc701de323c2d68ce318ed009e02581130a92001c0d78df1024203cc664861700c60a2c1448ced181a148c013857120521882031c04b1be23f8c5f2853f0a92403c15086e909660c7c25484a102b201fc6778ce3196a05dc7788bbb031a33842f887e31eba3cec0778c3300c601ca0bbc7351f763d743f58f3b0aee115c35586a280ff012c6f88fe317ca0a1c37386e50d063f1c2b48c3300ce01cc5dd8ef11f761fac056857719da1aac73440738096063403f8ce11e5217c406287eb181a3eec013807281e704840898fe3050e058c10185490096403c00386e70dca15740bb817f1de203cc0d4814f015a06b40f8818d175e07b45df41f18dce1b946628ce503db185c33e8e68835b14fc37486e5051605ac6728bbf07fe174a0d4c113000e1524025900f1fc60484143855d02ee058c101817f01e61f8c7ae81a881e7012c77882a117d6333c5e1861700e6009c6088289031a00042f887e31eba3cec22b80ef01e630da0bfc5490dce1b9439a8fbb1eba1fac79d80bb0bea15dc2b886ab0d12148c0bc8cf082ef0a1c2ae855f1fc61b9c3728bd9197a32a47e38617184605dc7dd87eb015a15dc65c86ab02f30a2c734417780c6012c77880731756009c03f8de9180104860258df102263f8c14381630406152409087e30fd63eec77881770abe15740bc8bd9197a2eac7e3807f1e06308a0bcc287022615247f1804b1be204843f187eb1f763bc40bb855d1eba403c1508f3b08ae1524228811b1cee30dc60880f317d505de7ae853f17ca2eec80d807f196a27ac2288063186504860258df1050e14fc0898007035e069c02986e909661b9c18f84a909421b940ac814f024215746718ce1196a0fd42e987f30ed233b43698e688243053c0258df1050e14fc37486e502ee157c09080010c3e00c20bbc2870ad20544670414f8c1617c2090c28702c6080c2b480bb0bea1ad42bb4113800e06bc0d3805318fe2e0c6328177029e044c14385410abe15746568cdd0fb230ac09087770fb62f7c025817919ba154480782a10ff905e637486e70aba3b5c2f982a1040605e2089c113029e001c0d780531706069c632804b18fe335c6f887771f763bc45d987b70a9a14fc80d8cad08a205fc6154113829e001c0d780531706319402581a718fe33040898cd71be218143bb862b1f7607540398027180e065e14484228227001c0d381af1982053c63286e90dce05640cb81130abe14742f485390c75044e14381af195a154c0298b83009605642ae8cdd0fb230ac02181ad0c42044c39a41ad80c600940138bb30d4e301a0d4c68d1e75065e6328c7f0dd20c74189822717be17cc0f8855f1959053e1d58007035e014c5c181a91a46001c0d78c6500a62e0c0d384a1095e053c211828b051211520bbc007035e05dc0cb8c2a83530ed46564197835e014c08a8b8282ef001c17882f7035e014c5c181a702ed05fe632804b18fe0c74189822919ae37c410d877717be3eec0318ef1201a2eca0bbcc65063a0c4c1438423029e32b40bb855d0452335c1da821b10062f7a0bbcc6519ba053c65682870a82012c63f8e770f7240dc3ed817d17be080c401414f83aa0a1c0258c7f0abe335c0a78bb303ea334c2fc862a829f0a1c2af8cd703aa012c63f831d0616022c0fe862b02a2181466040f380c6031410740819e6e16ea003c0f3000e02040298159170606ac299810f16f60a1c5b7855300b22dcc18e8313063216042be85570aaa0b245c9822917163e2c15382070eee2afc0d487b708ae17641cd410f8dd21b9c62140078102047c08780530ad6070c040800716de016402982870a820ecc3678727172615745c58211043615dc5b287e3022717bc7ae8e7b02fa1dec1cc410f80a603cc5bd82870abe2e2c254853f02b2128437484b3063e338c37d8b9281e7047c040c00700a60c4c18c815916ee3164025828701e6324c04085590abe0b240e18c991942044c143855f1942156464c85410096043c143855919320efc73040f3850e014c5bb839101e632640d585570aaa31cc65281770eee04863db8e7681e70a1c2a0805316ee316402580070ad60edc0e1812101e6325c73087e30fd617bc7ae8fbb02fa3e241018bd500c640347788ba681e70edc37486e501e617c464e81ed0c5a2e7a079c3b700961f8c2f78f5d02fa0e641018457089a328410d80f317a904862fa81210c0e3272089c5f50bee048464e410f8fc617bc0be854f0406053a040c6e909661b9c18f84a909423774237856319c60eac354869f0a3e161c15086ab02fe3262003c053021e02040d58007042606b400386fb000e0204109819704be08c40258eb7077a044c6198627184d097e118812104be14840898c2e84bf1aec2a2856f0fc617bc12f8ff5054631b212fc19700962022118c6bb0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe46f546a58292187442e884d10421334344c3531e4119f62668f208c5710ac3a2462382b6057c0bd46219bd6046c68c461d899e13ac310861d09f118862758019003e36f47a6844c8c3b145400c8f1e8c331a34159460b8a9e21742ffc705106d17f6178872c8b5b133c27c457181aa035c433454f905e004c00f80db0bfa16b44108849065616dc09b84d30dca2a84246847f0e9a1d640a583390896213427584f90a9e15c4482454f82961464287815d02b2109421585cf03ee153c1b482751da915c62738df31ea220b441982ef0ae116b6269866908aa16b482b45fd803e004c06d84d3104a13b40a484f9106e16b4424848d107a10ac2f8c70f10a916b62f885ac8bf3109427c45ad89a6143c009866908aa16b4252838b0bef10ac27c45f187ea30d22dbc013003a026410f8bd28b5b146428782ff186a0cfc2e7459b89a60c5c21485bf1c7d164e0738bc88a9f004c0ae8159003a052c04d836f03ed0a963348ec084eb004c00c801f024e15cc06d854f0202164c13a888d01d6307408e8bec84eb007c00c81270a9e040413a8c1d02222fea13ac15b02b2166c13a8c13054a30e22cdcbf3054a2fb22c9c01f0032049c2a78101002615cc06d8869119e034c5fd811717d9153e188812702b6006400f815f0a9d15ce009801f02be056414b82950ce203722b8c15b0032007c0af835b1f420b2476a86991515066612481988adf22dc2b4c8ab0ca222ea2aac8ab01a6218a2a7c2c71bc60b22159c25d0565150e16a8db88a7f105c6954539944e1a1c4e745219d0226144c785a51325147e00585a3150503a611680e9044d13fe1168ba90f8d13ee00a800d013513ce07a82d90d120d2c3ef44b38ede1152257c4d309d613e461a86691e4e36f4020824283e70cf437a40c38052012c061900e83d307a40f9832089030cfc3f78e230f8a16dc28e447b8aba1f142cb80e488c3165c2af851c88b3162436c44518b1618e2226c4eb0fd907f619a81fc88670e9428883dc88373c540068fb287ff0bac79a43e5806e0e2213cc00707ca3104629827917e10f96651827704f62ff21dbc007076e30f45d181e319050ede00383e5076e313a1f2c1dd03b62eda1dec007063a0c2c0fb8593042d0ede0ef8b9c873f0e7c2f085d915b10e7e56885db16a10e6e284869e872f035409741358666024409a431f80223eb2108c69904210a2e1aa828a85870b9c79a42a986ae091c77042a784ae3132151c33904610a461978aa085170b9c7b0428986a60ad2143c25705f23a5212fc33918b5096612b8638842f0c7410b423184ae0be44984197866a065a10dc2510c39085e00381f882670cbc0ef813284270cbc20d414f848e053a108c2f11ed1083619a820c841f30fc48a420d85ea0dc2103c34b19b507f63ea837083eb0cfc2e086f283e30cfc67541ed8392029c10b41ad882e3a1a0d4c4d7034f170478441998b8218620cbc2e70d49063619a818c832713645cc418d84c20b9c14c417f84c20b9c0bdc355058d05e62c4863a82ef091c774416589d611c20b1c67f0dc50586275847282a33a3472781e31b39053e1ab8f668243134c089c4eb09f103ce26c86f4815b095c62d407f866a3d4a039c5970b3608b2031c5090a22173a029c0370f5901166ef8454808714a41f2403189a63152013c69508e1001e0188027000e06540ac853f0086047c64940438dd21b9c7614031804e001c0298b7b0ace0a1a013c007032a064c0cc80530dd21b9c25484af0722009c5c18b7716e6151c02186cf00621f8c7ae845116d214fc1438f7f030e062c2b28b8b08e20112018cfa70aee147c01840459dde11645b24043800e0664029820d004f009c0038199032a047c64c4027823e001c14385650dd21b9c29f8f7f076e06540c98c73194232942ff86b90aee1f8c7ae8e76800f014c0138b6f000e010c08a811b182e40645fa40278226014c013807316f60ecc0138053022601143f185ef000e069c5b9807316f601646f88b8b09f6080c03f855d17263f1c5b485491fc62d9403182a11eba096479d407f8dd217ca039c0730abe0a1a039c053022615240138007034e2dcc02287e30bde018c15086e7171637c402a8b6900e61f945c94073804e014c37d8b8a80c705ec73d8203040e2dec0b08b8a808b014c00380270226011435580630d7e2e3a031c6e70dca05e2018c6e90dca17d430b860b16fe00c45c34045804e014c29f8007034e2dcc08985490dd21b940228fd90aee2e1c2fa86170b960fd45bf4045804e014c00381a716e6044c2a483ab008a15bc2908b8705860ee45bf40458c2e182c5bf82c3170d009e0898045076e009c2f787e3000e069c03180732086322a039c007034e044c01387771f7617bc3f18045076e018c0258ef1029e1fcc5df81ad031a3392031c6e70dca0a2c73480730d56204a022c0270bde1f8c0898549000e069c37386e5008a018c1458e6900e61aac0564063850e14fc37484b3063e12a4250815900fe148c0318c8b19720ef430b8ce30aee1ae467840ad877e204a022c4110dce1b940228063051639a403986ab0c2a0efc2bb40458a921b9c3728045051639a40b28072808b152402280ad01e60f0463b404582a20b0c65c83ab008903ce05683ab0782053c65840ad8a7e0c7418584a1095e348c148845503fa065a03fc07f077a) (q (ReplayFast.packedGroup 6 0xa56069882082b7007442a815b106e092c14a8251105a209441485c91089056e169815b0026057c0ac83610d4e114c287833d052e19d40518859058e0b74419401d8466093412b8253003a20dc41485150b360b4c119824d04ae00741298829106e14542cd8013003e057c0ac86a708a60cf4071c0e3052d1a9e41b82e1105d166e41b882d068a2084372840906ca21043d487ab0b7e1d643a788451be620940938ed5067a20bc2cd8bff10a2212461a871f10b1042e388810a84cf0ce416740b18c72165c31d40af816202bc01080fb04cd1a962c5824d0cf3070c01a81bc8cef1a4c13482ca8ca7135c3348c350b7216bc37a86d9060a15e4728851c8ca3161c60143ef81060fbc7a4464f89da052a311c4391f9d182e1248ed2820f0044006810683d3001c0f44397898e0e5a09ac4cb02691736093888885830c3416045c9846e1dca287c33d0a1d044e26781128a3f022c28f42a589ae0a922b7c33714f50b0e1aa82c28a370c3c28d42178616085a1e4c3c9188d0bf60038c3c856f0cbc612417182e20ada15cc35b0571085617e82148ad30d6c39b451b863a1f220ccc33f033114663728cb68a2b0c9419388628a1f057c0ac878289fb1a9c00444f38e421c74428831110b106662e0866481330cfc0cc401d8026007404c8bd304a6172226cc25702a5114e0af81591e71028605088fa8683134c27c43118e8605ea14ac1270dca182a13fc15f02b20cec14a427985ee05ea139ceb509f107fe0ff862d03ed076609187a90f5600ac3a781d91d9508163858705127d075e11a8364803300640048837040a0bdc0eb4205801220dc0eb883702f60806388885083af1c2c42c41bb89b231e2085c70311fd038639882b081431c1c47b401983763214009801901c1002630e80a105e6002418180a102be056414b82950a1e146c08584530ced042e050815900120c0c0af8295052e004c00f80e38cea0372050c00906b22094050800906ae042c07188a8821718740048355068220cc0928859105e20a4343887481c70d541ab88c1117e04941ac8019003e040407580e30eb62f22071c35506ae230416b825d06520d043c7872304fe0d9c71540a181422174381810b02f600241ab835506b20d04459889f11d2231c46b825d024a33543ad883a814319340858013003a002418186f509b20284665835706aa0d641a08829003e004c071882f0652075c44a8899111e222c43084fd04ba072459841d7865204940eb8877118a239448881c91861075e092832902b2075c46088e110d2072427e809101b21d341398d6e83af0494194815904ba080443288c317fe0364048874d1ade075c6b8420184ba049419481c900561d345ff88208217042c00488590c9a00c418187090c9a235c3298c671241042e004835706aa0d641a0856f0b9a080454a810b127e237445288ed119609740928cd50f2a1c24279862304f224ba085c20106aa0d5c1ac86ff080604942aa85cd0a361454350834102b6006400f88db1192097466a875b0e06188c13c810b125603d434687411c520814718427986260c4421c84eb0311080610086a50e021c1c49f420186b20d541ab834104f2080428c87030c4515564758651119d146628c8515085217cc31b4403914219444464201927e080421487090c4509e613c84030a321454287851b1d1109e62e684cf04f1100e2e68379080610ac13cc6230e0609e2201c51b0a2a1a8410084030b5600042aa88eb0d1a24ac38181130c4515563288687119d100e35d88d2840324fc46e88a511da232c194812509d2097434381c90f4a207410086fc84f31c2449f4009801209e420186ff10b1100e372885c84f30be4004827786160dc2004c01302ba00640af801d04ee0ce4190800b0012168c37b80a084ef09dc0ae801902be0dac20142778c9e09dc2aa88b511760cd413c88b702f61c5c4594279866a143c28d86ab0ad219e413c4555990a0cd4287851b0b1619e445b856f04f30cd445582790aaa0b8c702427784ee193a35dc6511231100e1908c75001109de19a827718ea1aec0bd8c850b16163c42e85190a2a143c28d85a70806124448546bb8a1e146c0ac86790d761b0c36f81dd0d7a361a36fc5a302b21af45d246c382b2078c0ef8e4d0d7b1bb4361893e8d771aec0f181df1cad1aee6c881dd1b45193e0ae815f0d760c822e6c5cd127e237432989268b9b173446a864f11b509de00582771da917363288655124509de35e83350a1e146c1b582770dbe19e213bc821190a20bc28c850f002600640ac827900f2163406985cd04ed1b7e42e8c850b1605ec428871710a909de7008e1304ee37da35ec36b03751aee0098019003a026400446a782ba057c19b86651d720c82352c8d9126e194449d46239266235c32889348b93172419f86648c170d6419c8ed48b970be43ee45718a32143c0ae815917a6172c0ff403f866e004c0ae8159003a095401f86648a9f2214380888084f3004c00f80da84eb04dc0a5417b8a9e143c009815d003e146c0af860b0292036c0bd867f0d4a0dbc1b6836904ea0c8413c88d511ba219c446835309d215c479280e701d6188c46746a58c16187617c815b002600640ac8b8d190905ee00f80130c16036c0a4854f02b600640af861d020620bc352886111361a9c44782ef02f51a9e06982d701de) (ReplayFast.packedGroup 6 0x137c3d0844111be0cd417a867100fe23341a8813b117a0cbc0e481310d960c0209dc3e30eae15a427e844111be0cd409d825512610f8e27e85690982048c1bb837509be126a19ec1f11996212c152c48b0ad107c62b984fd0ad21304091837706ea137c381833d0f4624043a682a507c613f426b8f1b03e223bc28288ac854b13f42b484c106ea0ddc09187a30e9a11f427e856909821e9c15288d1019a3c1a23ec47d0ad109a61348a328ae71c442b4437386e61d4a2b8c6950d2200fa07dc1d101f515a609d885280ab015425b85990f890b6612e82d91cd515562e386f889fb13f409d887e8a2b13bc07e8146839f073c0e6827089fb124c441848b10f21c44381886d1996221a19ec711067911f624588f087c723cc23e88f087471c243868938867b1c3447c42b58e0624a20f7c70911f904ee0f7844502760cf42b4857083df07bc09d833d0ae507be0f783a302760cf41f182b50ad2241a1f1c13b067a16c448642b59996052415a84cd10bd0ad6091813b067a0ad444e848511250ad609d837706ea13a41a9879f0eb60ad442743a3890e04ec19e89090d5616c209dc13b03df0e8c41c413b89d60ddc1ba813b082213e408984b909a605244118123104e212c42f84e903de0fc209dc4fd06ee0dd40a48823104e048c26584e906a61e8c09d874d0f7603ac28285df07c620d441588310b46065c22582550bfd13f619e8555120613f421c848d122513f62aa8149112e13f407588e301ce13ac23a84730ac61a6434d891b0e0e1bfc48b891d01ca112a27ec5550292225c19e8903091a1254489891b199613f428a455589d6134418b84f910ae155420f85f88aab0cf421c85548bff215c2fcc70110bd17de3038b8089fb13f444384cb123916de2758fca8ae721ec24288708a3b16fc6288b330c6e196c0ac450f899e10e43a184af0cd212ca1d1c50f0a3a0cf441f8843062e13ac242884e87430e841d18509001a0e2a2b8c47f121115a62468485123d147628e85b70ae615c41ef833d0e1617c42b488a28be3133c27c84a50cd2078461a45b78ae2133c6ea451d8ae615c4208850f1c2a1c2c411837706ea048c265885b1056211c61a80910a3916c624284951259166e2b1829e8ae71c1442f419d87120e1c006819c8ae30cf42aac84b091a20fa28ec4e50a39153e1c38e710a761bc228ec5a31fb913ce20b840c895310cc007838a87d30c9c1708ecf0bbd0cf619e854f0e1e0fa219ec4a907d20d8419e84f3114e134c26144f3895213b41a0885e8987193c27c44a98e0a0fa641c8149067a209a1b9c7bf07d10cf61b9833d084a210a19ec4f309a613e4275837309d204941bb8375109e210c25488390e1e215c3f8833d06f2208c418884b17fe131c0f744a986e6210c274835309e61bac7888857104603b4383813b10b6131c254437389e6134c2aa85710e0e17d427984e90dd60dd420888470a3a216c22583730952168c3e184c30f7a0f8a2b8c4f30a9e15a6269855589f213ac2748353109e03b409d84cb1045153e21588568a3b20e4287c70f10ad13ce42f850f0822109421584e909e5143e287851d01da213a28ec85f09d20d4c09d84c9099a14741bc88728a3b217c27483530276131426688788a2b0d4c274813a8a1f13ac27c84b9093e044c42f850f09d2049428a86ff124914561bb83750f461d341f8848f1105143e275885f024a0ddc1ba84e90f46126c3a687631ea2143c34c859308e9143e43583f111cd04ee092837706ea126c3b1813a8a0f13442fc44f389e613f626684c910e513ce092837706ea1f44397884706e70dcc1ba840d0bb2215a254c85f1996212a240ca05082a284223dc25302d622ba230c3370159114e2ef89ef0565100e2da803e88030b5c16d8ae681bb1b5c2ab82bf202900e601c8c9101b90fe63148ede87970fd4738431188be116c71942dd9c66116c71a427b84f6034c06b8a4284f728f406a8aea82d309ec0b442cf8c7e1ac472241698cb205a2133c5350b3200fa004c00904cd02be00480ae858f0024329427f8012118213cc00908f508160048480821f0024087420180122f6a07dc00901f506660048ce882f70024167417180121f1a0afc00902e105760048e7c82b700242b441598012183a085c0090e5103f600480fc81cb00247cf40e3801216c2050c0091f91015600480e4807f002428e40218012008200fc0552009006680386f4802717840f64009802600640ae801f02be002401f817b04f20f2c13f8ecd0ce21f2a01fc03f00260064050819901c620da050c10b007f0024009861c8013004c00c80a100120cdc332815b0b6e00fc2b8840107f2056427e84a909f10566009801901420cdc332800902b616dc01f857107f210042d1854f0292022c626815906ce2174530823d09f219343a684db1d7e1d64100415b90a21c2442c40a1802600640ad81990be20282004c01302ba0564283800882b7056c10288fe852b13ac18b420188063d442aa410b821623d20adc2050dfe23ea00ec4cf0bed004e009885d0bfe004c42e836f06da1c0c37f885110b215cc0bd4013803a216400983690e1620da00ec01306d220dc18882008027004c1b78837003a038e27988548027007442a801306da13cc41b40138026007c0af815902b6038c229415b905e056c3728ed50026007c14a80db17f5))) (q (q (ReplayFast.packedGroup 6 0x1cde4ad8505131d100620089468e6b254c28289868b3f167c19044dd882a137235ec32b0d790fe629683f88b870d342e142698d2609a230cc3c51cb9076619781d882bf09340af45c381de186227fc35f09fd17060698f248b330cbc3aa453f86a2178437e840d0d06399a28aca0d0bb6267a200c50512f50c062f0899c829f276420a89da813300dc0df40118132087c72d8011191a16c204cce5b0022091c19b835706e20c042008099007617042d84099829e065404c85b0880300446468e5a8603396c0088c8d039902a600580a91dd506a638189f68023311472d801108020c040d485b0880313c40a684011cb60c0400844319352029c5074209935237cc50741cd8e121c3451540b7806e0e3a008ce5b066e13c4128801116c602dc05c812709de0d641b88a9f0a2a036c05d8209087207342e1420989e2170c20c8209043e10c42058e0b0c0637ea104c70914550046278814d09e2396c128833712622a7c09384ef06b2004410484390ae6073610f81cc841302ec27880df083215cc10f8431081637ec7058dc70c0608244d341cd866e094462686e509ae12dc78486f50b32073429f43fb8d3632520fccf1d07f607e2394c2f31e623b32393c70d15b51c965a985e115b51c8e3818ade89bb137469547218b0a00fa38fc55f0d851c6e76b855d1fa9113e2458b5485530aa42278cba8077091c0e58337007502a62d180a880c300dc03c805d00c236f227dcf3d08e505de7d784fb0e3500ee0bb803b03f1145619b82f91335006e8048f068023006c00880b70a2907360e683dc8e3b1bdc23a471b9922040238bc57104021b7238ac0371d8d1be63818b568def3eac23841e783ce07ea379c4fb203d1bbe77f84708dbf016c72346cb85f2330a361c639016217ca0b1cfc302c5190e3218c0885b327944a689c313ba0b644d746bd84ba034c66340e185ee038235dc0f904d91a9e01b83d482bb18e431b857902b91a7e3378bac8d0f158c2ab83d48ccb10e4238806b1f9519662ac84768ca7348c0fd403b80763e4a303cf770c0e2862325c94f13da2ffc4d8461d8e1a285a2aac1291729107619f86670aa91066078895501a626da205c40b08321054500440b941a10744fc42e58816283a122c2e5048a187457d45fb8bf60702172c24505c9191e0b582531d750b9617282e115c518761718ae08c1f10545074503893e140a303ca2f0caa26fa200c48b09262862122c2df080107de0e5824503ed17fe1a383511dc510f621e8474887f10f43254271803610fc13845f980c237822eec1cb049207da2e1c5c30b8f28bc38d8a2c8b871c5c38a8a2a8b631c0c3848a2e8ae71c0c3868a2c80cf019c01045698a2e144434f453f86ce0bcc2ba451d84a2097a096c2e101a604b227ec33f05fd110e323844289cf159435444c582ba18ca09dc13b0e4911ee624810283db09540f6446184960ebe1768c4d060a0eba213c33704aa3132152c33705490f8e262865519a10dd6215817886c71794100433d869603ac06a8f2484370bcc10d430186b2118211ac2510e9507b62e1842683cb03ac589413389ce14fa070c58b08f61b82009c9570266288c1f180131c2a287c38789df0e0e28846658a130e8626e45ff874d0eb209440998a2307c6004c70a8a1f0e1e277c0a4897109d21c1c5108dd90679004e0998a2307c6262c0f289df0e161c3c5108a1f12ae004c4d180e112e213a412681ed046a27f44e685051cde1d3211ac23507c507b6214851c81c3048c0998a2307c61c2c510874313721c3c50f834713160c940f6823306c608d44e6825d056e284c78d89fd099614140708c9a846b162c3a1818305e206f461086a5166616e40b9401392ae04cc51183e313be1c2c510874313721c3c50f8347046a07b4009897083db0f8c27682e108120c5c4fe4013802628220f2c13314460f8c19c844b0292168c4b8835309d207b45108707143e3c444fe8957065e0244282874d0ea61d64408877d027a07944d18f51185a27320f2c1c903ca08cc1048c4d06ea1bf20f6c1331446332c50983e30e8626e44ab8bff0e9a1d640a4897106720c0427e413387c61bfc38287011442277c50f813313160cdc12a8915139a255c0f6865f0e9a1d6441d814912e107b606680d301aa26e450982f50ce235641b841338e02287c38289df0dfe28844ab84cd03da25c41a984e90266268c127807f06ae26e406985df1e4a1d3407380eb0eb220444e6813d05de24540528305060e0b2c402822c83db05241f141339412255c26683310e02287c38289df0dfe28842f08df316be07b43ad86830e9e201c09982f90b163064377453f8bba029c6f98f050a7d13f662f89a287c70f8c5118a1d0e221c3438489df143e0a8c510448986b202b223ec4df082a11061eb8df3014e178467343e38e0628721d1c33501590dde66c8f5086eb1a1c4e6433d9ea22732180cdf314110ad631a85890c763f0c31c855d02b90a9612a891484f309e413f847083e314ec1c341ef8d320a2a09dc4fd02760c041f1875703de07c415a8f111236141445c81a709ae0a92180c7090ad10ad609d83a30ad10a962b4884b0912216a0f8c13b0ad207c4384894083e31c0c2b441ef8ad21c4409d81ef0ad10636338818c82770cf42b482a5056a07c4381870d127a0f8c3ab84fd02460dd41bb85690982) (ReplayFast.packedGroup 6 0x13a45bc46e78dce1ba401f4711864e3b3c55c470d8e6a27e2384c4d30409164e3ac85928cef19dc33f46f980221be44f044c584a61312381c01113491be63878a24853f3c3414f461d8bb2281a11dca1704762622278c0a712a5124605389b48917402460241cd92a6029c4a341a982ea095c17c858b0bca1aa2008c4f102a600440d48ccb09161242008c01103991246008861c859b0b541664011802206a42788f1102a506a60088491091606a41bc870314351aa612b87d68cf319e44d5457f8afe1b82191c2491dc10b361918bb883170b2c1668305031605ea2f8c32b17dd120e78d85f08903143424042799c2a120a0b4c2790f8900be01781688c8f0c1c2f1426d84da1e722ccc0cd1e49146e048897e8a2b14542f085d9134d080610089fa8387056411685990a35057e0e586470b66057a0c3c1870b02070a0e9c1d304591a9628685090d511a162eb824e8b43168401f44fb8ef213ea175c2eb190119e60538a108c1f26ac66589a08bdb047408b8f248bcf144c5fb45e5837a19e472445c78d0a1a344e945bd8e9e30122d8cd4d076635122bdc041071515d61d48ec68ae714d47c785d28abb157408e811f1a251576701811b1a8114ae0628f808a33157401f4107820e19ea26fc00d01b51376657883a898716747bf444189d2110225ec43909650ac67a883770eb61ac415843258d6e3962158c78f0d7909f6091832501a6132c0488ecb0ea21e4439882d504ba09f41588408893711dc281827f0f89124e199865517fe20345c24483889600c432d80e50af21d0c17c825718421594365440d869a139420686c70dfa0e44009868308e112061ad818305e2042c64a4455899e1152127c24f0e71113e2c185bd0c7510b6215876c881710ac2614363816a3e5a1a2c66301c907f607287c4835b132c2d480910a0a0fcc0d640e9807207f200cc031089614d419c84d30dca0d5c12381cb0ade02a428c8019029215ec074433b8d322f2407385b681f70cec07d41698a5605a2194c1070145075e192834503ad0a8e183837084e311fc59340118022120c009424f8ec2206c363420f8ce21b8a100c9550a0a26220a7c0ef01da259a07dc16b03ed02be178824d03061a94057809501f630a2008ce5b029e0044100870d0e062d2c665848b168908060a780110e121c345a4414f841e053c127835700221c0c12f8a04829f00443818709169a3114138848b168d004610080110e22053a100c0110816083c622801106be093c100825f00221c2430742018e061202008ce5b041e004463182010ae5004610080110e061c2438685c70aea2d4c22782a309ae31ac2f642b388de1b62100c2011cb508c62c582f90dc508061948c45041e093c1af8709040209c412f833906e208c42458a5284630ce4282848b0ea22d3c3c885ed0b463cb462682f30c9a2c3435e8af2840308c412785b10e0613c4282874d0f8208040528a110bda13742d185d70c66126c31b4201897a137c28284910e9a1e4c3e088110916048c12785b100fe1be438184ef06be13c45b580e709260f5c2f687a30b4610dc21685890c66175c2068391040211c45878af50d060d341594201849e18cc2f285e70bae137c1b1834d0dfa08046d7442d885a2d6a1b1c24f0df22c1c2c48fc10b960d8c319449396162cac578834d08a61a0c772432980223114107824f06be1c0c194827104be124a194c0111325084607f821081af0b7c194825d01ae312a0b7c16f0389126e2c4842c84e31b94277812709ae126c78485af04e11be61778915060a21f2335c33505e62f2a2ccc24d0bce2e6a2bdcf371cbd15d6384870d155914fe52e85ab150113064a1809112c112ee2f3857a8913108c0df447d81d60d2c2e042a38e121c3452a42318e06257a107c20f1cb613c424482310e061c3456782a3159508c6244820f1cb608c423e8ccb0e1a122c56a447d891211f411844b586720a9a23ec47d1cb508c610782310e061c3456e4231841e122472d870300222a1c2788a3b0a0a1d443c88ac90462172c3a583350c9a2b0c35e8ab28913083c24487091599122610784b51cb612243848011150a28e419c850509161d4456b87910f4e135c55886f50c9a095c62686bd158112d6384872689131c24391420f841e396c25d820f097a13043848a4a841f1c341078a011cb6122423e820f0e12280a244c20f0e06281220ac74f0521083e72d820f082a073472d8ccb0916187220ac01106a21c24386870316ba2abc0e48491166e3b942e5869914ae2c540918505065e122c3a6802b0df209743388af6841f105472d820f08fb0ce42448c44850719ac25a828305ea03942c586950db5083e23e84151cb61c0c008895f04ae0d64106853f0d3203fc177820e8a7f0d44091899313aa27040e485990a0911f620a8e5b0e0600444bc8351024a11f45528a5103921414197874d0eb200ac41d8bc904b62c2c07383550d320bbc165449b86721b942778359024e10e43d384d70f8a1bd425b85af07ba021404387cf0ae9105638484f1002226444ae850502461d343ab88110f821d544bb84ef141e137c1eb8415093610dc29f4755826e053225fc755168512ee25d84be8e971a643a5475599962cea25dcccb09751d2e17786348927124c2458aa68b3f167c1ee47418b4a16a452f44fb89f611c22bdc57b0c71)) (q (ReplayFast.packedGroup 6 0x2be008815b0f0605343b987010eda054c1ac81930f7a083410981ea8023054c057868300220bbc1174011829a0d641d180af0f8e1dcc2fa8011099a1a0c3ce82f90b16035c36d40af829a09542fa8773051e1c0c03f879d015e00443e3834d04ba0b5c17c85bd02b90a3e0a6835904aa1dcc1a8825704be08343b6879d180a1d3440886fd0bc21dc2141cbff101a0f8a140c70516b1057640a8795051d0566227815902b909562728770810f021c19041f58022054a06bc64d038d00463b6815b01ae1e9c3d487c70ee60d340fa878305221d34408847f00260a0c008877109ca1bf42f0866b0e0507d619c82551519071e65386bc81af056c3aa8f1106721f1c3de87a10f3a0d643b9825d05ae034c19584cb1e0e1d443c882810c9a07d437a878309ae1ea406b80ad0edd04e61a581250056071c09c4409891637ca110c31504410e6e1248ef4811307447da8089044e3b6476d84c284d714341cd4103887e09ac08144038806046c0888cf6880735b408a8cf487db0c9c1c543e98a9a4122188c15b0e1e0c421b2c15b05c61c3c4f2432780823c9a188c70113cd0bfe3a5873116490b8e383815a85c315f439042cd8baa037c20c86071c090ade15b8e33022a34f215bc117023e346a13ec0ff0d7509d62e2840284730414580812a842308441dd83b9075a351a108c5b1077e0ed474e42059a1e345468585250e561eba0f7c3111d2d07662ec8ad2826704cc58c41cf8636073a0ebc2ef0d320b8c6ec412d864e04b20adc1d702b612aa0ebc1d70f8605a44ba814913c6004c13a8a2d09a613b43858a2b06820764102821f0d2a2b1c21741d982b6285c3e1816912ea256c263814913c60d1c13a8a2d0e1628ac3a189bd07d2004c4c7823903b208444e841d78f8605a44ba814913c6056c50b895b15721d3c3d58327002609d451680ff091e274451582db06861d0c1b289bd0a86097432682b703dd056e0ad87c302d225d413a8a2d0292278c38584fd1455056e3e1816912ea09d4516814913c60d1c13e82cd002613843858a2b0cd230d417f830502b6075c37e86830829075e2eb85150f8605a44ba8275145a09f41ae895b0292278c3858a2b0e8626f417082ff060e0c1461a898f068e075c2048a0118a216d40858cb283af05a44ba835d04663aaa0adc7c304ea28b43a189bd05c2263c40a881d0e9e1ccc39b81d71402269c62885b509020bc40ad42cd8f8605a44ba8275145a05244f180ff095e0fb213ec7c302d225d413a8a2d09da09f4166801305ab10e420f8340859b1f0c0b4897504ea28b413e84ed0a7e12144f9427d93a2263c3e1816912ea05244f18a0112b60d3413a8a2d0f4e09f44de42758b3205a42d4897483df389c4c741d985aa09742f884c7056e0764166416984ea004c0b48a2d03de0d4c33e895a84eb256c13a89d101d60d2c0b48a2d03de034c2748f2484eb09d44f187c309d605a451681ef04de0d5427483530dfe28ac34c82ef0dc21b744ad852f01a63c940738fcb0ced09d60b48705145905a60b4827487db1c2c515416982d2004c2558ccb090e28aa0b4c95b09d20ce40f781691456332c50b8bff0e9a1d645e48f5101ce274448a82ef0d320b8e396819f0dc105a60f787c309d600c42698f090a6a168c19c82e3040e27442478a17087219840b483ed00160dbc64f8c2d0a290fb608980310cc210e427584d31e121b9425b83ed04ce1a74226839d085d07be3e189bd03de28ac30789e30ca628b40188675091e285a329c1ef0dfe28aa307c60f137907ce26981f283df07bc4de45998e0a278a0f7c1ef0c1e278a0f7c59903dd12ae23f8a1683df0d4c27482f503de256c3e18743145a3c9406680d5142e19c425541ef81d603b44e881ef00251666073813706a613a43e18743145a194c009810508fe285c0c6859912b5194e5e4875b0e9e0d4c27487c30e8628b44ad8f2507e2033450b86218ce23c9a307c7c30e0a1c2c5168743145516a60a487c28b4f39c4329453f884a0d02255c29b0dc606c4095441585e21b72184c5a30f9d07ae1258703049607ac0a4896283d70c2412589ab095607ac1258415133e26740d68946882b092c255830903d6251c29f80130e0e0a244d4875b082a183a29fc5210e0e26a2290c44b0b6a00c429a833902f615c436544ab84a2092c4bd44899aee04746d543098e0207ae1258257134d04ae310811f023a3422060c74114b2169c53c406f8a7e29da032c52108961ef43c185a90f85016e0958129049601bc010806500b603047758357063608a400585a30612128c093866b18be3c240a681eb0a4210b424485850715122600585a3085a3d5a0f5ceeb0016168c0f58e6509110306093814d0956128c06084f88a3f147c5d047d18e021f0a3e7c2d704ba195440547cb8a6214dc31d45278daa149a3e4c305149d14e61e8803707190046008853880f7004403d47c78022273a3e1c01114491efe00889e08f7b00444ff44978022125a3ddc01116051ea60088a148f4b004453747a1802225ca3cfc011163d1e7600889ba8f0700444c6477d80222aaa3bdc01115511dde0088a448ee700444ac47718022282a3b7c011144d1db60088a288ed3004459a45fd802227c20c0c1811dfe17f23b1c2f10dc11d2e385870516711cc637f8b2288e711cc73c84748e4f3efc2f447238ec2) (ReplayFast.packedGroup 6 0x10e41c2819185de1a6438e86e0831f004c2fe874d0eb205c60a4828912d105760b880130e9a1d642fe847f051205720b8c15302e20bbc0c2c699045d05d608f8cf482e30e140b4410b89d60bbc34c8475094e140c258810a82d3054c25a89f682a7054c4e2415d829229aa0a9c5fd0e9a1d640a4883b12d1029638380a4816f1c144fb80b70e1627d20a6c6c10d921adc758413382661ab435f8e108267383c35a8e1682171b7432186e081fb2a2470a89bc813b035c2fe809d13ea260c70a870702d1035e4fa86ff13ed029637f8b36813b17f44fa86ff13ee07541ef809f129e024404e875b13ea04dc5e480e7051220ec4e280130dca133c27584390b6e044c34e869b0296112c018826707f212dc3648bb0813b1d3c282894e80cb035c4a7874304f6019458d8aeb14d62ca419584cb02620d4c3a68f210eb20292032c94f00e6019404e80fd16422c5c5348133158903f65ff874d0eb211fc052c9690026011c5e4409d8d560272032c74300ca318c5724065929e131c2698bff0e9a1d640328e27083a0cfc38487ef0032193453481c708fe04f45e489c5163a02940738697031e126c1684065929e318c039806481af052406b40f995d22ffc59440d793ae02de03980af8e1e056a04ec9b10e8627d204dc49f20ad02262758272810713044b540738dd617d403981f504f21bac2fa807303ea38543a184d30b16020c0dd8b33013602242878483058e0784316843b09ce108c6c5409b8dd617d403981f509a6102a044c6eb0bea01cc0fa8083166616bc2dc81bb0b161b642b883871d4a02dc21586870751020e37585f500e607d426986690cce052c2768317013a13e2039c58b05e201cc2dc85af02161b82039c08300e63c4404d86310852054a039c08900e61f1426984d880e7035c05780730cce0c1418182f1007e042c44840d78106035c26986a902a5035e78481530106142c2c58631186a027205ecd6308ba3572057c65b04d2127c37840899bb202240a9409b8af2160c04181bb0fe2196c18385a08113020c3198b330dae1b4411740838dd617d404d81f50106189404440838dd617d404d81f5010616e42d7810b0ec5020e04d808309b218ea04dc08309a613e427682790295020e30f86eb0bea026c0fa8429085630d40418667070d026e04186670c3e30d404d8429013b10ac1c3409b8c4e02266ec81528107187c039cf2d1666054a032cb2115222c640d68b16808f039c07581d71389008e6918ed0802302bc0d182bb00d2057477e819b032a004401183190dca0c2c18e86e90dce14dc1bd837f070214ec10b80471df2040414e809d076e10644c4899312fa1954607404781f213fc31d85e8807b111c01740238012068c0d0801107aa02bc2358dc10346068400883d5015e008c15d80691df23bec7d78009029a11ac0ae819503363bf40bb814b14920bcc17c836b064213e408981f70446134c7918ec7083218e430380651c25008e00482bb0346068400883d5029a02bc232846b02ba066c0348efd032205d4011803d013e3e4c04d8ef7010612dc2678f231f2a10b476c4023815e00440d081a307aa11ac23282bb029a00240ba806902ba3bf40c8846f075606540cd80890a6e04fc0a48073004602f477b85ce804714dc039803f040617d409085d303aa1f241a7843f05f6051432e86ab1d8e10640118205008e08fc6f2878b1aea0a146e440479b8637f46f78dff008e151410e4089815e00440d081a307aa11ac23282bb029a00240ba806902ba3bf40c8819b0112003c09f814901ae12dc269842d0621022615d806902ba066c05781a31dfa03e40c880fd02e218ec044417586fa13441fe818907b603f20a6c1271f5e0d2206bc3dd0b3a074a008c1a10346035c00840cb87160af41c440119dfe0aec065814d05f200443b440cb815e032c277817508e2127c27c4175819602bc277819302ea039c1698683042a06143ca874f09f212e426984cf0bbe08dc17982f705fd08de13d865f15dd085615d80cb042a134c2678b0715fe123c3828b0505f22be210ac0af09de13e2065c193057601a4057817501ce0b4c065868308da08dc10a8a6517921d6c3a784f90226134c57f83f1160d085616981850f2a1e643a78761179213e426984cf14e60fc45354193857601a4057817501ce0b4c0c980cb0d0628c410a8a3e846f1e943dd821589d21e1c7a84193815e0aec0c9814d09de290427c84d30e0a291a0aec1a1015e068c15d8069177a159c2b28211019613bc0ae8470832705243bb415d893e13e42fe414d8f3e1c1438781f481970404065847109d617f2079ca07091e283a06bceff042102be81f81a3015e06841ea85fd034606841ea80af0576004c08284ed068216b40a4847f165e1c1458d40af8346068410840a18f5a14ec050844907b20e2a015c35f0385004637f870703e900260a980090ede0044383876d0672056c15381f48023002437f876e8013054c0088009029a0d640ad87010a3a1db2004c0af01e61db4004815d03d63762004c14d015e03cc3b6801102b61dcc3c180d70bb60d4411b81c906ba0cbc09182ef19961ea41098aa10f7a1d34004877f00561a5c10a40f380221f42057c0110ee61e0c3e380af0f3a057412e815b0ee206b43de87010eda332c19c87a901e60b5c70e415d80221be206bc70f0f7d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac02b8d2103ee0f040088e430096152445887e30fd217bc787900f02360a846f780411e56115c11f84450145014602b8d2103ee0bf461d804d0a8e046c08f8def1c9a22c43f187eb0bde3d747dd8e770472396422b81dd0ffa1fdc39f81051bae390c0a180511caa3d240678fa3019300947f58d8480af06e41e28e4f07a2394c2a382c3000a015c6f781111c3608943db87eb05a606e41e88e2080af08a40dc83d11ca6015c36286b91cae39d472c4057806e09a433d826903720f1472783d11ca6151c06482c3000a386c02b87b51e1e08fc22280de851b39d472b4269845206e41e28e4f07a2394c2a382c3000a0a3472b852305a2386c02b87b70fd6184c13442d184520a3472b81b9078a393c1e88e530a8e032416180111c86016411c87b70fd61fca114c1b9078a393c1e88e530a8e032472681170d9e047470d8def044a03143da8f0f047e11147c0422581920b0c00281b9045208e4203840500b2375c72a8e43044a3c5a064c1b901920f1472740c98586115c16880c885870f3c0dc41dd88b611741618e5883733974727820f1ca606e410a8e5d1c9e083c7298205000a00dc0ee83a71c9a0b7c72c83eb05fa30ec00984d508da045c70d42df8d06116c0098f5908ed0b7627584d485a7184c11142d188ba1cec70d42c781360582161c2bf1c350af62a482ad0d5e18fc34787ff206e007a15dc41702b507be16e845d03dd0ac63e58ed8853b10ac090429b8dfe25da14bc4e906790a3e18f8ec508f50a2e08b8d5c850b28bc501895d14323a6c4c840e18dc61b84137863880ff01fc15280e084f718ac5b383750b2e09bc31a427986660cc44a242738c9e0022138c0910b560f9a137c6410a31011601b8389099e0112050c4eb014236f2134c3ab0ad909561d58644847f0eac24b423987560e6211bc3ab1f0d08a61d5839484470eac2bb40478826011a110c495008d08761dd8046842b12140234211876a011a107c3b3008d082e1d88046840b0eb402341f7877e011a0fac3b9008d070e12681c282b309240ac402b849a00aa0e7c31d039d0576179815c83e73acc2d3405180a20fa20f0c46708850776298853883b307cc00441d58e8600220e9c5310af5005e00b84de83770c7c33d40a189d616dc7938563074a003405041b18cf225e20d5cfcb08721bda0cdc48d008d06561a580eb032a12641584195838e1ac422941938d2210f2083c425001104060e5833706ae0c82060c59f096d00ce062858f01820be4019820f01a103060608101013a10940a24101818a3d1c03586e105de052408040c18dc60bbc17a80df020e133c25e406f818201ba0c8c4eb0aa9063e0ab8948817f10e405f84b6831710c44bb417f9b8a04446e74175802e00340b4c0db025705a408b812a82e3176c0ec41698256044408a8d0c825f132c1b9812e800f001c78e8d2302a70fac26a41518726011a085c35b045208ac0e88ff1044103f61838bca81f3121c13840f582920022072c15101ca36240ee8db281cb076c0ef8e6c816f02dc517870b13cd02de37f870513c902962478988813b0f541088046810b1f2c1c6406780d61822032c08500cd013e17d81bc808f011c05b89d6808f17f40a48047009e02940328ccb0c9501964fa80a500ca3c4417140658bfa02944b48065013a17f4052806501ca00c4225804f008e253c10580f90bea132c28285df01f9019605b806481cb17f405280b7043e0394032cccb00c90396052821f009e011c4a780e501f2132c2ef89b081cb029410f8969013b02744f440a5814a013c4d840a5808e253c60289f6809f013c05285fd09a62e644fa848f0bfa134c5cc89f5008e253c07a8b290a0a2a7470a80e481eb17f42698b9913ea3c44072c707165902960278047129e27dc1f889ec809f0cd4027826105ce065c052867101af1b8c0d58296814b27d402787a7066a0a9c052404f929e011c02780cd0cbe1e9c4fb404f92d227142fe80d7020a004c07a804f138a1a344fa86a305be0bcc71a40d78bfa3c9c33a867113ea3c9c27580e5202a158c06b8dbc81cb13ac2db80d79f5e032c18b80a4809f133c33882f5031a3b04371829b036208e2023c5fd009e011c0a48a630bfa035c023814909a62e643d389f5091e29aa023c5fd01ae134c0238b9913ea1d343ac8bc90e0e039c0a985fd09a62e644fa80310cc61e9c225817f051615940728edc808f035c19c804f0e9a1d645e4828910762bb44e2804713ea1c1c15389bc81af035c2fe874d0eb205c4085415d84a205ac75f410b821617f40a4896882171d343ac80130216054e41d89c482170bbc34c86e10216065c0cf82c282171a642fe874d0eb22f2407385b70215013e3a68759009e054c144801282a717f40a4815d02a605a20aec15d009e1d343ac85fd0292332c0ba8a6d08fe29aa0bac5fd1996052419c80b71792039c580806506aa0bbc0bd86970315013e2fe804f138a054c3a887910e9a1d644a781490d7a1934018883b02d329c43808a72809f17f4275815304de057417786990dba1b84297804f09a2064425684b10872148465f404f85de0d54137894f01a605a417786990dc2067c0d28c4d066e013c04f818f01be05d46b9418f9dfe11320b4c6990dc21b7429783fb02d210bc0894169816e019433f415d93ea0b8c0a9c5fd02a605a40ae818f09d6) (ReplayFast.packedGroup 6 0x396243899081b71c1416940a793b6022e382870b142201cc50740879c2a01cc339405f81160024214813701ba1044053807d013e072c02f80b9010e054c6b582b9044206a40398138810f04dc02f80b90012029c214809f0116036c1768087023e358206dc13700be02e400480a70852027c04580dd05da036c0438d61023a0724145408785da017c09b80dd010d036e00482ed026e017c05c80a70852027c04580dd19e6021e10a818b030a004a02fc009014e022c03e825701ca072c00484f709ea029c214809f011601f412b813701ba017c06d85e304560c6c04340db80e202d479b87fd01b6100a043c35704ae178c18a8307063a021c5f081a30c6639c429b843b0385017e1ab808b014e002403e8257026e037402f8363176a178c0d080fc80bf00240538429013e022c03e825701ba340c37d8d0500be3bfc2cd822a80bf002421480dd0116029c04f822100fa340c0e5825719fa017c17281f88397002405384290116095c06e8411032e19ac0e541f999e61ff41108cf701d6274a0e5c09f026e02e417981531ac2047c08e828b19e607267f98d5a82a70b0c09e883b0eb61d3c39a84410801029e00480a702a610a40e581c902d6086c17986290469072e19b825701ba072c0fc41538852037437940a7866e095c0a9408b84ae022c053833702a7054c39481c882a70cdc09b8be10c16187c0a941c9801238542148411084e06a41688950835313a409e81a90882254c4da847d142106a64a389ab08fa265209ec9c90882265a09cc9a90882283a092c51b1295029e004842904ae029c09c8951130a0cbc09e875b0e9e1e3c092818f180a0b4c01883390c9a0a9c35e89c6824b04f43af87810eb627e41a98125032e19ac4e3899d057207245af82ab043104e605384e9082204e42658091027a261c3ad875f07ae1d3c39785df081e25f42f0866b12f504e6004895307ae10a41a984e9082204f43af875d0e5e1e5c20785d70bc2251c3358c2d031e252c07582d7040e097415781a912b9029e004842909d2095c16f80a709e2251c3358c2d031e252c103837712ba1a0c17c822e814f132c0488987014e25ec1ab866b185a063c4bf832b0bbe0b5c12e81390e990b7e2748951058619ac616818f138e081c23e8a0300e60b4e502895f0122264a0fec4d303f90b464fc89b3133a102450242c393f2029c4ce40c188fe121c50c4087810e030215fc5a502b50ae618089f885530fac0208fa31d5d0a366bf81171b55033e01480ce850f0a1c004418b8442062a143c58502b61c04296852f166616140ad858704e31c1c51742698dda28ba11fc31f1eb108e60a18bca846f118c55142298e26283a112c57b1f46085e28481d9002a0e92105c20b041e07dc6a4420b9aa608447504087810e12da0f1c2db0e21077674c8d4304163a5a0ecc50b07060f720dec49d093e398a0dcc69907fd062606e874482fb132c28283f304e105562cb826e82a7091c1ab81cb066e0aa20a1c3032041017e17c858b08460a1c02f81bc8277094c04f410b86be0e6a072c2ed0306042a06ec42b001100ee19b82170ade072c01d82b881931b8c0e98ec0818735441028d4a80cb0d140ec404b899e10e46de8065096d0016380815a800700147858005000615641d28025801a3aba001c0051f56012c01282210192030c7a085b703f61a2c001877b0dae30d43be811514cd000e00181e3022a38b2061c221000a009402586d508d214c47a0841b0a4e043c0fd83170186147c3bd40c99f562dc45b9805108d2030e0a9841a80a316dc004404b80960142055c1130011014678580048097002408984eb1b823d12012c0050b4614b4005810f004a3c2c0048113013613ac0c48e70804b14b42ac86290b220be436b8f0b0ab214b43148591004a00242758fab0622064c13a40258796074c7938008800b00140128211009618a41e583f501560fe469d845b00a210d2055c211000a0f2c36a8d3b00b3116c02bc00900a31134009404b804a08440028f4119f608840018d3503f6014436a86d71a76012c69c405184223d0467d81e30a62399469b854b00a23b7c55685911a76156c22d8d2902ce01643b285ef1eba243c0be40518ef63d0467d84290ce50096002800302aa34c47a08d9d004a1b542ab83f91cca068c74680e51d1e059c74185290b2a1d942a680c302760a8431e86a0804b088401284210082046c6fc40259d263d046ce80031d1a009436b8e91009718fc376852902ce1dac3fc819b0cad00967498e650df63a3a002c0051a6608447454005840a0874698400380060c9402b8d21023e393408d8def0006001472986c50519001602b8d21023e393408a8e1b000a037472b40058d82000e02b8d210006045470d40038096394c02b8d2100a2012c72983c31c9e0f3402b8d21009a001408d811f1bde393406280111c86154c01287b900061cf422280c9019d009602b8d21009a08dc11c840708ae16ec6eb400380ae348408f8e4d004a396415f811b1bde031402687b30f6a1ee43a48f0f0e7a08fc0678457000604142dd81371bae101c055402580ae348408d8def0bd639dc22d80250f6a36147878feb088a08fa028c2111f56393a025c04b00ae34840fb8379023614ac6f7404b80ae34840258145023637ba025c0571a42395c291804b023e3932025c0511c9e)) (q (ReplayFast.packedGroup 6 0x806799800883fb0b1c00441f9853a00220f7c27b001105860b08008808b011400441e785ba0022025c04b001100ce01980088143028400441d98c4200220ebc2950011072e28380088137026c00441c9864e0022065c0cb0011071e1f680088113022400441c38b5a0022090c121001106f616a800883730d0400441a98e1200220d1c42d0011006600c8008803b007400441a1889a0022018c0310011065618b800883233854004418f89d600220c2c4cf001105f6276800882f310a4004417789f200220b8c4f7001105ae27a800882cb134c004415d89a200220acc165001101ee71b8e391c6201ec6e94157812225320a9c227045a3b647bf41498dca02da09ec24503dd04d63498c9482633cbc089c00d2079039e06e817881b307140df86d30ddd035e0b8872481533d2c1c581d91f4501fe1438ede80771f140fe8275085d008e01d870102b6006c072807f0dfe002400d802280ff095c004805f09d21bfc4e9833d08fa20ec50c89bf0eb61d84089874f1036004c35185050d8e099405285d70c6e18e42d982e080771c040ad80f500fe0d4c37f800900be095c0cb801b01ca132c4df8c051e421d3400987590226286414282830152168c01d820880ff006c14d4023829225da00dc01b199601f40ad80e509960024011807f06a61c0406489c101a63c1c790874d00261d6419d40c985de0cd4338826101ae065a03fc0091996052403140238036332c03f401b80fa056c011800901ca132c064801b139626b419580d9029204c424989670e9a27543ac83390512004c62f80090242104409e401b85de032403e815b0012039420c81490036376409a401b8192002407284cb0292006c00980e708fe1a244db40e788fe25ba00dc00901ca01f40ad80c905de10640a4813509a63c242d1823309961a6409081d70dc21044073856b0036259478387530fea186c2ec896c8037032420c80e50996054c4db801b1791054e2b58009024210442698f090b46032403e815b00122f243ad875f0e9e1fd41cb8bff0c36063c2ed8019132904d600484cb00c603c423f80130e0213ac34c89c10dba1b84783852f0cfe1d342c9819281e31c0450d40c980fa056c0ea80c9019a004c38080e988fe286a066c335122a0d540dc819f05d503260ea807f80fa056c011870113a901f6011800904ae01fc03e80ef032e033203ec07f0046032403e80cd8336272a03ec00904ae0a940a480cd0b1618ec319805f010601f2066c07f054a01cc2b98230819301fc12b8073004600242c483750b46032417782a50ae61b8a064c9cb135a0a0c4ea407f8012095c039802301ca132c0a480e900fe007406e858906ea13ac05880131cfe0a944d6868912cd01fe00480e9029201cc01180e5046219b432e807f019225e44b6896707ae011c152817d12c1032612b805f0b16038203fc64d00e60bbc4d689c912ce2754069804700be04d40d4815912fd008e07284cb01ea0324011807f12da0f5c06680e985ea19c45be40cd801225b427284cf024625942ef81c70e9a19343c987a30b8610dc0098455096613ac00b8fcb1b7a007434a83a480ff0024064802304ae017c0898013049e175c2284023804603d4064807312de286c1a580eb107613a4792875b08321d3c03f8200819300240748ccb099e056c07a80e501e20cd417a86710dc61b7403180cd02260f3406440cd8d06039400980cd049e176450840f180c6132c38084dd138103a60ad80f500460394265896f0e02286c41d81d50eb632ac4db40238012052401140638e0225e2011c06305ea0cd4222800901d202b4186802301df095c17a869f04f503a603181d50cd603c417a8335088a03940ad80ef02ba09440b5866f01d2079a078c963052e26aa077c21312c20a5c4c9406381de054c22280df01e20a8400480e509961b9426980731e1200c419c85350c9a196c0bb83570032027c031826702ae2e5c23f826d0322004a0abc1c702ad05de03985150172372c0e38965092226520a9c15306ae03bc03980ba81df039426580ef038e19342e5819a82a7111406f80f105420024072815302ee061407782d705f235cc048818b0106264c274847c83170cdc2b7837104ae02ea0c2c10509a601cc7848031024214d40c287e082a700240a984d300e63c2401885970a6a173c0c2c0190175054e22280df01e203bc12e82f905ae37ac0758c1512f103be4b282971381033619980ef0696138c39c8f250eb603344038b850c9a0a6412d85ed17cd03960a989b301ca280c37f8a050f4e123c4fd40e581fa25ac274835302a626cc07289d912a20cd417a81d5140a1c040ad8257041a245418689c701d60cf47928bc513f5054e0a981850e1627620c2c15305c603f44b5815312a206145028339032a0a9c4e341858dfe054e0c589c704ba054c5028009030a00c43268a03199627ec16b8bdd12a1062e0a98a051406061466589fb01fa25ac4a8847f17fe004c3a6859303ad06165018153140a01cc0ad870f13b1054e50180fd12d60d4c274818502a6004a0c2c0fd12d61c040ad870513b2017c2748353001213ac27c895108fa17044e380e70379054e07685c112a103f6004814913b203963828a050e1e1c2c0ad80731405038605880e0814b2644052870b13010296004814912c2039400989910e0e056c02f81130149) (ReplayFast.packedGroup 6 0x75c06e80ab044e12e403f807300ba020c06a80928107037401d82270972004403981d701ca02ac03f805d0112020c508408981ba00ec11384b9002201cc0eb80e5015601fc02e870513b6020e1eb812e80bb01744a6407f80e6095c077801b01ce10644a4895f129625542d1832d0f9d00ee2c480dd0026020c03f81950386022407a82590036175c01d407f80fe1a94056408386c201cc00980dd029605f40e1808280ff01cc06e807f02fa03d40e180130106022623f89dc81071c14074407f88b2193400880130296162403980dd04ae096407385d70b4600ec53089d5049e25e201dc943049e252a008c0dd013601cc041803b02fa03d40e1807f12be279c4ea8a1b068e0b6c23f8711002608cc07382b503320564044810d0ffa05040088f6680ff020c01d870502fa065407280dd038603d409b89c3129a27741998aa10e9a1d5c40887c1101e01fc06185d70bc206241248998818713941eb834d01ba05dc25c809b0dfa103434183e11912116201dc58900e603740a5825703da096400d80ef0076039c2eb895f1296252441d824f0b461d6c009880701560f8c4aa408380e6043c04180c300e6037400980e505a6052c0558125099209e412b801b01de039c4a4895508320c22061c0fd01ea030c1694083821e162403980dd01ca0b4c04180f50185020e0a580e5010609643428124821f06541bd80ad82fa052c12b81ef06ce0dac05640c38e0a030a086c58901ba1c7c0c4410993861c144ea40cf806e377a065c0e50187055c4c040a7831e11ca04bc9e70b562602049c9dd0e0a286a047c58b0dc23c74045c1c1038a093479e40659816086202ec70512bd011e023806500ba01fe4b680f513b501ae23f801280cb022c02c406380ca081a02ec05900ba254c0318165034e0ce4386874d0eb22f241538e4a80c7008c508405d814e01660ad805d00d625b4031805908220d4c4a984cb0242004c23f8f21140e1e9c4da406b80b21044035406380ba0164208806314ea01ae0be81b880c7017402c8411026e05943758227167a1c1c23f8b41097e052a02ec2bb01c9016607282bb02b628444a987190436006c114405182fa051a024c0df1f020cd4131404382b6006c07285a512bd010600d81cc807b018c0ad402d92ba008c51740298052010c3b380ce801b0034108803c801b00f4006802d043a3a7a01ec00d005a35241028d4e805b0034016820a807725e40118942805b023c29880410aae1b9c0b5803b005a0034108803c808300b4006822f04223abc020803d8236381a016c00d1a92082c024802d0d561b5c36a8d570002014431f8d231d5e3494020803d1a2100b6006805902f20f7c024820b1e8234046a4810900fe15042ad81b5035e00040288d2d1a6a349422d8eaf03b600b4009800f012e08247f88d0680b30124006820b1e8234046a48f1d1e8a349402886d5036a34d40fd81db0149014602c8000809334fc006820b170e023c08e8d1102d600ee15481d2805f056c00d870112bd007e0ad801f186a0c4200fc70f13b90036035802f00a200ec0068eff1d0a0574047821d1d4e0fac02e8001003e0124009845f1c75007e2a8808f031e12dc2328e3b055a007c3ba87d3021a0b3c7068ffb1d590036035802f00a2023c7858f13001a3abc0f383eb015500fe0c7819307b2161c01f406b805e014404780258742063c01280cb001e00341d284330a120e1c22481c680a3334c298810e807700bc6a985310ab200ec049838a807705742988b87011e3c2c789818f001a0e340f383eb02ed00be04781f7170e07d46a7802f1aae3fec688803b02ba0fac02e800100a2063c25b84650222347201dc53b03e20e2c007800d074210cc01d402f83ea353c5c3808f005e0004234805d0ac62a8c01283a5001a032a02ec15d07d608da017c1f51a9e2e1c047863f005e05741f58eff1a5a014422b818f096e119415e8d1c80a3004c024845f1a3900be3628b87011e3c74692819d088a00bc68883a1031e00961128f4a800f3c040004003842a000c003805d004a352c1078d54804b08440fb8ea2800f000c1108215000e01c40fb811b022a00940098e3d1c2205c40208ffb04861bc41598eb104d20002003c003044208ac0c78619004a35545c88051000e0fd41fb8d271dfe0004682852902ce34bc78c85490bed015e17c86e080a3063c5c98b91033a061421c8665096e085c2544025804a3aa40fb8d50804b07d410e8d548007009400180c2804b015c035802500a23c2a012c02500af07747898003835e044c0da800300ae08840cd821504f62e4c6a58b91040a35440bc83f51e820fac000801303f634140f381df04762a9c17c8a9284f70854108811b002638240d08f5e83bb3c4c061c0c30422047c74b40c38226030c0b58057042a2e4c5c88d43023a0fac68a801309aa3d7a061c1dd023e030a089c2150e8e01763cd805d08ee004a02bc113042a015c7a242758a12161c084426d8f960e2a133c5dd06060c8a089c1131e25099612d80ab0741096e7a2838707ca0e2428480930139011e02380e4846b063c030422f834208ae10a8012844f063c0bb41cd839a250a10dc0e502b6105c4ed4213831e084a10cc1c1038a09343bc421382ba05da104c10900fe196201dc18f0891002601d800881df03bc0044087810e0022103ceed0011))) (q (q (ReplayFast.packedGroup 6 0x7c01483af059641b481f85650d8616340d28035056d00a624e84a50966030200fc273001a00f400082a70672095c0cb82ed0052007c2f380470d850006139818f02fa171c00040478b1a0852014c03d04e6095c006818f005240bc043805f0c7100f61398257001a1144118858b00ae2d6c1588154800f09cc0be8047000e11fc4b78ccb0079001e023827302d6056c380804d0062001c036404782b605f426d80470e0e283c4bb828908fe01743af8a190e5e085422d808d06f20392036c47f04e6332c19c815b0c3a255402e821500361a0c2bf817a809b09cc4af801b08fe08541bc8078808f056c3838478800f1b4c36b80068053063c2b4401f830609341ad818f02fa3da416480810581001e00f86e0800700340dc40018026000424380828003001c12b81050d460dbc71a86cd008e00a40018e39000229fc5a98b5f03d5011e1b78e350d9a0da412b82470316035c7204003820e000a014c09f0ce63602000c60d0c02184c0008e4102da38f2003c6a3020a00a471c8e31008e0f7c003804d006a38dc7858f4f00e501367188e39000e17d41b082550b1a1f34039878d00f6080c120400782b6185c30286111c7a001c7204029820a1a8c718800d000600a471e861502b500a600683c707a638dc68f804d023e38d40d78e2502b600a4301800102da3902023c1050d4601b47188e391c7a185c0ad807300260d84023807b040609043c487e7090e088a03dce3d0d8602e42af807a80db1a8c0828e3900b2163412b803500da38da04bc9d301d625da007c011001d023e0068630801f003c7a281f10dc500de29b8f9a803f0be401b82f9001e0044188400f8456063c17c801f011e08d40dc800e811f007c04780ad003e084a049ceff06060c1c14f8142803f003421782f907ea00340cd801e811f162c17c86d70456063c049842f02ba023a049c1b90621023e1fa86f1062101861b88339041a05ac006827501ea06942c0822b00c240ec68b867f0dba1a645e08371067203d4006836304720216002808480eb0c4c13b402180ee01d4010408d87ae13ca045c47f090e0a0407c40878c82003459f902f0c6102160bf811d022e36fa01ac01302a200d203ec107042501e6078815a8093348c7fd804880e7003412c40718a6e09fa036c06d1e3a09b4098809880cb1c04169405f8a6a09ba002c005036101160c781c50382092c27d4035806a1aac2438045030a03ca022c00d044e004a01bc273037100d60068a0f002200dc01a8f0b1e9e099412c8273032900d6507858b001a027402f81c3006a05f41c1814b04ae0be407040378022003405581d704b500d6006809b0022011401b83a7028a00d4136405f801a004404e8037010a1eb401ac1b30dc500ae0ea80de804b03d4082401786aa3af448a4015861e0a8a006c017004a005402f817901ba003407a814902fa049c10a80130afa0a1c0d581c701fa0282012c17901ba074c00640178b16003200ac0dd001a08840cd858b1431003602f80f501ba0054039800d001f066c049400d802a017c0b880dd02f2003c038817d024e009421c8623006a0bdc0068ec10966005c053400d80be0054012862301ea03740bc812702fa003c0388171006a01cc17b84390cba19b436986651c3205643d8813f028209f41d2802b0bfe003406c863303d22932006c05f01ea05e406e800f01ca01c4119862d04a6003404b870513820b4c096895e806b10e47e186e10dc61a5432886e70e2e3efc04784c502c20194050402581ba08aa00ac05f01ea03740bc8171002a153c05b401581ba003c02f80f502f2052409380251e3a05c40be8071016e1e9c10a8013017e36f4717808a801f017c0bc80dd001e18bc12b80350366093436f808702fa049c30c807d006e004c7ac80790716051c00a853b04d60c34181831306ba02a4046813c810f03740bc80cf0dc500d606e800f02f208840658035010e094c16940cb82f2003c12b8705006a094c0654035801e03740bc862f00be049c09d80e6801f00d4007817100be05f4093817901ba085400981091e3a06fc06d81f3077a06846de8439027e050479e81cf096e042c06a83ef03f5036e06e8035021203a40bc822100be049c04f80e70196021c06d410980be05e406e82150026003c0be858b0afa3d1481e81a11b7a072407ec0ff202903be0cd89dc806b03740bc821500fa004a007c17102f2037407786f30e8e40ec82382350bf20f2401a8633001e0c0c18781ff0211003e06e904700be05f40bc85f9001e40ec28883dd024e1bcc01a8747079218cc07e84b708ca08d477f81470dbe099c084ca4d00e60374110819b143103f60bc86e506160c740ff8a4c81df037477f81791e3a106c0df40e981ea017a073ccff16c2083c0128cfc81ab187c316822c818731f4052407d846a0f9202fc17901ba052c02f894300fa08844bb40ad84ca0272044c5131d92064a041c11903ca29f201dc3a91e450046008803b04ae0bbc0738b670a6a07ba01dc03b01ba09cc0e1407f9b9604746f3405d86a61c8c144403b8022162406e82f116ce1b846408697029605f40ca8574802301cc06e80110076075c11380ab097201fc04185a301ce01740398109046602ac039808913ce286c1a181e2811308cc0eb80e5066608f42d5874f0f560224129898081130d0c5ba40838076) (ReplayFast.packedGroup 6 0x6041b2400f801a052c004c0050012283c001800501ea25dc0ad8c2d13521724061400d801a005407780030002003400789c313b6056c2ec831103aa06f44d7801304ba205a00ac0010395003e0018365001b001407a800912ee274c04b8bc90eb61d3c3c78007043e00c4052895d0c9a1af4148800b937e1e9c50c400980060b8a003c00302b61c04138400380461634001824d0346005400c85a30016001c031800906be057c01480010046000c12680070032018c00e866b0036004a004c003000e19ac0a540078002000c12680230346005c00e858d000e003401080090296041403e81f9044e1754007846f029a00b2004c00100460084012801d000e03d412282fb005600240008007004203d417d82450006008c12681a3003a16fc1664009813e039420c82d9001235ca015c007032202da010c003004609342c68015002e0034015814b027e03fc07b809500ce074401083d48057000c0c18023049a068c2c682ed18fa1792012c0010046007406f8001002e008c00e8feb0006093400c858d002a068c07d8063004a0ba4194802980fa00da012c001002e0314001824d004600742c680a301a205ba00dc0070115000e003801b000602da00dc0230b1a003412b81a3004a089c007839d00350096000802304ae068c2c6807301ea000c00b801d000e009418f82ed032e31f46268ded0baa17941478305058a01a42b0810301c600a401586b30d9a36b2015c001002e009463e82ed0046163412b81a3032e17941628c4d01ea007400380030baa01cc2b08069060a040c071802c80530004011801d0b1a001c33984190265005e000801700460074003800d0372004c0148257011500a60008023005200340bb858d03460054038800f8046163400686a7001d00a6000800d0372008c0e5858d0a1a144c28b802904a609342e985f3011d00a60008513001a05dc01180170b1a00a40d140178002008c2c68007001a01f40fc809b08ea005c015850d0d3600bc129824d0ba61c6c047402f80020034011809b08ea00ac324869b044e128c25081fd073a07e403e858d000e068c00a801b0f0a04040a5835f00a217340f48501009d00ae0008023001a07f41ce809b08ea07e42c680070d4200ac00d8461016d00ae003802303f200aa00bc02303f2163400380170057095c05b402380020654000800d0386000c015819b1436008c4aa402b800200340dc8007016d00a60c2803a803700343614019801a12ea00bc00d0161005600686388023087c00c400f830a3c8a003c001032a001a001c00100050026000800d0012024405280110386066c4c440098002003400480110386066c4aa40098e1619ca003c001001a070c007400585f2005c0048ccb01ea001c00a80250036000405c81c3001a0014000800d017610e40c2851507d62f8a00dc0010012070c006801a802b000400481c3001a00540e5801b999600ba00ac22b001200543388439046a05d40534015800200240e1800d085e001c0c286dd0dc619442ab822b08721c5c0e4803f017610843fd400781ea005c0038f370ffa02d400a83630cd605a200ac00100b615bc00480171dca163c3ee824b0cd6190403a8c210096139a003c0010012061400b80151dca1f7412580070c821944340826f1002207a00ac0150012092c62f8093040208aa00ac0010012070c0068185002e009421c8015046a092c0038681030e1c9a00ac0010012005c01284390ade070c01981d9079e0f3421180448013005c004801100363f0c015802906ae092c335801504be058c3fe850b02a500a6000801b0dc200ac00b800903c2072c0088f3d005217ec07a8a5b020a04a434a80050dca059419c8054805300ac01480090022005c07a8b6d017600f2015c0010012072c00d86e300521c5409540298002006c37086e30012072c00b80df179e00e407a82930cd63e6445781c104a201dc06880c70166000401980f50056072c008802900263bcc020803501c9010607a8040806b174405e814f05a60afc6e840298002072c008805917ae00140148d648037163c004c01b0b16012400d8587002e002407a8faf071900260008009006a05dc0ae802e806b006c09581b7001203d40308357146e0212004c01b00621b4436580010062196c0dc833902ca002200dc01701ea1b8c029801b1ff604aa00dcfaf0f59005e000801b0d321b8477281ab0002006c34c86e11dca03342c386dd002e067c6ec867f0112345a00bc00100361a643708ee5019a161c36586dd06aa04d400b867f06da059400481b88037000400d801f839608aa00dc01f00360044115401f98fa027a00dcc7d01ea007c00d802b0ba200a4021828c8057332c015401b81ea007c01a8ccb0026006c23f8954806b004c2e88029091201bc0768d6d023a35f2014c06502b5007e01a801f0b1e00a201ac035079e007a01ec51500fd00d600081c3003e072c01a401f80020c7c01e801f03860e3201ac31f007a0e3a00fc00d01ea007c11f8081008e157401a8215073d011e05d80358496060c11c4029863e00a401a86e1058a070201ec5870a761b8a01ac0350a6614f4371403598fa05ca014c01f063e000413083351712063411581cb071d007e18f81bb0192028a003cc5f0496191a000c18f0026001c139803d00020a9c1828257032e0bb41aa800d031e)) (q (ReplayFast.packedGroup 2 0x6a4013806b13b90016001815b000a03d400a8707000e25dc005800f0025002e1a9800901ca132c0028f2108fe002a007c00512ee002407281210822283c09c8011001d0056001815b000a1c1c4ae400f80060024072815b12ba06b405240098012003600180ae8013000400f807d00060034004800f01fe) (ReplayFast.packedGroup 1 0x2800d13b6000c000800d000a0d9418881d5135e253400480e50996034c783874d0f82048c0ad83d70bb213940d687a3011a260421b839109fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28602 : (runProg 6 (evenMask 217) (s28602,get4 s28602 0) p28602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h63 h64 h72 h76 h78 h80 h84 h98 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,(R (R Z4872 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1970,Z6200,Z1970,Z1970⟩,⟨(R u64 Z2848 64),Z7243,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4174 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z5308,Z1330,Z1330⟩,⟨(R u44 Z2247 44),Z6474,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2998,Z7559,Z2998,Z2998⟩⟩,⟨⟨(R Z559 u76 76),Z4547,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5666,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2493 49),Z6726,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z962,(R (R Z4802 u8 8) u72 72),Z962,Z962⟩,⟨(R u98 Z1754 98),Z6006,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u84 Z2663 84),Z6930,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3540⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z3978 u8 8) u72 72) u78 78),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1186,(R (R Z4891 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z2055 u8 8),Z6258,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2870,Z7312,Z2870,Z2870⟩⟩,⟨⟨(R Z298 u78 78),Z4242,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,(R Z5482 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u127 127),Z7782,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z618,Z4654,Z618,Z618⟩,⟨(R u93 Z1499 93),Z5713,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),Z6794,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u84 Z1023 84),(R (R Z4819 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6054,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2731,Z6977,Z2731,Z2731⟩,Z3594⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4014 u8 8) u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5138 u78 78),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2128 109),Z6360,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z7393,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,Z5529,Z1400,Z1400⟩,⟨(R u45 Z2333 45),Z6608,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 (R u44 Z3064 44) 64)⟩,⟨⟨(R u80 Z756 80),Z4723,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1553,(R Z5793 u103 103),Z1553,Z1553⟩,⟨Z2575,Z6835,Z2575,Z2575⟩,Z3373⟩,⟨⟨(R u84 Z1039 84),(R (R Z4836 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1845 98),Z6094,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2775,Z7039,Z2775,Z2775⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R Z5227 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6420,Z2209,Z2209⟩,⟨Z2978,Z7517,Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),Z4478,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1425 12),Z5587,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6676,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z883,(R (R Z4769 u8 8) u72 72),Z883,Z883⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R u113 Z2614 113),Z6890,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3465⟩,⟨⟨Z1112,(R (R Z4854 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1940,Z6150,Z1940,Z1940⟩,⟨(R u63 Z2807 63),Z7090,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨Z1987,Z6214,Z1987,Z1987⟩,⟨Z2852,Z7263,Z2852,Z2852⟩⟩,⟨⟨Z244,Z4194,Z244,Z244⟩,⟨Z1347,Z5433,Z1347,Z1347⟩,⟨(R u44 Z2254 44),Z6482,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3009,Z7638,Z3009,Z3009⟩⟩,⟨⟨(R Z563 u76 76),Z4567,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5683 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z6748,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u84 Z970 84),(R (R Z4806 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6014,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2671,Z6950,Z2671,Z2671⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3990 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,(R (R Z4896 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2070,Z6270,Z2070,Z2070⟩,⟨Z2878,Z7330,Z2878,Z2878⟩⟩,⟨⟨(R Z321 u8 8),Z4314,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1370,Z5500,Z1370,Z1370⟩,⟨(R u109 Z2320 109),Z6572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3051 u127 127),Z7806,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4667,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5754,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z6806,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3320⟩,⟨⟨(R u84 Z1027 84),(R (R Z4823 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6066,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2750,Z6986,Z2750,Z2750⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4022 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1231,(R Z5158 u78 78),Z1231,Z1231⟩,⟨(R u98 Z2170 98),Z6372,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2934 113),Z7493,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4410,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5549,Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1564 29),Z5811,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),Z6851,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3385⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1851,Z6114,Z1851,Z1851⟩,⟨Z2780,Z7047,Z2780,Z2780⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4142 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5258,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,Z6432,Z2232,Z2232⟩,⟨Z2984,Z7531,Z2984,Z2984⟩⟩,⟨⟨(R u12 Z513 12),Z4494,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u84 Z1441 84),Z5608,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6682,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z907 u20 20),(R (R Z4774 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1640 80),Z5968,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2626,Z6896,Z2626,Z2626⟩,Z3491⟩,⟨⟨Z1128,(R (R Z4859 u8 8) u72 72),Z1128,Z1128⟩,⟨(R Z1949 u34 34),Z6162,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7165,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1166,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1166,Z1166⟩,⟨Z2030,Z6228,Z2030,Z2030⟩,⟨Z2856,Z7281,Z2856,Z2856⟩⟩,⟨⟨Z267,Z4214,Z267,Z267⟩,⟨Z1352,Z5454,Z1352,Z1352⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6498,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3028,Z7657,Z3028,Z3028⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4594,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1491 93),Z5694,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6759,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z988,(R (R Z4810 u8 8) u72 72),Z988,Z988⟩,⟨Z1765,Z6022,Z1765,Z1765⟩,⟨Z2675,Z6956,Z2675,Z2675⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3999 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5063 u78 78),Z1200,Z1200⟩,⟨(R (R Z2080 u72 72) u103 103),Z6278,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2887 u128 128),Z7341,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z343,(R Z4338 u103 103),Z343,Z343⟩,⟨Z1382,Z5518,Z1382,Z1382⟩,⟨(R u109 Z2324 109),Z6584,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u44 Z3055 44),Z7840,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z694 u16 16),Z4694,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5774,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6820,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3337⟩,⟨⟨(R u84 Z1031 84),(R (R Z4828 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1825,Z6078,Z1825,Z1825⟩,⟨Z2763,Z7003,Z2763,Z2763⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4030 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1238 84),(R (R Z5170 u78 78) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2181,Z6386,Z2181,Z2181⟩,⟨Z2959,Z7504,Z2959,Z2959⟩⟩,⟨⟨Z466,Z4427,Z466,Z466⟩,⟨Z1412,(R Z5560 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3080⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5824 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2590 49),Z6861,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3454⟩,⟨⟨(R u93 Z1082 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1860 98),Z6124,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2784,Z7063,Z2784,Z2784⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R Z4151 u78 78),Z141,Z141⟩,⟨Z1309,Z5273,Z1309,Z1309⟩,⟨(R Z2236 u108 108),Z6450,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2988,Z7536,Z2988,Z2988⟩⟩,⟨⟨Z524,Z4527,Z524,Z524⟩,⟨(R u84 Z1448 84),(R Z5630 u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2435,Z6704,Z2435,Z2435⟩,(R Z3205 u128 128)⟩,⟨⟨Z927,(R (R Z4778 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1654 u128 128),Z5982,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2651 u20 20),Z6905,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3500⟩,⟨⟨Z1137,(R (R Z4863 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u98 Z1956 98),Z6180,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7206,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1174,(R (R Z4886 u8 8) u72 72),Z1174,Z1174⟩,⟨Z2038,Z6246,Z2038,Z2038⟩,⟨(R u64 Z2860 64),Z7307,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4226,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1356,Z5464,Z1356,Z1356⟩,⟨(R u45 Z2297 45),Z6512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3035,Z7710,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z579 12),Z4610,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1495 93),(R Z5709 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6768,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u84 Z1019 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,Z6038,Z1789,Z1789⟩,⟨(R u113 Z2713 113),Z6966,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4007 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1210,(R Z5112 u78 78),Z1210,Z1210⟩,⟨(R u109 Z2110 109),Z6350,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u128 128),Z7375,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4359,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,(R Z5524 u103 103),Z1388,Z1388⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,(R u44 Z3060 44)⟩,⟨⟨(R Z745 u16 16),Z4711,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z5786,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z6826,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3353⟩,⟨⟨(R u84 Z1035 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u44 Z1835 44),Z6086,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2771,Z7025,Z2771,Z2771⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4038 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1251 u72 72),Z5213,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2191 44),Z6408,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2970,Z7510,Z2970,Z2970⟩⟩,⟨⟨Z478,Z4454,Z478,Z478⟩,⟨Z1417,Z5573,Z1417,Z1417⟩,⟨(R u109 Z2363 109),Z6662,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5850,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),Z6876,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩,⟨⟨Z1101,(R (R Z4850 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z6136,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2795 63),Z7084,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4163 u78 78),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,Z5283,Z1323,Z1323⟩,⟨(R Z2240 u108 108),Z6462,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2994,Z7543,Z2994,Z2994⟩⟩,⟨⟨Z551,Z4539,Z551,Z551⟩,⟨(R u84 Z1457 84),Z5653,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6718,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3209⟩,⟨⟨(R Z957 u20 20),(R (R Z4782 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1749 98),Z5994,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2659,Z6919,Z2659,Z2659⟩,Z3506⟩,⟨⟨Z1143,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1143,Z1143⟩,⟨Z1966,Z6188,Z1966,Z1966⟩,⟨Z2844,Z7229,Z2844,Z2844⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,(R (R Z4873 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1974,Z6202,Z1974,Z1974⟩,⟨(R u64 Z2849 64),Z7244,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4179 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,Z5419,Z1336,Z1336⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6476,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2999,Z7569,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u76 76),Z4555,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),Z5667,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),Z6727,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u84 Z967 84),(R (R Z4803 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u98 Z1755 98),Z6008,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2665,Z6946,Z2665,Z2665⟩,Z3542⟩⟩,⟨⟨⟨Z35,(R (R (R Z3979 u8 8) u72 72) u78 78),Z35,Z35⟩,⟨Z1187,(R (R Z4892 u8 8) u72 72),Z1187,Z1187⟩,⟨(R Z2056 u8 8),Z6260,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2872,Z7314,Z2872,Z2872⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4243,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1365,(R Z5484 u103 103),Z1365,Z1365⟩,⟨(R u109 Z2317 109),Z6524,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3048 u127 127),Z7785,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4662,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5714,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6798,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨(R u84 Z1024 84),(R (R Z4820 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6056,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2734,Z6979,Z2734,Z2734⟩,Z3595⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4015 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5150 u78 78),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2133 u97 97),Z6366,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2927 113),Z7489,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z429,Z4386,Z429,Z429⟩,⟨Z1405,Z5530,Z1405,Z1405⟩,⟨(R u45 Z2334 45),Z6610,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),(R Z5794 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),Z6837,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3375⟩,⟨⟨(R u84 Z1040 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 Z1847 98),Z6096,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2776,Z7041,Z2776,Z2776⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4130 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),Z5237,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2229,Z6426,Z2229,Z2229⟩,⟨Z2979,Z7518,Z2979,Z2979⟩⟩,⟨⟨(R Z510 u78 78),Z4479,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u12 Z1429 12),Z5595,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2395 45),Z6678,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z904 u20 20),(R (R Z4770 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u64 Z1624 64),Z5958,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2615 113),Z6892,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3467⟩,⟨⟨Z1114,(R (R Z4855 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1945 u34 34),Z6154,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2810,Z7091,Z2810,Z2810⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1160,Z1160⟩,⟨Z1996,Z6218,Z1996,Z1996⟩,⟨Z2853,Z7268,Z2853,Z2853⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1348,Z5434,Z1348,Z1348⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6484,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3015,Z7652,Z3015,Z3015⟩⟩,⟨⟨Z564,Z4574,Z564,Z564⟩,⟨(R u93 Z1488 93),(R Z5685 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6750,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u84 Z971 84),(R (R Z4807 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6016,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u84 Z2672 84),Z6951,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3991 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1197,(R (R Z4898 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2073,Z6272,Z2073,Z2073⟩,⟨Z2879,Z7332,Z2879,Z2879⟩⟩,⟨⟨(R Z322 u8 8),Z4318,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z6578,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3052,Z7810,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4682,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5766 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3325⟩,⟨⟨(R u84 Z1028 84),(R (R Z4824 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨Z2754,Z6987,Z2754,Z2754⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4023 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1232 84),(R Z5162 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u98 Z2171 98),Z6378,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2942,Z7495,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5555,Z1409,Z1409⟩,⟨(R u45 Z2338 45),Z6618,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1565 29),Z5812,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),Z6854,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3405⟩,⟨⟨(R u93 Z1070 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6118,Z1854,Z1854⟩,⟨Z2781,Z7049,Z2781,Z2781⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4143 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),Z5270,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6434,Z2233,Z2233⟩,⟨Z2985,Z7533,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z518 12),Z4502,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1443,Z5610,Z1443,Z1443⟩,⟨(R u109 Z2409 109),Z6684,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3158⟩,⟨⟨(R u84 Z920 84),(R (R Z4775 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u80 Z1644 80),Z5974,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2628,Z6897,Z2628,Z2628⟩,Z3493⟩,⟨⟨Z1133,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1133,Z1133⟩,⟨(R u98 Z1951 98),Z6164,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2835 u127 127),Z7177,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z4883 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2031,Z6238,Z2031,Z2031⟩,⟨(R u64 Z2857 64),Z7284,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z268 u8 8),Z4215,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6500,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3029,Z7658,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z573 12),Z4595,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1492 93),Z5695,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6760,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u84 Z1016 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1770,Z6024,Z1770,Z1770⟩,⟨Z2681,Z6959,Z2681,Z2681⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4002 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R Z5089 u78 78),Z1201,Z1201⟩,⟨(R (R Z2081 u72 72) u103 103),Z6280,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2888 u128 128),Z7344,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4350,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,Z5519,Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3056,Z7844,Z3056,Z3056⟩⟩,⟨⟨(R Z695 u16 16),Z4698,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5776,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z6821,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3339⟩,⟨⟨(R u84 Z1032 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u44 Z1826 44),Z6080,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2764,Z7004,Z2764,Z2764⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4031 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1240 84),(R Z5175 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u98 Z2182 98),Z6392,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2962,Z7506,Z2962,Z2962⟩⟩,⟨⟨(R u12 Z471 12),Z4434,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1413,(R Z5563 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2358 109),Z6656,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3082⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5832 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3455⟩,⟨⟨(R u93 Z1083 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z6126,Z1863,Z1863⟩,⟨Z2785,Z7066,Z2785,Z2785⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4155 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨(R Z2237 u108 108),Z6452,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2990,Z7540,Z2990,Z2990⟩⟩,⟨⟨Z528,Z4531,Z528,Z528⟩,⟨(R u84 Z1450 84),Z5635,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6713,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,(R Z3206 u128 128)⟩,⟨⟨Z934,(R (R Z4779 u8 8) u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5984,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2652 u20 20),Z6906,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3501⟩,⟨⟨Z1139,(R (R Z4864 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u98 Z1957 98),Z6182,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7207,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R (R Z4887 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2042,Z6248,Z2042,Z2042⟩,⟨Z2863,Z7308,Z2863,Z2863⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4230,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1357,(R Z5465 u103 103),Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),Z6514,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3041,Z7725,Z3041,Z3041⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4611,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1496 93),Z5710,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z6770,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u84 Z1020 84),(R (R Z4816 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1791,Z6046,Z1791,Z1791⟩,⟨(R u113 Z2714 113),Z6971,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4009 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1216,(R Z5113 u78 78),Z1216,Z1216⟩,⟨(R u109 Z2115 109),Z6354,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2892 u128 128),Z7383,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4362,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z6594,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3061⟩,⟨⟨(R Z747 u16 16),Z4714,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5789 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6827,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3357⟩,⟨⟨(R u84 Z1036 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u44 Z1836 44),Z6088,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2772,Z7028,Z2772,Z2772⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4039 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨(R u44 Z2197 44),Z6414,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2973,Z7513,Z2973,Z2973⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4458,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1419 12),Z5581,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2382,Z6666,Z2382,Z2382⟩,(R Z3100 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5854,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z6884,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩,⟨⟨Z1107,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1107,Z1107⟩,⟨(R u109 Z1906 109),Z6138,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2796 63),Z7086,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3756⟩⟩,⟨⟨⟨Z194,(R Z4167 u78 78),Z194,Z194⟩,⟨Z1327,(R Z5286 u103 103),Z1327,Z1327⟩,⟨Z2241,Z6464,Z2241,Z2241⟩,⟨Z2995,Z7544,Z2995,Z2995⟩⟩,⟨⟨Z555,Z4542,Z555,Z555⟩,⟨(R Z1462 u76 76),Z5660,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2490 49),Z6719,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R Z958 u20 20),(R (R Z4799 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u98 Z1750 98),Z5996,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2660,Z6920,Z2660,Z2660⟩,Z3527⟩,⟨⟨Z1144,(R (R Z4869 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u98 Z1967 98),Z6190,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u64 Z2845 64),Z7230,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1154,(R (R Z4874 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1983,Z6210,Z1983,Z1983⟩,⟨Z2850,Z7245,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z233 65),(R Z4182 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z5428,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6478,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u63 Z3005 63),Z7618,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4558 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),Z5669,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6729,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u84 Z968 84),(R (R Z4804 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u98 Z1756 98),Z6010,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u84 Z2667 84),Z6947,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3982 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,(R (R Z4894 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2067,Z6262,Z2067,Z2067⟩,⟨Z2873,Z7318,Z2873,Z2873⟩⟩,⟨⟨Z300,Z4246,Z300,Z300⟩,⟨Z1368,(R Z5486 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6528,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,Z7789,Z3049,Z3049⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4663,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5715,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3318⟩,⟨⟨(R u84 Z1025 84),(R (R Z4821 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6058,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2748,Z6980,Z2748,Z2748⟩,Z3596⟩⟩,⟨⟨⟨Z88,(R (R (R Z4018 u8 8) u72 72) u103 103),Z88,Z88⟩,⟨(R u84 Z1228 84),(R Z5152 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z7490,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4394,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,Z5532,Z1406,Z1406⟩,⟨(R u45 Z2335 45),Z6612,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u44 Z3066 44)⟩,⟨⟨Z768,(R (R (R Z4753 u8 8) u72 72) u78 78),Z768,Z768⟩,⟨(R u29 Z1555 29),Z5798,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z6848,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3382⟩,⟨⟨(R u84 Z1041 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 Z1848 98),Z6106,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2777,Z7042,Z2777,Z2777⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4134 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5248,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨Z2982,Z7519,Z2982,Z2982⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4486,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1432 12),Z5598,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6680,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z905 u20 20),(R (R Z4771 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1627 u16 16),Z5960,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2616 113),Z6893,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩,⟨⟨Z1119,(R (R Z4856 u8 8) u72 72),Z1119,Z1119⟩,⟨(R Z1946 u34 34),Z6156,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2817,Z7093,Z2817,Z2817⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1161,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1161,Z1161⟩,⟨Z1998,Z6220,Z1998,Z1998⟩,⟨(R u64 Z2854 64),Z7278,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z255,Z4202,Z255,Z255⟩,⟨Z1349,Z5436,Z1349,Z1349⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6486,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u63 Z3018 63),Z7655,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z567 12),Z4579,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),Z5690,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6753,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u84 Z972 84),(R (R Z4808 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6018,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u84 Z2673 84),Z6953,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3994 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1198,(R (R Z4899 u8 8) u72 72),Z1198,Z1198⟩,⟨(R (R Z2078 u72 72) u103 103),Z6274,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2882,Z7338,Z2882,Z2882⟩⟩,⟨⟨(R Z323 u8 8),Z4327,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1380,Z5503,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3053 64),Z7834,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4683,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),Z5770,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z6813,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3327⟩,⟨⟨(R u84 Z1029 84),(R (R Z4826 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u44 Z1823 44),Z6070,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2756,Z6989,Z2756,Z2756⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4026 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1234 84),(R Z5163 u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u98 Z2179 98),Z6382,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2946,Z7501,Z2946,Z2946⟩⟩,⟨⟨Z459,Z4415,Z459,Z459⟩,⟨Z1410,Z5556,Z1410,Z1410⟩,⟨(R u45 Z2339 45),Z6620,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5814,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2588 49),Z6857,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3451⟩,⟨⟨(R u93 Z1076 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1856 98),Z6120,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2782,Z7054,Z2782,Z2782⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4147 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5271,Z1304,Z1304⟩,⟨Z2234,Z6436,Z2234,Z2234⟩,⟨Z2986,Z7534,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z519 12),Z4506,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1444 84),Z5611,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2412 109),Z6692,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u80 Z1646 80),Z5978,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2649,Z6901,Z2649,Z2649⟩,Z3495⟩,⟨⟨Z1134,(R (R Z4861 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1953,Z6170,Z1953,Z1953⟩,⟨(R Z2836 u103 103),Z7202,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1170,(R (R Z4884 u8 8) u72 72),Z1170,Z1170⟩,⟨Z2032,Z6242,Z2032,Z2032⟩,⟨(R u64 Z2858 64),Z7285,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z269 u8 8),Z4218,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1354,Z5460,Z1354,Z1354⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6502,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3033,Z7680,Z3033,Z3033⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4602,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1493 93),Z5703,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z6762,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u84 Z1017 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1786,Z6030,Z1786,Z1786⟩,⟨(R u49 Z2682 49),Z6962,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4003 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R Z5092 u78 78),Z1203,Z1203⟩,⟨(R Z2082 u72 72),Z6286,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2889,Z7351,Z2889,Z2889⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4354,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1384,Z5521,Z1384,Z1384⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3057 64),Z7846,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨(R u93 Z1527 93),Z5780,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z6824,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3351⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u44 Z1827 44),Z6082,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2768,Z7022,Z2768,Z2768⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4034 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1242,(R Z5187 u78 78),Z1242,Z1242⟩,⟨(R Z2185 u108 108),Z6402,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,Z7508,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z472 12),Z4442,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1414,Z5568,Z1414,Z1414⟩,⟨(R u109 Z2360 109),Z6658,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3087⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5847,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),Z6872,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3456⟩,⟨⟨Z1095,(R (R Z4847 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1869 u108 108),Z6128,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2786,Z7082,Z2786,Z2786⟩,Z3738⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4158 u78 78) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1321,(R Z5277 u103 103),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z6458,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2991,Z7541,Z2991,Z2991⟩⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨Z1452,Z5636,Z1452,Z1452⟩,⟨(R u80 Z2470 80),Z6714,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3207 u128 128)⟩,⟨⟨Z936,(R (R Z4780 u8 8) u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5986,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2653 u20 20),Z6911,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3503⟩,⟨⟨Z1140,(R (R Z4865 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u98 Z1962 98),Z6184,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2840,Z7209,Z2840,Z2840⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R (R Z4889 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2044,Z6250,Z2044,Z2044⟩,⟨Z2867,Z7309,Z2867,Z2867⟩⟩,⟨⟨(R Z296 u72 72),Z4231,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6516,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,Z7770,Z3045,Z3045⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4615,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1497 93),Z5711,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6774,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u84 Z1021 84),(R (R Z4817 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1799,Z6048,Z1799,Z1799⟩,⟨(R u113 Z2719 113),Z6973,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4010 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5117 u78 78),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2121 109),Z6356,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z7386,Z2893,Z2893⟩⟩,⟨⟨(R Z352 u103 103),Z4363,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,Z5527,Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z6596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u44 Z3062 44)⟩,⟨⟨(R Z748 u16 16),Z4715,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5790 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3359⟩,⟨⟨(R u84 Z1037 84),(R (R Z4834 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,Z6090,Z1837,Z1837⟩,⟨Z2773,Z7029,Z2773,Z2773⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4042 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),Z5218,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2198 44),Z6416,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2975,Z7514,Z2975,Z2975⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4462,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1420,Z5582,Z1420,Z1420⟩,⟨(R u45 Z2384 45),Z6668,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5869,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),Z6885,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3463⟩,⟨⟨Z1108,(R (R Z4852 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R Z1920 u97 97) u103 103),Z6146,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2797,Z7087,Z2797,Z2797⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4170 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,Z5300,Z1328,Z1328⟩,⟨(R u44 Z2243 44),Z6470,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2996,Z7553,Z2996,Z2996⟩⟩,⟨⟨Z556,Z4543,Z556,Z556⟩,⟨(R u29 Z1473 29),(R Z5664 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),Z6722,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z959 u20 20),(R (R Z4800 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1751 98),Z5998,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u84 Z2661 84),Z6921,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3531⟩,⟨⟨Z1145,(R (R Z4870 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u98 Z1968 98),Z6192,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2846,Z7232,Z2846,Z2846⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1155,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1155,Z1155⟩,⟨Z1984,Z6212,Z1984,Z1984⟩,⟨(R u64 Z2851 64),Z7260,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4183 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,Z5429,Z1345,Z1345⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6480,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3006 63),Z7625,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4563,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5670,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z6743,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6012,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u84 Z2669 84),Z6948,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3983 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,(R (R Z4895 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2068,Z6264,Z2068,Z2068⟩,⟨Z2876,Z7323,Z2876,Z2876⟩⟩,⟨⟨Z320,Z4247,Z320,Z320⟩,⟨Z1369,Z5491,Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z6570,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3050 u127 127),Z7803,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4666,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5735,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2527 49),Z6804,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3319⟩,⟨⟨(R u84 Z1026 84),(R (R Z4822 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1815 u97 97),Z6060,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2749,Z6983,Z2749,Z2749⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1229,(R Z5155 u78 78),Z1229,Z1229⟩,⟨(R u44 Z2152 44),Z6370,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2933 113),Z7492,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5547,Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z6614,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3067⟩,⟨⟨Z776,(R (R (R Z4754 u8 8) u72 72) u78 78),Z776,Z776⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5799,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3384⟩,⟨⟨Z1042,(R (R Z4840 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1850,Z6108,Z1850,Z1850⟩,⟨Z2778,Z7045,Z2778,Z2778⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4138 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5255,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2231,Z6430,Z2231,Z2231⟩,⟨Z2983,Z7520,Z2983,Z2983⟩⟩,⟨⟨Z512,Z4487,Z512,Z512⟩,⟨Z1440,Z5605,Z1440,Z1440⟩,⟨(R u45 Z2397 45),Z6681,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z906 u20 20),(R (R Z4772 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1638 80),Z5966,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2617 113),Z6895,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩,⟨⟨Z1124,(R (R Z4857 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1948,Z6158,Z1948,Z1948⟩,⟨Z2820,Z7124,Z2820,Z2820⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1165,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1165,Z1165⟩,⟨Z2001,Z6224,Z2001,Z2001⟩,⟨(R u64 Z2855 64),Z7280,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z256,Z4206,Z256,Z256⟩,⟨Z1350,Z5441,Z1350,Z1350⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6488,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3023,Z7656,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z568 12),(R Z4590 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1490 93),Z5691,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6758,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z980,(R (R Z4809 u8 8) u72 72),Z980,Z980⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6020,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u84 Z2674 84),Z6954,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3998 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,(R (R Z4901 u8 8) u72 72),Z1199,Z1199⟩,⟨(R (R Z2079 u72 72) u103 103),Z6276,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2885,Z7340,Z2885,Z2885⟩⟩,⟨⟨Z340,Z4330,Z340,Z340⟩,⟨Z1381,Z5504,Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z6582,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,Z7835,Z3054,Z3054⟩⟩,⟨⟨(R Z693 u16 16),Z4686,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5772,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z6816,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3335⟩,⟨⟨(R u84 Z1030 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1824,Z6072,Z1824,Z1824⟩,⟨Z2762,Z6990,Z2762,Z2762⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4027 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1236,(R (R Z5168 u78 78) u103 103),Z1236,Z1236⟩,⟨(R u98 Z2180 98),Z6384,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2958,Z7503,Z2958,Z2958⟩⟩,⟨⟨(R u12 Z460 12),Z4422,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1411,Z5557,Z1411,Z1411⟩,⟨(R u109 Z2356 109),Z6624,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1567 29),(R Z5820 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),Z6858,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3452⟩,⟨⟨(R u93 Z1077 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1857 98),Z6122,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2783,Z7057,Z2783,Z2783⟩,Z3729⟩⟩,⟨⟨⟨Z139,(R Z4150 u78 78),Z139,Z139⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,⟨Z2987,Z7535,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z522 12),Z4519,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1446,Z5615,Z1446,Z1446⟩,⟨(R u109 Z2421 109),Z6696,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u84 Z923 84),(R (R Z4777 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u80 Z1649 80),Z5980,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2650 u20 20),Z6903,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3498⟩,⟨⟨Z1135,(R (R Z4862 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1954,Z6178,Z1954,Z1954⟩,⟨(R (R Z2837 u103 103) u127 127),Z7203,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,(R (R Z4885 u8 8) u72 72),Z1172,Z1172⟩,⟨Z2033,Z6244,Z2033,Z2033⟩,⟨Z2859,Z7290,Z2859,Z2859⟩⟩,⟨⟨(R Z270 u8 8),Z4219,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨(R u44 Z2263 44),Z6504,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3034,Z7703,Z3034,Z3034⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4607,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1494 93),Z5708,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z6766,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u84 Z1018 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1788,Z6034,Z1788,Z1788⟩,⟨(R u113 Z2708 113),Z6965,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4006 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1205,(R Z5105 u78 78),Z1205,Z1205⟩,⟨Z2083,Z6288,Z2083,Z2083⟩,⟨(R Z2890 u128 128),Z7368,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4358,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1385,Z5522,Z1385,Z1385⟩,⟨(R u109 Z2328 109),Z6590,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨Z724,Z4710,Z724,Z724⟩,⟨(R u93 Z1528 93),Z5784,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6825,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3352⟩,⟨⟨(R u84 Z1034 84),(R (R Z4831 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1828,Z6084,Z1828,Z1828⟩,⟨Z2769,Z7024,Z2769,Z2769⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4035 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1245 84),(R Z5188 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2189,Z6404,Z2189,Z2189⟩,⟨Z2967,Z7509,Z2967,Z2967⟩⟩,⟨⟨(R u12 Z475 12),Z4450,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1416 12),Z5569,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2361 109),Z6660,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3093⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5848,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),Z6875,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3458⟩,⟨⟨Z1096,(R (R Z4849 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u45 Z1873 45),Z6134,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z7083,Z2787,Z2787⟩,Z3739⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4162 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1322,Z5281,Z1322,Z1322⟩,⟨(R Z2239 u108 108),Z6460,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2993,Z7542,Z2993,Z2993⟩⟩,⟨⟨Z550,Z4538,Z550,Z550⟩,⟨(R u84 Z1454 84),Z5648,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u80 Z2476 80),Z6715,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3208 u128 128)⟩,⟨⟨Z953,(R (R Z4781 u8 8) u72 72),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5988,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2654 u20 20),Z6912,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3505⟩,⟨⟨Z1142,(R (R Z4866 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u98 Z1963 98),Z6186,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2841,Z7210,Z2841,Z2841⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,(R (R Z4890 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z2053 u8 8),Z6252,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2869,Z7311,Z2869,Z2869⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4234,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1359,Z5476,Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6518,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3046 u127 127),Z7771,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4651,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1498 93),Z5712,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,Z6777,Z2522,Z2522⟩,(R u64 Z3283 64)⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,Z6050,Z1800,Z1800⟩,⟨(R u113 Z2726 113),Z6976,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4011 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5128 u78 78),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4370,Z406,Z406⟩,⟨Z1396,Z5528,Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z6606,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3063 64)⟩,⟨⟨(R u80 Z755 80),Z4722,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R Z5792 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6834,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3372⟩,⟨⟨(R u84 Z1038 84),(R (R Z4835 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u44 Z1838 44),Z6092,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2774,Z7037,Z2774,Z2774⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4043 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1266 29),Z5220,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2199 44),Z6418,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2976,Z7516,Z2976,Z2976⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4463,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u12 Z1423 12),Z5584,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6674,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5954,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3464⟩,⟨⟨Z1111,(R (R Z4853 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨Z2803,Z7089,Z2803,Z2803⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4171 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z5307,Z1329,Z1329⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6472,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2997,Z7555,Z2997,Z2997⟩⟩,⟨⟨Z557,Z4546,Z557,Z557⟩,⟨(R u29 Z1477 29),Z5665,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6725,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z960 u20 20),(R (R Z4801 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1752 98),Z6000,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2662,Z6927,Z2662,Z2662⟩,Z3536⟩,⟨⟨Z1146,(R (R Z4871 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u98 Z1969 98),Z6198,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2847,Z7236,Z2847,Z2847⟩,Z3857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28602 ok28602)
