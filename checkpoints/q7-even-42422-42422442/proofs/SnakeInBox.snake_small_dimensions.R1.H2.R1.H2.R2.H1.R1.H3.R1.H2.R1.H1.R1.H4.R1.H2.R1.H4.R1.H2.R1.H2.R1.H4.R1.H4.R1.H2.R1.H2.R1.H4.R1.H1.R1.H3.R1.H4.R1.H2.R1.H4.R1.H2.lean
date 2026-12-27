import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s35015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967322124340) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 963882481718313036) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 698139315498287116) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724904574675183108148) (lf 8707529812508821061644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476770955) (lf 1008905279020490804) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687688) (lf 1130494776001740822) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345000124) (lf 8707538824106122330132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12080816274) (lf 774711505488019486) (lf 12080816274) (lf 12080816274)) (node (lf 1466523) (lf 918833285667848244) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 1130533260654116912) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 1153051257046138902) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 7896125284738862252062) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 918844280784126024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638012073) (lf 1130538762775740532) (lf 15638012073) (lf 15638012073)) (node (lf 3490145) (lf 9076770958549554233392) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 7527055302971760164908) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 1071941932861472780) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 8707745985290935238668) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828891447050372) (lf 1144014369366499382) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460757) (lf 8264961095818015064110) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826971) (lf 1130537656955863062) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 882786896194338836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615985488007) (lf 7379472335485979164702) (lf 100615985488007) (lf 100615985488007)) (node (lf 1024061) (lf 7527136373262611120182) (lf 1024061) (lf 1024061)) (node (lf 1990819) (lf 1071964473856475204) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 8560172045895129923620) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 864785697729937452) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1892487) (lf 1144026463994544204) (lf 1892487) (lf 1892487)) (node (lf 68726792429645) (lf 6051207670890045292552) (lf 68726792429645) (lf 68726792429645)) (node (lf 3277173) (lf 140750642348100) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11074183301) (lf 1135001672419401772) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 7379517379178834346028) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726246480931749908) (lf 1130533258372415502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896665) (lf 6493992582353198022670) (lf 16577896665) (lf 16577896665))) (node (node (lf 11745222795) (lf 918844280247222307) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 7896125293534955274286) (lf 100617327796375) (lf 100617327796375)) (node (lf 1024093) (lf 1130537657895387172) (lf 1024093) (lf 1024093)) (node (lf 3227907) (lf 1153055654958497812) (lf 3227907) (lf 3227907))) (node (node (lf 172041) (lf 9371729702649489375262) (lf 172041) (lf 172041)) (node (lf 4228243487) (lf 9371864823832450269238) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 138005219033168) (lf 15638241445) (lf 15638241445)) (node (lf 3522881) (lf 1153051257985663012) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 1144009974139043886) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 96767426125872) (lf 15638143177) (lf 15638143177)) (node (lf 8523735147) (lf 8707610875103090622472) (lf 8523735147) (lf 8523735147)) (node (lf 3539325) (lf 1071984262045827152) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 1135002771931029550) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 8265042159511796252716) (lf 4362477613) (lf 4362477613)) (node (lf 16577650839) (lf 972862741596012564) (lf 16577650839) (lf 16577650839)) (node (lf 1040507) (lf 1153029266276384782) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 117653516222531) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 8264961099116549947444) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 1071947981182058534) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 1153018271696814102) (lf 3244301) (lf 3244301))) (node (node (lf 1288081174635470862) (lf 9297978755151535980574) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575601) (lf 9371846814931498893376) (lf 12953575601) (lf 12953575601)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 9076861025044543668262) (lf 3359063) (lf 3359063))) (node (node (lf 792726454291169416) (lf 1135007172930797622) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551710789) (lf 85221278613512) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315726417) (lf 8560262102494514708488) (lf 7315726417) (lf 7315726417)) (node (lf 819741998096760862) (lf 1153052362060709992) (lf 819741998096760862) (lf 819741998096760862))))) (node (node (node (node (lf 548875) (lf 109962438402120) (lf 548875) (lf 548875)) (node (lf 59926672416781) (lf 123156577386580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 747682759690207244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104664576181) (lf 738667310071709708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3020005387) (lf 1144013269854871604) (lf 3020005387) (lf 3020005387)) (node (lf 16308920467) (lf 7379508373079091216430) (lf 16308920467) (lf 16308920467)) (node (lf 778323) (lf 1130511268676403222) (lf 778323) (lf 778323)) (node (lf 14093884496544902529118) (lf 738671708118220820) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 864783498035593246) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 9371864822732938641460) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 1107982275759226928) (lf 942147) (lf 942147)) (node (lf 3227941) (lf 747687703466000420) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 963857187447930910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 1008916274136907848) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091)) (node (lf 3260771) (lf 1153049059767681072) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2483134469) (lf 864785697394393132) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 9297942734051098345516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309215443) (lf 738675560569667598) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 1062926485121794060) (lf 16577781943) (lf 16577781943))) (node (node (lf 1215988393071165446) (lf 918839888039215168) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1098981675319574676) (lf 7527136368864564609070) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 9076680871163843870740) (lf 17249067233) (lf 17249067233))) (node (node (lf 819742003734659206) (lf 8264916051025648255006) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 9298023804341949300790) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 140750642962500) (lf 7852597349) (lf 7852597349)) (node (lf 3211569) (lf 1044925280483409956) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113556504708) (lf 963864889532268588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9298167931624653324364) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307900154029) (lf 7969669054559328321544) (lf 130307900154029) (lf 130307900154029)) (node (lf 3252619) (lf 8707908145663846449220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 105015105872015) (lf 8264961094718503436332) (lf 105015105872015) (lf 105015105872015)) (node (lf 12617996333166656897046) (lf 140754333843470) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17248985321) (lf 8781388847497343172622) (lf 17248985321) (lf 17248985321))) (node (node (lf 11879440525) (lf 1008916274136809507) (lf 11879440525) (lf 11879440525)) (node (lf 855784546461073558) (lf 963865983540953134) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 792724804284579878) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 7969732112650693017622) (lf 3416479) (lf 3416479))) (node (node (lf 1261056275651919880) (lf 7527082316872943042590) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575599) (lf 1144014369366638646) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 1130531064315183192) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 8707655927592038826022) (lf 3227973) (lf 3227973))) (node (node (lf 8486322021408760414342) (lf 918833291304992820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 1130481580922486792) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 882780299124572168) (lf 16040943791) (lf 16040943791)) (node (lf 3441023) (lf 1108015258624950352) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1368199) (lf 819754099167117364) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 7896125292435443646508) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 1130531059751780372) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 140747018469390) (lf 2056427) (lf 2056427))) (node (node (lf 7748434236364146507923) (lf 138546787287107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 7527136372163099492404) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8707745990788493377558) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140077751713934) (lf 864777995511398430) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728433) (lf 9298077853035035983936) (lf 141300197728433) (lf 141300197728433)) (node (lf 1958119) (lf 140754334580840) (lf 1958119) (lf 1958119)) (node (lf 3539287) (lf 7969876242132420296752) (lf 3539287) (lf 3539287))) (node (node (lf 1044931881915957384) (lf 105564391243840) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657385143260479536) (lf 8707908112678497615880) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 86867056287774) (lf 1153055660864077932) (lf 86867056287774) (lf 86867056287774))))) (node (node (node (node (lf 1335429) (lf 117659019796566) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1144031964371599446) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663119) (lf 1130511268005314572) (lf 1663119) (lf 1663119)) (node (lf 139104664461493) (lf 7969741114352389636108) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5167751181) (lf 100066497560630) (lf 5167751181) (lf 5167751181)) (node (lf 29140480991253) (lf 8264952088618760306734) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 972859991139221526) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 747678907372978196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5838725143) (lf 963862689837924382) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 1144013269855010868) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 107762542051396) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 7231916400593078714404) (lf 3162407) (lf 3162407))) (node (node (lf 95119098552453) (lf 8265105202209998159902) (lf 95119098552453) (lf 95119098552453)) (node (lf 125357748953220) (lf 9298122893429356281928) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023324234301610) (lf 5534689829625983565832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 1153051258790969392) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 918828892922937388) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 7379508371979579588652) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369477) (lf 1130500273023090702) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805995245751) (lf 1153040261258608652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671480971) (lf 963875879145463872) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 9298023799943902789678) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1130511269615927332) (lf 6510321749) (lf 6510321749)) (node (lf 17249050817) (lf 1107966880113098772) (lf 17249050817) (lf 17249050817))) (node (node (lf 963870386419851398) (lf 6715398556030482104350) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 138003205521488) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 140748494864420) (lf 3473723) (lf 3473723))) (node (node (lf 10847144907794593103878) (lf 810743601713020974) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1144031961552699476) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 6493992579054663139336) (lf 139104127393965) (lf 139104127393965)) (node (lf 3187075) (lf 9076861041537218084932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 900815587818102830) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 7527136367765052981292) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748119) (lf 1130493676355878932) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913527000) (lf 7231916388498450808846) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1155209) (lf 112155823800387) (lf 1155209) (lf 1155209)) (node (lf 1107989974220062870) (lf 9298122879135705120814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 91269867634726) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 6494001593950499291158) (lf 3547567) (lf 3547567))) (node (node (lf 156134677839884) (lf 9297969747952281223198) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292319) (lf 9298167919530025418806) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 1130534362850115672) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7969876236634862157862) (lf 3457357) (lf 3457357))) (node (node (lf 128104447402149) (lf 1135006073419169844) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 738675560167014408) (lf 15772262603) (lf 15772262603)) (node (lf 17114718383) (lf 8781532959386884407304) (lf 17114718383) (lf 17114718383)) (node (lf 11275624515) (lf 1153049062452035672) (lf 11275624515) (lf 11275624515)))) (node (node (node (lf 13490004103) (lf 918833285130903604) (lf 13490004103) (lf 13490004103)) (node (lf 106114751766697) (lf 963864884029325356) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287332425) (lf 1130534358286712852) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 9076861011850404134926) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 172037) (lf 1135024764781297750) (lf 172037) (lf 172037)) (node (lf 1548459) (lf 9298023803242437673012) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 1130511270421233712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391773) (lf 1044917583902015510) (lf 3391773) (lf 3391773))) (node (node (lf 15033958558) (lf 9371810767442782191646) (lf 15033958558) (lf 15033958558)) (node (lf 565315) (lf 1135012667535818816) (lf 565315) (lf 565315)) (node (lf 1892519) (lf 1130537662727225452) (lf 1892519) (lf 1892519)) (node (lf 3473755) (lf 1044931877553176624) (lf 3473755) (lf 3473755))) (node (node (lf 11745468587) (lf 1144019869743693888) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 9076861008551869251592) (lf 16443662547) (lf 16443662547)) (lf 1008893184392585246)))) (node (node (node (node (lf 1335443) (lf 138549740724348) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 6641611587432091074604) (lf 97318390243469) (lf 97318390243469)) (node (lf 130856783528078) (lf 1044920335097200652) (lf 130856783528078) (lf 130856783528078)) (node (lf 13798700558169410289718) (lf 1153018271025725452) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 11610988677) (lf 1008906378532118582) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 7379517380278345973806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 1062934734277804054) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 8707655917696434176020) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 47832447049751) (lf 6420241643651337650206) (lf 47832447049751) (lf 47832447049751)) (node (lf 499765) (lf 9298167918430513791028) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 8707655926492527198244) (lf 3309863) (lf 3309863))) (node (node (lf 125905424130181) (lf 9371954882630858309662) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646727) (lf 9372081006510169096264) (lf 1646727) (lf 1646727)) (node (lf 7315693613) (lf 7969660047360073564168) (lf 7315693613) (lf 7315693613)) (node (lf 3457393) (lf 972885277557784644) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 1008900880973791267) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 8264952087519248678956) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610133) (lf 137998239399950) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805189939383) (lf 666610815545278478) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1171591) (lf 1135012670153392192) (lf 1171591) (lf 1171591)) (node (lf 7986405399) (lf 8265042160611307880494) (lf 7986405399) (lf 7986405399)) (node (lf 8389369941) (lf 1130531060825522212) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 1153040261795479572) (lf 3162371) (lf 3162371))) (node (node (lf 5972877333) (lf 783713202218582046) (lf 5972877333) (lf 5972877333)) (node (lf 8523358271) (lf 918834385179476022) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 138004547862608) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 8707908128071660404772) (lf 3375425) (lf 3375425))) (node (node (lf 96218610196615) (lf 918829992770109486) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745161) (lf 9298167937122211463254) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930401964) (lf 1153011673687425032) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3416479) (lf 1098997064119550032) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 95663149309998) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 9298023798844391161900) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 1130500273425743892) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999036632) (lf 882783597659455502) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 96766553849992) (lf 1135019267223158860) (lf 96766553849992) (lf 96766553849992)) (node (lf 532535) (lf 7084369478396991160372) (lf 532535) (lf 532535)) (node (lf 1843423) (lf 1044926383417786406) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 7527091324072197799966) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 900825484228100160) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 140754334449752) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 1062940778772955174) (lf 3375445) (lf 3375445))) (node (node (lf 97318121808009) (lf 918834390816620598) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772246155) (lf 792718755695558664) (lf 15772246155) (lf 15772246155)) (node (lf 7449976881) (lf 1044909887320621064) (lf 7449976881) (lf 7449976881)) (node (lf 783715955963707422) (lf 1153055659521900632) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 900812293645844612) (lf 963869287243235380) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 864788446912544936) (lf 8265105209906579554348) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709622509769) (lf 140754333892628) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 6493929535256949604372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704425477) (lf 1135030259721961539) (lf 5704425477) (lf 5704425477)) (node (lf 1564843) (lf 7896107282434980642868) (lf 1564843) (lf 1564843)) (node (lf 17248821469) (lf 1130522265537675312) (lf 17248821469) (lf 17248821469)) (node (lf 3522845) (lf 8707836062781040951318) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 8265042151815214858270) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 9371909865326282195008) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257833) (lf 1099009161364930670) (lf 15638257833) (lf 15638257833)) (node (lf 3375457) (lf 140749300170800) (lf 3375457) (lf 3375457))) (node (node (lf 15772016811) (lf 1008916278968844360) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 1130538755527983112) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056519836713138) (lf 5534689831825006821388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144001175226966046))))) (node (node (node (node (node (lf 548869) (lf 100066833752118) (lf 548869) (lf 548869)) (node (lf 59926403964965) (lf 1008918477992099916) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 698140415009931276) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724936101521842143284) (lf 6125057699778824273932) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11476787339) (lf 1135006073083625524) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 9372080991117006307372) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 792718756635082774) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 1153003977911222292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 98966046916740) (lf 783718704742776862) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056371) (lf 7896125296833490157620) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 1071953478740197424) (lf 827459) (lf 827459)) (node (lf 3522847) (lf 9003083047152732979222) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 8265060166213724373022) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 7896125307828606435400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1049465172316979368) (lf 140754334679156) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3514795) (lf 1153040263674527792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 810742501865848876) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 783720898799976492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513262256791060552) (lf 1098963530625744908) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114783959) (lf 1153029266142167052) (lf 17114783959) (lf 17114783959))) (node (node (lf 1171471) (lf 900825489529700416) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9297978763947629002798) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1130538756467507222) (lf 1728715) (lf 1728715)) (node (lf 17249067261) (lf 7969876226739257507860) (lf 17249067261) (lf 17249067261))) (node (node (lf 118208171532423) (lf 7527046288075924013086) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 864791189650931766) (lf 12953559221) (lf 12953559221)) (node (lf 1089999768121016482) (lf 1130534361507938372) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3359023) (lf 8707745998485074772004) (lf 3359023) (lf 3359023))) (node (node (lf 8412526040113757855906) (lf 900814494748966956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129670) (lf 8265105227498765598796) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792233005) (lf 6493929528659879837704) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309941) (lf 8560262135479863541828) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221666949) (lf 1144008874291871788) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 7527091331768779194412) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 7231862345302922264590) (lf 17249001705) (lf 17249001705))) (node (node (lf 11745222791) (lf 918844280247222339) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 8265060175009817395246) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 6125057705276382412822) (lf 3293443) (lf 3293443))) (node (node (lf 5972860937) (lf 6715425577628246376478) (lf 5972860937) (lf 5972860937)) (node (lf 8523341871) (lf 963870381587464246) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 17181139024) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 1153052357497307172) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 819754099502661684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270217) (lf 129752774959212) (lf 14564270217) (lf 14564270217)) (node (lf 8523735087) (lf 7231916385199915925512) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 1108013059601662032) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1171591) (lf 1144009971319816227) (lf 1171591) (lf 1171591)) (node (lf 1369129474381430828) (lf 9298059827641410191404) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9076798002144061571222) (lf 972858891627593748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 972855590743834638) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 123156241842260) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 9297978767246163886132) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 1130534359494672422) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 882787995705966614) (lf 3162383) (lf 3162383))) (node (node (lf 10551960982613777367054) (lf 9371765731446508404766) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744817) (lf 918839882737614912) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908967) (lf 1130537662458789992) (lf 1908967) (lf 1908967)) (node (lf 3408215) (lf 1153051258119880742) (lf 3408215) (lf 3408215))) (node (node (lf 1044931881915957412) (lf 1144014372185554998) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 137997836746760) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315726385) (lf 8707836055084459556872) (lf 7315726385) (lf 7315726385)) (node (lf 864777994370547742) (lf 9076870070726705397868) (lf 864777994370547742) (lf 864777994370547742))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161460944931) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 138549740404820) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 792718755963994124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549861) (lf 7969732107153134878732) (lf 16980549861) (lf 16980549861))) (node (node (lf 5167489035) (lf 864791194952532022) (lf 5167489035) (lf 5167489035)) (node (lf 1482805) (lf 7527082325669036064814) (lf 1482805) (lf 1482805)) (node (lf 778315) (lf 85222218137622) (lf 778315) (lf 778315)) (node (lf 14093884496544902529086) (lf 7969732111551181389844) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080563219) (lf 900812295054622750) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150015983770) (lf 963869282075836468) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 548899) (lf 1130538758212337712) (lf 548899) (lf 548899)) (node (lf 3260709) (lf 7969741127546529169444) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927598900822020) (lf 1008893184392724510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125358017413317) (lf 1135017065582329928) (lf 125358017413317) (lf 125358017413317)) (node (lf 15906726059) (lf 1152998479547695112) (lf 15906726059) (lf 15906726059)) (node (lf 3342691) (lf 8781713125362212110384) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630618117) (lf 864785690951942188) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 9371729710346070769708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 747682759824424974) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 140746884251660) (lf 16577650871) (lf 16577650871))) (node (node (lf 1215997189164187654) (lf 918839882200670272) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1098977826827436180) (lf 864786791604420654) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1663131) (lf 792723704772952100) (lf 1663131) (lf 1663131)) (node (lf 17249067201) (lf 1153029266679037972) (lf 17249067201) (lf 17249067201))) (node (node (lf 963857191810515078) (lf 9297933719155262193694) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 9371810780636921724982) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 140750642700356) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 1071946878650286116) (lf 3178809) (lf 3178809))) (node (node (lf 1368103) (lf 1008900885806055468) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9371954907919625748556) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 8559964864919107715080) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277175) (lf 9076843027138708570180) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1006706695) (lf 864786796906020910) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 9297978762848117375020) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 698140415546802196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985305) (lf 1153011674090078222) (lf 17248985305) (lf 17248985305))) (node (node (lf 1171593) (lf 1135017068199903304) (lf 1171593) (lf 1171593)) (node (lf 1107989974220161190) (lf 1008901980485746734) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 1130500274633703462) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 8560027923010472411158) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 810734799982854174) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 8265105215404137693238) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 1062968269717995608) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 9076590809066900946982) (lf 3293509) (lf 3293509))) (node (node (lf 8486322024707295297670) (lf 98967321477172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 698139315229851656) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 7969876220142187741192) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 140753326932048) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122313) (lf 864790095440904244) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 8265060173910305767468) (lf 106114751783081) (lf 106114751783081)) (node (lf 5973401685) (lf 1062934734143586324) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 8560262105793049591822) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 139646433132579) (lf 1220629) (lf 1220629)) (node (lf 11585104751533025017898) (lf 864790090139303988) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12986944728738600517712) (lf 140748629696550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 8781532967083465801750) (lf 3293455) (lf 3293455))) (node (node (lf 1581215) (lf 7896071241543333707806) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9371864829330008408128) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 1071986464089030764) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 8560172052492199690288) (lf 3359067) (lf 3359067))) (node (node (lf 1044931881915941000) (lf 963875884648546368) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59929625468997) (lf 1130531058946473992) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657385143260282928) (lf 9076842994153359736840) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 963859941058854942) (lf 1153056760375722092) (lf 963859941058854942) (lf 963859941058854942))))) (node (node (node (node (lf 1204359) (lf 123156577386531) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 1135030262674980960) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958111) (lf 85221547048972) (lf 1958111) (lf 1958111)) (node (lf 1135041812513980596) (lf 1153012773467504652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887797121270128132100) (lf 100061195821110) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557072917) (lf 9297969756748374245422) (lf 3557072917) (lf 3557072917)) (node (lf 1810643) (lf 1130522263792844822) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 7231916391796985692180) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3691175943) (lf 1008898686111711262) (lf 3691175943) (lf 3691175943)) (node (lf 532541) (lf 8265105214304626065460) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 138001863278660) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 792723699739787300) (lf 3211559) (lf 3211559))) (node (node (lf 125905692598437) (lf 9298122870339612098590) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358017388676) (lf 9371909869724328706120) (lf 125358017388676) (lf 125358017388676)) (node (lf 1941613) (lf 6493920521460625080328) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 9003083061446384140336) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 918828887084392492) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 7527082324569524437036) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158341) (lf 882790748645785614) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323415) (lf 9076861010750892507148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745222795) (lf 1008911876090232867) (lf 11745222795) (lf 11745222795)) (node (lf 3691405335) (lf 9371810776238875213870) (lf 3691405335) (lf 3691405335)) (node (lf 6510321741) (lf 972867689868099620) (lf 6510321741) (lf 6510321741)) (node (lf 141304224555201) (lf 140747421122580) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7896026205551422750854) (lf 7084333437505344225310) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 127553751547984) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 8560262117887677497380) (lf 3506491) (lf 3506491))) (node (node (lf 10847144912192639614982) (lf 819750800967778350) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333810761) (lf 1135030259721961556) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135037413930598604) (lf 738665111048454152) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3219847) (lf 1153051260133146692) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 918829992434565166) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 864785692092792876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14967054551) (lf 747682760227078164) (lf 14967054551) (lf 14967054551)) (node (lf 140753999134952) (lf 792711605111881742) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11879424137) (lf 963882476215304259) (lf 11879424137) (lf 11879424137)) (node (lf 9076653868811560468630) (lf 9298167915131978907694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 137999850012710) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 7231871356900223533078) (lf 3383707) (lf 3383707))) (node (node (lf 156136825323532) (lf 9371756724247253647390) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114325175) (lf 9371954895824997842998) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 1130537661385048152) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 8707745999584586399782) (lf 3490125) (lf 3490125))) (node (node (lf 97318121824393) (lf 1144013272673927220) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980235) (lf 1130493675550572552) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 9076680864566774104072) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 92369916772382) (lf 9076861052532334362712) (lf 92369916772382) (lf 92369916772382)))) (node (node (node (lf 11342520453) (lf 98966985932852) (lf 11342520453) (lf 11342520453)) (node (lf 11879686313) (lf 1008900880974118956) (lf 11879686313) (lf 11879686313)) (node (lf 6510288981) (lf 1098963531162615828) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675216444) (lf 1153051256509267982) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 434197) (lf 1135024762163740739) (lf 434197) (lf 434197)) (node (lf 1548443) (lf 9371810779537410097204) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 96767425773616) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440925) (lf 1062931982679932950) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 7527172388865490616350) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 1144019866924777536) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 1108015261108060268) (lf 1908841) (lf 1908841)) (node (lf 3490139) (lf 1062946276331094064) (lf 3490139) (lf 3490139))) (node (node (lf 11611234443) (lf 918844286421270600) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1130534357481406472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577880275) (lf 1153051256106614792) (lf 16577880275) (lf 16577880275)) (lf 1134996726899245086)))) (node (node (node (node (lf 729663413244969092) (lf 139649252352126) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 130304007577765) (lf 6715398563727063498796) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1130531059214909452) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 882782498147827724) (lf 17114783987) (lf 17114783987))) (node (node (lf 13758472325) (lf 1135007172595253302) (lf 13758472325) (lf 13758472325)) (node (lf 99517816152213) (lf 7527091332868290822190) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1130533258909286422) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 8781442893991406600212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100615985488019) (lf 6641602572536254922782) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 9371954894725486215220) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1130531062973005892) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 8781442902787499622436) (lf 3326247) (lf 3326247))) (node (node (lf 99517413499013) (lf 9372080983420424912926) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909065) (lf 963882476215369804) (lf 15503909065) (lf 15503909065)) (node (lf 8389501005) (lf 8559955857719852957704) (lf 8389501005) (lf 8389501005)) (node (lf 3482023) (lf 1044942872669454404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1008900885470511148) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 9297969755648862617644) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 6124994650483552600078) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745353871) (lf 1135012667535679552) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 9298059828740921819182) (lf 65424633258023) (lf 65424633258023)) (node (lf 761941) (lf 1062939682415673380) (lf 761941) (lf 761941)) (node (lf 3187075) (lf 1153049057888632852) (lf 3187075) (lf 3187075))) (node (node (lf 188425) (lf 7895990176750040891422) (lf 188425) (lf 188425)) (node (lf 4228309039) (lf 7896125297933001785398) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 130852286480464) (lf 15906709733) (lf 15906709733)) (node (lf 3408193) (lf 8781695104366632828964) (lf 3408193) (lf 3408193))) (node (node (lf 127005338443943) (lf 963865989043896366) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 9371954913417183887446) (lf 14564270277) (lf 14564270277)) (node (lf 9298226494919463764140) (lf 7231871349203642138632) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3441021) (lf 1108004263508508752) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11208302727) (lf 963865983540813870) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 9371810775139363586092) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577650899) (lf 882790749048438804) (lf 16577650899) (lf 16577650899)) (node (lf 140753864818904) (lf 7969876223440722624526) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1204243) (lf 1135019264605519939) (lf 1204243) (lf 1204243)) (node (lf 532533) (lf 7379517383576880857140) (lf 532533) (lf 532533)) (node (lf 17114603743) (lf 1130531060959739942) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 8707655918795945803798) (lf 3326217) (lf 3326217))) (node (node (lf 1288063580368977934) (lf 819741999237611550) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 9371810785588483047582) (lf 7896107289032050409536) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 140748629082150) (lf 3391829) (lf 3391829))) (node (node (lf 128104984289445) (lf 100066833104950) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 1130500272620437512) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 1062924286098538504) (lf 7449944145) (lf 7449944145)) (node (lf 810737553727979550) (lf 8781713156148537688168) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 1138699) (lf 963869282075697204) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 9298122878036193493036) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 738675561106538518) (lf 15101272279) (lf 15101272279)) (node (lf 141304224653501) (lf 7231799298206673846292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5704687637) (lf 1144037459110920259) (lf 5704687637) (lf 5704687637)) (node (lf 1564827) (lf 8265042163909842763828) (lf 1564827) (lf 1564827)) (node (lf 17248821465) (lf 1044931880975925296) (lf 17248821465) (lf 17248821465)) (node (lf 3359007) (lf 1153040261929697302) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 9298059819944828796958) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 9298167925027583557696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108608430249) (lf 1130537662861443182) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408225) (lf 8560262124484747264048) (lf 3408225) (lf 3408225))) (node (node (lf 15771984011) (lf 1135017068535447624) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 140747891343368) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157)) (lf 94569274638371))))) (node (node (node (node (node (lf 90119) (lf 105564391891008) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 1135019267558703180) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 738675560435449868) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549875) (lf 6493992581253686394892) (lf 16980549875) (lf 16980549875))) (node (node (lf 7453250302387237781643) (lf 1135006070465912884) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 6715425586424339398702) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 1130500273559961622) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 6493992585651732906004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 98966046916740) (lf 810740302507048990) (lf 98966046916740) (lf 98966046916740)) (node (lf 1400987) (lf 8265060178308352278580) (lf 1400987) (lf 1400987)) (node (lf 843843) (lf 1130534360165761072) (lf 843843) (lf 843843)) (node (lf 3178789) (lf 6494001601647080685604) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 9298077834343338311710) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9298077857433082495048) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 140754334695542) (lf 7449976939) (lf 7449976939)) (node (lf 3539297) (lf 8707908134668730171440) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630585349) (lf 810742495423397932) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 7895990184446622285868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 140754333827084) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 972854491232206860) (lf 17114783927) (lf 17114783927))) (node (node (lf 25840603750411) (lf 900825483422752832) (lf 25840603750411) (lf 25840603750411)) (node (lf 846776247694688404) (lf 9371765740242601426990) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056403) (lf 140754333909014) (lf 2056403) (lf 2056403)) (node (lf 141304359002337) (lf 8560172037099036901396) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118209782210711) (lf 774706002963824670) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 7896071254737473241142) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130537660042870852) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 1153029267752779812) (lf 3408175) (lf 3408175))) (node (node (lf 8412490009117514285188) (lf 918828893258481708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9298122895628379537484) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 7231799291609604079624) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342709) (lf 8707836088069808390212) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13221798021) (lf 1144008871808360492) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 819749695819005996) (lf 131404458762415) (lf 131404458762415)) (node (lf 65426915254295) (lf 1130534357884059662) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249001689) (lf 738668409583337486) (lf 17249001689) (lf 17249001689))) (node (node (lf 11745353871) (lf 109962102210632) (lf 11745353871) (lf 11745353871)) (node (lf 105015642742935) (lf 9298077843139431333934) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 140748495478820) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 6493992586751244533782) (lf 3318163) (lf 3318163))) (node (node (lf 729109) (lf 7084360459103108497438) (lf 729109) (lf 729109)) (node (lf 8523341855) (lf 1008906378532257846) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 17181925456) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 792724799251415078) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707362447522) (lf 864790095776448564) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012041) (lf 698134917183275016) (lf 15638012041) (lf 15638012041)) (node (lf 17114718443) (lf 792708306576998408) (lf 17114718443) (lf 17114718443)) (node (lf 3383707) (lf 140753058463824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 1144009973803499566) (lf 11208417415) (lf 11208417415)) (node (lf 97318524526761) (lf 9371846803936382615596) (lf 97318524526761) (lf 97318524526761)) (node (lf 1777753) (lf 1130522263658627092) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1044913185855504398) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 123151745450051) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 9371765743541136310324) (lf 516139) (lf 516139)) (node (lf 1826975) (lf 1098969578946330662) (lf 1826975) (lf 1826975)) (node (lf 3211535) (lf 7969876227838769135638) (lf 3211535) (lf 3211535))) (node (node (lf 10671546511) (lf 7379562407478526738462) (lf 10671546511) (lf 10671546511)) (node (lf 17248559295) (lf 7896125303430559924288) (lf 17248559295) (lf 17248559295)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 1153052357631524902) (lf 3424599) (lf 3424599))) (node (node (lf 8560081976655523119240) (lf 900825489865244736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 972862740790706184) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315529777) (lf 9076770936559321677832) (lf 7315529777) (lf 7315529777)) (node (lf 900806791725080606) (lf 1153052362329145452) (lf 900806791725080606) (lf 900806791725080606))))) (node (node (node (node (lf 1106053) (lf 112161461657676) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1008923975550238806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097415308) (lf 1130500272888872972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980549813) (lf 8560027917512914272268) (lf 16980549813) (lf 16980549813))) (node (node (lf 3020005381) (lf 900819991971561526) (lf 3020005381) (lf 3020005381)) (node (lf 3557187621) (lf 810743596075876398) (lf 3557187621) (lf 3557187621)) (node (lf 680011) (lf 137998776270870) (lf 680011) (lf 680011)) (node (lf 14093884496544902398014) (lf 8707601874500905631764) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691175955) (lf 918826693564137502) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 1008905279020630068) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 140749300785200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044026257412) (lf 1134993975838146590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112163609419908) (lf 1144024264971288648) (lf 112163609419908) (lf 112163609419908)) (node (lf 16040943819) (lf 7231763262812585050120) (lf 16040943819) (lf 16040943819)) (node (lf 3178857) (lf 9003074054247129382960) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483200005) (lf 900814494413422636) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 6715425585324827770924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16309182611) (lf 1130494775464869902) (lf 16309182611) (lf 16309182611)) (node (lf 140204310421719) (lf 8560262104693537964044) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1215997190170861578) (lf 105564055699520) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9002857884217955877012) (lf 7896071250339426730030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1130500274499485732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 972858889278717972) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 963870386419851410) (lf 9371720695450234617886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 7527172402059630149686) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 140754334285892) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 1098968476817162276) (lf 3359035) (lf 3359035))) (node (node (lf 10846928735012479320070) (lf 1135001675372658732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 9372081008709192351820) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590573) (lf 8707538817509052563464) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342711) (lf 1153049061109858372) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1543577607) (lf 900815587817930787) (lf 1543577607) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 9371765739143089799212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104422856315822102) (lf 1130485979774369812) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16443580633) (lf 747675608838094862) (lf 16443580633) (lf 16443580633))) (node (node (lf 11879440521) (lf 1135017065582231619) (lf 11879440521) (lf 11879440521)) (node (lf 1107989974220161174) (lf 1135002771931168814) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523620447) (lf 882796796832153638) (lf 8523620447) (lf 8523620447)) (node (lf 3482023) (lf 8781388851895389683734) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 7896017198347805163550) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 9298122883533751631926) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 1130533263338471512) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 1153018272770555942) (lf 3342661) (lf 3342661))) (node (node (lf 97318121824421) (lf 963869287578779700) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874296242312) (lf 698140414741495816) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203773452463) (lf 8560172030501967134728) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506559) (lf 140753863868496) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1188989884648439812) (lf 864790088998453300) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702697) (lf 9298077842039919706156) (lf 11879702697) (lf 11879702697)) (node (lf 6510288983) (lf 1130533258775068692) (lf 6510288983) (lf 6510288983)) (node (lf 68727329366077) (lf 8707836058382994440206) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 172051) (lf 139646433132611) (lf 172051) (lf 172051)) (node (lf 1564861) (lf 7896071253637961613364) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 140754334040102) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424537) (lf 1153029266813255702) (lf 3424537) (lf 3424537))) (node (node (lf 1843359) (lf 8265006123018195828766) (lf 1843359) (lf 1843359)) (node (lf 17248559281) (lf 963875879145603136) (lf 17248559281) (lf 17248559281)) (node (lf 2023655) (lf 1130534364192292972) (lf 2023655) (lf 2023655)) (node (lf 3391835) (lf 8707746005082144538672) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 1008911880922333248) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 1153049057083326472) (lf 7986913395) (lf 7986913395)) (lf 963857187447791646)))) (node (node (node (node (lf 1335431) (lf 123156577935456) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 1144037461929738336) (lf 130303739125925) (lf 130303739125925)) (node (lf 1826959) (lf 137998105182220) (lf 1826959) (lf 1826959)) (node (lf 2023543) (lf 792710505600253964) (lf 2023543) (lf 2023543))) (node (node (lf 11610988683) (lf 1008906378532012067) (lf 11610988683) (lf 11610988683)) (node (lf 7852171301) (lf 9371756733043346669614) (lf 7852171301) (lf 7852171301)) (node (lf 1810635) (lf 1044920335768289302) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 792714903646765076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5838921751) (lf 1134999475678314526) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 9298122882434240004148) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 972885282054144068) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943))) (node (node (lf 99517145063557) (lf 9371909846634584522782) (lf 99517145063557) (lf 99517145063557)) (node (lf 1761481) (lf 9298167929425630068808) (lf 1761481) (lf 1761481)) (node (lf 68726792478797) (lf 7231790284410349322248) (lf 68726792478797) (lf 68726792478797)) (node (lf 3285391) (lf 1153052358302613552) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 94568939421740) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 810742496564248620) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610181) (lf 1130511268139532302) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323383) (lf 1153051256375050252) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171595) (lf 1008911880586788928) (lf 1171595) (lf 1171595)) (node (lf 3691307031) (lf 7527172397661583638574) (lf 3691307031) (lf 3691307031)) (node (lf 8389402717) (lf 1130522264732368932) (lf 8389402717) (lf 8389402717)) (node (lf 17248821441) (lf 8560262109091584475156) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675913) (lf 7379481342685233922078) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 9298059833138968330294) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 138004279394384) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 8707836070477622345764) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952352403462) (lf 864786797241565230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 1144037459110920276) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930598572) (lf 7969732104954111623176) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3375485) (lf 1044953867785797712) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617434119) (lf 918829986596020270) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 7896071249239915102252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16577667287) (lf 1130494775867523092) (lf 16577667287) (lf 16577667287)) (node (lf 140753999134936) (lf 7969786151448175050766) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1450125) (lf 1008918477656555596) (lf 1450125) (lf 1450125)) (node (lf 4362526773) (lf 9371954891426951331886) (lf 4362526773) (lf 4362526773)) (node (lf 8523603999) (lf 972868789379727398) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 747680006884605974) (lf 3178761) (lf 3178761))) (node (node (lf 156136825651220) (lf 7084369466302363254814) (lf 156136825651220) (lf 156136825651220)) (node (lf 12819226783) (lf 9372080996614564446262) (lf 12819226783) (lf 12819226783)) (node (lf 7986815079) (lf 1130538760896692312) (lf 7986815079) (lf 7986815079)) (node (lf 3211601) (lf 1153029267886997542) (lf 3211601) (lf 3211601))) (node (node (lf 128104984289447) (lf 864791195288076342) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925323) (lf 747682759421771784) (lf 1925323) (lf 1925323)) (node (lf 7449976937) (lf 1153029265873731592) (lf 7449976937) (lf 7449976937)) (node (lf 92369580482590) (lf 1153051261475323992) (lf 92369580482590) (lf 92369580482590)))) (node (node (node (lf 13490004101) (lf 98961684193332) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 1135001672419541036) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 1130537656821645332) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050138345532) (lf 1153052356020912142) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 696341) (lf 1144031961552699459) (lf 696341) (lf 696341)) (node (lf 2056381) (lf 7527172400960118521908) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 138000521101360) (lf 17248821471) (lf 17248821471)) (node (lf 3473693) (lf 140747555340310) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 900806792530427934) (lf 303139) (lf 303139)) (node (lf 680003) (lf 8265105220901695832128) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 1108015258960576620) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 1071953475720052784) (lf 3539291) (lf 3539291))) (node (node (lf 15772000427) (lf 109962437754952) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130537656016338952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880243) (lf 1153055654153191432) (lf 16577880243) (lf 16577880243)) (lf 1134993975838007326)))) (node (node (node (node (lf 1089541) (lf 139649252048963) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 7084333445201925619756) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448841) (lf 1062934733606715404) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 7969876222341210996748) (lf 16577880279) (lf 16577880279))) (node (node (lf 13758734477) (lf 1135007169977540662) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 819750795330633774) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 1071941933532561430) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 9002803822876323872788) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118208171532435) (lf 6715389548831227346974) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 9372080995515052818484) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 1062957274601717828) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 1153018272636338212) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 783720904437121068) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 1008918473160163404) (lf 1892567) (lf 1892567)) (node (lf 8389500973) (lf 8707529810309797806088) (lf 8389500973) (lf 8389500973)) (node (lf 3178869) (lf 1062957271447371844) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11074117765) (lf 1008900880973979692) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 9371756731943835041836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762089264516544363790356) (lf 1130531059349127182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001717) (lf 6493929531958414721038) (lf 17249001717) (lf 17249001717))) (node (node (lf 1302671) (lf 1144019866924613667) (lf 1302671) (lf 1302671)) (node (lf 65424633258007) (lf 9371846805035894243374) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369933) (lf 1130533259848810532) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9003074038853966594068) (lf 3195139) (lf 3195139))) (node (node (lf 5972877321) (lf 8264925058224903012382) (lf 5972877321) (lf 5972877321)) (node (lf 4228309023) (lf 8265060179407863906358) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 138004682096720) (lf 16443580645) (lf 16443580645)) (node (lf 3473729) (lf 1153049058962374692) (lf 3473729) (lf 3473729))) (node (node (lf 127005875314855) (lf 1008901985317683246) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 9372081014206750490710) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413527748780) (lf 747672310303211528) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3473789) (lf 140751984590928) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122439) (lf 1008901984982138926) (lf 1122439) (lf 1122439)) (node (lf 3288719405) (lf 7527172396562072010796) (lf 3288719405) (lf 3288719405)) (node (lf 14430134423) (lf 1130511268542185492) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 8560172033800502018062) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 1144026466477916236) (lf 1543675923) (lf 1543675923)) (node (lf 171528109342772) (lf 7527091336166825705524) (lf 171528109342772) (lf 171528109342772)) (node (lf 1827031) (lf 1062940781927301158) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 8781442895090918227990) (lf 3178765) (lf 3178765))) (node (node (lf 1288081172555022350) (lf 7896026205547059920926) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1130533264412213352) (lf 7986798631) (lf 7986798631)) (node (lf 3424597) (lf 8560262118987189125158) (lf 3424597) (lf 3424597))) (node (node (lf 128104447385737) (lf 963870387090407478) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 882790748243132424) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944113) (lf 1107960283043332104) (lf 7449944113) (lf 7449944113)) (node (lf 810734798842003486) (lf 9076861061328427384936) (lf 810734798842003486) (lf 810734798842003486)))) (node (node (node (lf 1006739467) (lf 1008905279020367907) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 1130493676490096662) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 675621313334919188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 98966046916740) (lf 1144052854756982908) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 9298059832039456702516) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 1130531061630828592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 1153049058022850582) (lf 3408159) (lf 3408159))) (node (node (lf 1351843) (lf 9371846796239801221150) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 9371954901322555981888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 1130538762373087342) (lf 15638241481) (lf 15638241481)) (node (lf 3440993) (lf 8707836077074692112432) (lf 3440993) (lf 3440993))) (node (node (lf 8633859947400709554314) (lf 1144024267790205000) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 140754333794312) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329169461) (lf 666609716033650700) (lf 68727329169461) (lf 68727329169461)) (lf 94569275613228))))) (node (node (node (node (node (lf 548871) (lf 105564391104576) (lf 548871) (lf 548871)) (node (lf 59926672416805) (lf 117659019165780) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 1130493675819008012) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662517) (lf 7231862344203410636812) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 1144013272338382900) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 7084360467899201519662) (lf 16308953267) (lf 16308953267)) (node (lf 761931) (lf 882790749182656534) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087))) (node (node (lf 12080816260) (lf 819747501761806366) (lf 12080816260) (lf 12080816260)) (node (lf 2056363) (lf 9298077846437966217268) (lf 2056363) (lf 2056363)) (node (lf 876611) (lf 1130537658700693552) (lf 876611) (lf 876611)) (node (lf 3195173) (lf 7231871364596804927524) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 9371864810638310735902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 9371864833728054919240) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 5460866824533992112136) (lf 16040960235) (lf 16040960235)) (node (lf 3162467) (lf 8781695110963702595632) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 8264925065921484406828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1130485979371716622) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1044912086343876620) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961448981879698046982) (lf 918839882200645667) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1098981675319574692) (lf 7379562416274619760686) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667)) (node (lf 141304359002305) (lf 8781532965983954173972) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 118209782145159) (lf 7895981169550786134046) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 8265006136212335362102) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 972867685371740196) (lf 3457327) (lf 3457327))) (node (node (lf 8412526037914533249156) (lf 94569274966060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 9371909871923351961676) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639725) (lf 675614716265152520) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162487) (lf 1153040265016705092) (lf 3162487) (lf 3162487)))) (node (node (node (lf 7231862348606289805445) (lf 810743601377476654) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 7896026213243641315372) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856315822162) (lf 1130538755930636302) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577798361) (lf 8560027918612425900046) (lf 16577798361) (lf 16577798361))) (node (node (lf 1171597) (lf 109956800512067) (lf 1171597) (lf 1171597)) (node (lf 135801968320663) (lf 9371864819434403758126) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 140754334023716) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 738672807629848598) (lf 3350935) (lf 3350935))) (node (node (lf 729097) (lf 7379508364282998194206) (lf 729097) (lf 729097)) (node (lf 12953575607) (lf 1135007169977679926) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1044953871208480856) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 7969786164642314584102) (lf 3195205) (lf 3195205))) (node (node (lf 8486285992611741450374) (lf 900818892795478068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906181) (lf 698136016694919176) (lf 128107668906181) (lf 128107668906181)) (node (lf 140203773485231) (lf 7969786148149640167432) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408255) (lf 1071986461069115472) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1237127) (lf 1144009971319988270) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 918828887621337132) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 1044920335634071572) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 1062927584633421838) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 138549404860500) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 7379562419573154644020) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 1130537658029604902) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 8560172038198548529174) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 7527136360068471586846) (lf 12819095703) (lf 12819095703)) (node (lf 12953559217) (lf 8265060184905422045248) (lf 12953559217) (lf 12953559217)) (node (lf 16577847527) (lf 140753058881640) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 882802289357127728) (lf 3490135) (lf 3490135))) (node (node (lf 1044928033423917192) (lf 918839888374759488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1130522262853320712) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047094321) (lf 1153040260990173192) (lf 7047094321) (lf 7047094321)) (node (lf 918821190502998046) (lf 9076897092324469669996) (lf 918821190502998046) (lf 918821190502998046))))) (node (node (node (node (lf 1204357) (lf 11275624532) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 1135024765116842070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958091) (lf 882790748511567884) (lf 1958091) (lf 1958091)) (node (lf 16443547829) (lf 1153011673955860492) (lf 16443547829) (lf 16443547829))) (node (node (lf 5167489029) (lf 918834390481076278) (lf 5167489029) (lf 5167489029)) (node (lf 7852171315) (lf 7896017207143898185774) (lf 7852171315) (lf 7852171315)) (node (lf 12765696389844770111562) (lf 972862741730230294) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14093884496544365527102) (lf 7231871355800711905300) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3691241495) (lf 92369580621854) (lf 3691241495) (lf 3691241495)) (node (lf 4362575925) (lf 1135006070466052148) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 140754334122032) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 1153012775078117412) (lf 3326245) (lf 3326245))) (node (node (lf 99517413531813) (lf 1144001175227105310) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 8265105225299742343240) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040943787) (lf 7969633025762309292040) (lf 16040943787) (lf 16040943787)) (node (lf 3211625) (lf 9076861030542101807152) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630683653) (lf 900814488306475052) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 133055269986450) (lf 792718756098211854) (lf 133055269986450) (lf 133055269986450)) (node (lf 140204310421687) (lf 8707836057283482812428) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1215997190170861574) (lf 105558753960000) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098981675319459988) (lf 8265006131814288850990) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 882795697320525860) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 1044916484390387732) (lf 17249050849) (lf 17249050849))) (node (node (lf 963870385950048390) (lf 6641611579735509680158) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898681516) (lf 900819986669961270) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852630117) (lf 118757658394704) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 1107975676206120996) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912193109418018) (lf 1144008874627416108) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 1135024762163740756) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497500845) (lf 1153003977105915912) (lf 130307497500845) (lf 130307497500845)) (node (lf 3449251) (lf 9003074065242245660740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 900815593925050414) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 7379562415175108132908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384979) (lf 738675560972320788) (lf 14564384979) (lf 14564384979)) (node (lf 17248887001) (lf 1153012773601722382) (lf 17248887001) (lf 17248887001))) (node (node (lf 1450127) (lf 1144024264971190339) (lf 1450127) (lf 1450127)) (node (lf 1107986125593821334) (lf 1144009971320127534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 1130511269750145062) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 8264952079822667284510) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 9371909859828724056118) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 1071975468972752984) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375437) (lf 882796791798988838) (lf 3375437) (lf 3375437))) (node (node (lf 92919941079177) (lf 1008905283852566580) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679563) (lf 1130485978969063432) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023)) (node (lf 3539327) (lf 8707908156658962727000) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11342520455) (lf 900818892459933748) (lf 11342520455) (lf 11342520455)) (node (lf 12953460911) (lf 9371864818334892130348) (lf 12953460911) (lf 12953460911)) (node (lf 5973401673) (lf 1071941933398343700) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347548) (lf 1153040261392826382) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5704425491) (lf 1008923970718318659) (lf 5704425491) (lf 5704425491)) (node (lf 1548467) (lf 8265006135112823734324) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 882802294390292528) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375389) (lf 972859988790345750) (lf 3375389) (lf 3375389))) (node (node (lf 1843393) (lf 9298023791147809767454) (lf 1843393) (lf 1843393)) (node (lf 1153027620231151792) (lf 1008911876090396736) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 1099008061853302892) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 972874282441506864) (lf 3440987) (lf 3440987))) (node (node (lf 3154485291) (lf 1135012670488936512) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 9003074032256896827400) (lf 16577896691) (lf 16577896691)) (lf 1008895937332641822)))) (node (node (node (node (lf 1204363) (lf 123156577386563) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 1144052855092527228) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958031) (lf 972862741059141644) (lf 1958031) (lf 1958031)) (node (lf 69826975031351) (lf 7969786150348663422988) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758472331) (lf 1008906383028650038) (lf 13758472331) (lf 13758472331)) (node (lf 7852171285) (lf 7084369475098456277038) (lf 7852171285) (lf 7852171285)) (node (lf 2056413) (lf 1130531059885998102) (lf 2056413) (lf 2056413)) (node (lf 141304358756543) (lf 7969786154746709934100) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 30238650327059) (lf 1144006674933071902) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 9371909858729212428340) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130522266879852612) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 8560081973902582349860) (lf 3260711) (lf 3260711))) (node (node (lf 125906229469349) (lf 9298167906335885885470) (lf 125906229469349) (lf 125906229469349)) (node (lf 1892553) (lf 9371954905720602493000) (lf 1892553) (lf 1892553)) (node (lf 68726792478765) (lf 666607517010395144) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408241) (lf 1153056756349190192) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 963864884028997667) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 7896017206044386557996) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 85221681266702) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 7231790287708884205582) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222791) (lf 1008911876090257472) (lf 11745222791) (lf 11745222791)) (node (lf 7986405415) (lf 900815588623450158) (lf 7986405415) (lf 7986405415)) (node (lf 794717) (lf 1044925283906158628) (lf 794717) (lf 794717)) (node (lf 1157564759124213952) (lf 8707836061681529323540) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 188437) (lf 7527055295275178770462) (lf 188437) (lf 188437)) (node (lf 4362592287) (lf 9371846809433940754486) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 129752774836304) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 1153040262869221412) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 900815594260594734) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 1144052852273938516) (lf 57729796874249) (lf 57729796874249)) (node (lf 1067481769849749676) (lf 8707601867903835865096) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3391869) (lf 1062968266563715152) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9597689991) (lf 95668451049518) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 8265006130714777223212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384919) (lf 792718756500865044) (lf 14564384919) (lf 14564384919)) (node (lf 135256306680024) (lf 1153018271159943182) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1450121) (lf 1008918473160097859) (lf 1450121) (lf 1450121)) (node (lf 450613) (lf 9372080992216517935150) (lf 450613) (lf 450613)) (node (lf 15101321431) (lf 1130522264866586662) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 8781397859094644441110) (lf 3211529) (lf 3211529))) (node (node (lf 156136825651212) (lf 7379517371482252951582) (lf 156136825651212) (lf 156136825651212)) (node (lf 17114325167) (lf 7527172407557188288576) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 140751984877656) (lf 7047274535) (lf 7047274535)) (node (lf 3244369) (lf 972868784883367974) (lf 3244369) (lf 3244369))) (node (node (lf 128104447402121) (lf 900819992307105846) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 1130494775062216712) (lf 1663115) (lf 1663115)) (node (lf 7449976913) (lf 972852292208951304) (lf 7449976913) (lf 7449976913)) (node (lf 774708756708950046) (lf 1153052360986968152) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 13490266249) (lf 963869282075574307) (lf 13490266249) (lf 13490266249)) (node (lf 12953460905) (lf 1144008871808499756) (lf 12953460905) (lf 12953460905)) (node (lf 6510288969) (lf 1130538756333289492) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 6124994653782087483412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5704687637) (lf 1135030262339436640) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 900818887158333492) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 972874286937866288) (lf 15101305049) (lf 15101305049)) (node (lf 3490077) (lf 8560262110191096102934) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 7896107270340352737310) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 9298122889031309770816) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1130538762238869612) (lf 15638257865) (lf 15638257865)) (node (lf 3318163) (lf 1107982273275887664) (lf 3318163) (lf 3318163))) (node (node (lf 11745452171) (lf 963880282695057480) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1107970729612066824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16309182643) (lf 6051171644292049518604) (lf 16309182643) (lf 16309182643)) (lf 1144003926154002462)))) (node (node (node (node (lf 872488965) (lf 783720896249823267) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 7379481350381815316524) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223437) (lf 1130533258238197772) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 8560172032700990390284) (lf 16577880247) (lf 16577880247))) (node (node (lf 112711552835717) (lf 1144014371850010678) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 7896026214343152943150) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056415) (lf 1130534358420930582) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 1153018271562596372) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782145171) (lf 7084324430306089467934) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 7379562420672666271798) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 882795692287361060) (lf 3391789) (lf 3391789))) (node (node (lf 125906229436549) (lf 810742502201393196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761415) (lf 1135019264605585484) (lf 1761415) (lf 1761415)) (node (lf 7315497005) (lf 1153002877594271752) (lf 7315497005) (lf 7315497005)) (node (lf 3228021) (lf 1107993268392165444) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13221601413) (lf 1135001675037114412) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 7084369473998944649260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 8781325797102559870990) (lf 16577896681) (lf 16577896681))) (node (node (lf 1433743) (lf 1144019866924638272) (lf 1433743) (lf 1433743)) (node (lf 65424633159703) (lf 918829987132964910) (lf 65424633159703) (lf 65424633159703)) (node (lf 761933) (lf 1071946881670430756) (lf 761933) (lf 761933)) (node (lf 3219847) (lf 9076861015148939018260) (lf 3219847) (lf 3219847))) (node (node (lf 729111) (lf 9297942726354516951070) (lf 729111) (lf 729111)) (node (lf 8523341879) (lf 9298077847537477845046) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 138005084799056) (lf 15638241477) (lf 15638241477)) (node (lf 3506497) (lf 9076861023945032040484) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 1135002774884286510) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495625) (lf 9372081019704308629600) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 1062977062656868432) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134610055) (lf 1008901980485607470) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 7896107278036934131756) (lf 4362477615) (lf 4362477615)) (node (lf 14967038103) (lf 85222083919892) (lf 14967038103) (lf 14967038103)) (node (lf 1024123) (lf 8707745986390446866446) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 1144026463994478659) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 7896026217641687826484) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 1130533259983028262) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 9076590800270807924758) (lf 3195149) (lf 3195149))) (node (node (lf 1288081174635470870) (lf 8264961087021922041886) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047702576) (lf 9298059838636526469184) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 1071984265065775208) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 1153040263003439142) (lf 3539285) (lf 3539285))) (node (node (lf 128104984289417) (lf 1008906383364194358) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 1130511267736879112) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 140746615816200) (lf 7449747505) (lf 7449747505)) (node (lf 819744752982736926) (lf 1153051262549065832) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 9597722763) (lf 1008905283517022260) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 9298167914032467279916) (lf 12282405043) (lf 12282405043)) (node (lf 15101272265) (lf 747682760361295894) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345131196) (lf 7969669061156398088212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10000416900) (lf 1144052852273938499) (lf 10000416900) (lf 10000416900)) (node (lf 1466539) (lf 9371846808334429126708) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1062946279485440048) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 9076861016248450646038) (lf 3440927) (lf 3440927))) (node (node (lf 1368227) (lf 918821191039942686) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 9372081002112122585152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 140754334629998) (lf 15638241449) (lf 15638241449)) (node (lf 3473761) (lf 9002983982254581809200) (lf 3473761) (lf 3473761))) (node (node (lf 1417261) (lf 112161461010508) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 698136016963354636) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724936101522781667380) (lf 7969660049559096819724) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 95668787241006))))))
set_option maxRecDepth 524288 in
private def p35015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ae87e80aaa2d3075c78484431d8e015409f8f270c8e19347978f2d0e97157486985ed0c321d2c38d51678c560b3a8b2c079006a04dc744516380f200d40a28e88a2c30c94111515f85e209328aec2b90c31456e15a81b2a2a700fc8a95159879e1062869c17721a544ee15b82b522763cba87bc563078243da8abc51b0035455629d803f077a454e200838ea2a30ffc1fd84aca29f137425650838ac20f04841514d8c36148a8a5c1411d1205948715117a22e3ca28a4c3bd0b051d2e39b87ac839305fc0e446c58d8a1d2a8a3c79d228b1ec43d35117a22e193c79851358a7e44d28a1c0ab00fa0354704514182ee013c869c55d21a544fe2c385b6a27b14fc1c8513b88c23b1a89cc6f10df9431e0fc830a8e8f431c3a35137804a4462894c457225144d602183c7072144ce11881b0a26300ec856508184864202897c5ed0c3144b60068786a257019c894c13b1d8d449e0069125802603fa891c49d0805448628e85d2a23b4474036511f8a4e15d288ec0211d12037c00e80fea23708cc0d8511986e214d421a8380a22f051c79350bd877e42f288ac5ef0a92148a889c437070144462aa85ed0c32110c2228f2700d215c41d183a5077644341e18f1f0f2236cc3bb804d004a1b64036510f857e43c2886c3a5077615d42958f1ea217008c00f8e08a2131ddc36c510780b201e2882c56d05a301741d142cf859e0bdc16850b182ea42c2878c17721e1440e01b910180ba01e287fc0bd025943f638a90fb8f521b9a87cc51921ef115c1d150f5801e003409450f3801a04aa878c55700aa06ca157c6230c4a04b2155c2af05de0aaa821c0692085414e1ab9052a10b4214578831f145d421618a830f062228ea098c49709220d4c34e412d8262004c09645bd8c4a42120d0c17d007a06822dcc5bd0a2216e2877c20f21db1ef4390c79b0e4143ae0f7823ea1d315340d450e78b0e174a872c34f0591438e06f812aa1c3143c28885d2a1bf1514816418982ea00a41058188a1bb037c0814f759ee63dd42ea8f70839715bc0e543f786920fda86dc4c3072543663e7873585d61d0c39a50d78a9a0e4a86ac18103e6006a349c6930ba5434e15b81b28d2b00542914245848a1a542e950d18e161e863ca87a0a19f09fc18550cd808603fa865c17f0ad6148a864c7410da911460738451085d1c1e0368707218f1ecc36b50c58e821e32861c7b10da943060f8824c98eb0a4c63a50bf8f761d763d7875ca17b00e41c847b78a46199c2f984ac8d931edc364877b09d919be25a866e86ff0dc41bf50bb893212ac20250b9856e275a85bc175031119c632f86708cdf197c33745f18cce17c285ac3710a560ea41bf50b38dc21c222f8c5f1095942c6149852d005a062a857c52b075a15d2856c0df01fd42ae27383590d3d1ab635684eca153199426f86370d39429e19e810f02bd41ee19a907aa14b0c7c2d18674a14713bc356c35f0f021e0c39f46838cca0d3426d86ad0d3a159c19384c50d0642862c38106a13f136c84f43f783e2099c12943f387e6121c1fb4797897a166c3cb509f8cca1ab484ec34d0d3d426e22590998d961bfa84bc4ed0872055284ac4c70d05424e1ea866909c6171434f82f90b21041e33186810d0617bc2a185228203040400781068d7f010c1c646bd80161afc35e50918cca186c34e849b0bf1423e277868f211b1f0c3bc46ed8f5e1bb2845c3570d41422629f838aa10f14b40c4508586a61a6a841c455074542060bf856503aa071a83fc287061541f613f82caa0f70c541af50798086040a83bc0df025d1a8633286a0a0eb05f4022801a8f4715141fe838a8d8b1b143d14c43988a310c25650738a9a01141c750718eee1d2a837c7b30e0d41b6070830a8e1f0a8c08146c78d8e1c3a042c14f010941ae2619069879e101282ac4c1096e29fa37dd0550df5419e2df82528da71bec369877909dd41962a385b6a0c719940e5856b0ade1a82830c56f0391417e0bf81caa0bb0394094505b81be04a282cc1f104ca094a82bc0c504a541563e28778a07b40f427750538cca138c2e8869ea0a305fc2b881caa09f1aa435586a316f541363a486e18f521b82825c4c30809412635385b114ad411e3318682a08b1ecc3a350438ae20722820c7790ec31f143b0503f8de21dea38fc7b90e3d40f67ff877a8ecf1e0c3b346cb8d961d9281dc26b06dd40e63a587770e1940de1929020a06b160432c469b8cca1a6a819c007000214ac1bf90318aea40be3a387b30f1d40b62c385b4a05707c4127502983e216bc0c98224a04f1b3c3df4799810e164c81046cd8d9a1e62807c31d201d40963e187b4a04706040c1830aa04307c4114501f87a612b280ec663065a16c434250038cbe400a80dc73b0de31ee43785019831e405e1948222a02b109c2255013813e066c11550118b3a083a807c4c10b3a19d2806c27f201707c4194830aa01313040aa50079ffe1cea802c33506662a62801c4c10ce51e1e2a483908e831ec438846d18da21d0235dc6bb0f0e1432393c79b0e4d1c8e3e28722a003037c00d47978bd619d43cb8fff8f721eda7fec7391ff71f1437d4ff98f9a1c063c187008f871f143e14ff7810e08a27fac2ef05953fce19482249fe30d7c7f7c7c30f8a1ce2367c6cf0ded3fb625b831302a913ce267833702bd13c6279848309e1) (ReplayFast.packedGroup 6 0x4184703807d074646442a8905100a604ac09781590562035c054904921f608c438a81b49c07380c1f38f069c0f38341d48e06a12b3fec0af4f2b9c823c1478d8e0500a63caa845c0532185421e2ab81b0a0c715a41d150619c8e0ea472150519e1a0ea478350499e2e0ea4788502980a608c40d890fd015d3cee2f385df1e753fd67fa836ea03b0f9c85a45ef8cb617bc32c501185b22b82807c0591e5e01e2801c545071d3cc62bf86470c9a17e42914f2f80b2035c3dc919103c53cb67ff87429e5701f411d8f29815643f40d84f2784861f162b581c68f73158c1d147b3896e425a3cbc65f0f2d1ec635290488f57155c88947a9878e45fa3cdc04521ad1e560bf90628f130c7c80847838096430a3a5c2b70e951e060ba90868eef197c85246838d06427a33bc65f0ced06360ba818c830f05d40c3418b82ea062a1bdc37106f50df61b8837c87070dc41c141b582ee06d20d6c177035906c60bb81b0835f05dc0d7468b8cc21a2a348c6610d211a36330868c8d131984344477584ca40a23a1c65f201d19ce32f86728ceb197c33a468f8cc21a3a381c7430e051be63a186f88e631e0c39847738f061e023a9c7830ea51b0e3bb86c28dd71ddc37547518f361d42397c7b90e5d1b063dc86c08ed71f143b547718f2a1eaa3abc7a90ead1b7e3d986de8d731ec435c450d8f121432247c775091d1dbe3b7848e8edb1dc4247476b8ed6123a398c773091d1cbe3b6848e85d71cc417546c18e5e0baa005c6c100151ae635c800a8d871b0c0054f1f8a3a16d2789c06721f13c260be90e8831314cc0c44ec78cc64252744c665213903a60a680e88bf3199c2fc41fd830207f234cc6650d311a76332869c8d3f199434f41c782fe071a0e2c17f038906a60be81a8834f05f40d341a382fa068a0d2c17d0349070e0bf81c28b2319a42c846818cc61a0233fc6630cfd19f6331867c82d3052c0b446858cc61a12722c3212005382603290608f27138c84547378ada462238dc35321511c4633290aa8dd301a482846e7898e407216ec2ff05f20b2a0b2c79305ba059437483c30dcd1ba63c982dd0ae201641d184570dcf3c9c0a28e89006a42b2371d1790e8906ce2f6860082cb3ca43c986e7077e3c7c1e18f27074a3c242ab82dd0dc642bc744878d01be1ec43888f290aae05dc3c982dd00b20e54374812b036605940298e448dcf3c243c982dd00b23ca42b9871b220a0e8c79785691e561b9c7228737001e45d2058c0b100351c6e16e84611e5e115c79384431e523c242ab879300b215cc89d871b00a6391439b8039006a3c7c74487a7875a1b8a39bc079019a078a38dcf290f4e155c3c9911321a60eb438d8f1f0e6e45b43d6912f1e591b9e79480530476434c38a87a90dce17748a18f128f4f1e4c79485290a563cb48b68f1e8e57155c0bb90c503651ba63c983bf1e3e0f0c79383a5072a3ca42ab82b10f260b7402c812f01be1b8c74442dd8f263ca4763911d027e3c9c8b98f2f05723cc43c98ec7027e3c9c0688e09026e3a2406b8f130196391402891731e5e0ae403e87ab0f4e1e543d886e90e5602ac12f82dd045b0a2c0804227844e0bc41165193892a10628b6c5492179447676387931e12035c789911d1c8a3ca43c980550aae05dc8b6518d81ae078a888c07d0155443e2aa90c5221d3cc68888f30a2e70f0c22a9104a2e3161c2d951538a8a454a806c34f20191cce072812e8def1bdc17587830e65452e39b871aa2570f4c2045129879e102288ec0cb0f251b8e01790af205e1b8a889d0d3218b43142ba506182fe0b1c8304db3821602a23c9cdb31e521b641d88f1f07723c9c1d2879300860e44287912b1d8e443622b87ae8f2745cc6d9475b8f721d6a371c3710a56444a36cc6d91e4e051c6d946db8be212b4073842e8db336cc89486d887030dc41c046d99b661b64024804d00963b1c8a58e448db345c436c911d1b651b663718f131b663ca436d86d90e6e0124027804d00961e4c7848ec71c8a15c412083a303963cbc2aa910c8db31b8c7898f290db61b6439b87770f261c648b88067231a3cbc2aa90d3221a3c248c8c57107454636794856d231244342a985571e564634784518f82ee06ca8adc1770aae456a8c6c243039701940bf82c70395446e060801a8dc736cc0a386e2a21705dc88d46e39e4e36cc8948db3027605047638e8900ce438c0ac81651c8a012c8c683a3074a44c4704910b00fa01b437180a8a31b3ca42b485dd1e551ebe03383a28ecb123c3b287af0edd430e2ab91329e633cb43258f308dc7430c371508b8ba2422a8c5c4c323091e2e38d850d0e6e1e2a87bc06721ed105620a84aca313019c23083a2a30f010c1c8474b809e1d2a847c4cd211d46161e784aca307075c03c51818a6a10ec300517f807201e28bec6dd22f702ac8bcc7b10dc545de01a8078a2eb0594095516d846206c438a87a90dce02ac03e916ca2e70504744472d8f8a1cb417551719d8e44ae09d8db29e533ca402e912b1b6545be2bf8522a2db0344704516981aa08aa8b2c329055944ce0bb9132a2c7136427e513f8a7644fa88bc43b13953ca688b8db31e520f148b4916521ee458c793504382fe410a8b2d169078a459476351698ac60f141d181d703be3c24789913b22d21184797855d02ee03440658e091c8a01f41188053036a)) (q (ReplayFast.packedGroup 6 0xbaa3e2c4db0d3908b67f1841704591c3e21d8e06879701843e242398aae42ba116c70f079637c4738804b04723ec4012806d0dae41bc8de8d7500823cfc29c822c9aeb0f2c6f891bd027642b477f470f84723ec41e591b31be108e68de8d771ec20f2c6f88e71009635d438791c71fa644d47ee8ebf1e7e008c7e482378a5a008c2ab804b0dae1b5483787410f02062c3c19087231e09f418b823704723e3e396871d041d3afe8de8043238e3f4c2a691e08e1f3afc7ee91bd00861c3c3c38fe70a520f2c6f88e71003e012c1c8854d1e7e3e3c36b8fc99f9201b27c7c3cb1be2007c837822d845a062a387cd771ec20f2c6f88ebf1fba155c73883a523b61b543a0804b231e44243c88d771ec2155c8de8043056a3bfc2ba80df0a5a14a479f870f1fcd3afe8de853f0086473a010c021075e465a719c73906bd35de1e58df123620f2c6f88feb1f1e35dc79f802323123f74738804b234e1b5c837814702823f4c75f91351f6244c429c91a51c6535de1e58df123123f746bb8d7303a246b48d78041237545d62a6804522e9479e0e3900d03914796020854b0546069a8f1c03f071947861dd8390a3133fac8c451df8a920e4a8ecc52d23493fae7f18feb1fba420403291ada35a3bfa7f5ce71079637c47f58fc9079637c402591d91e7e4776011806ca3b33f8c121856b079637c40e681c700ca46c27f5cfe3048615ac7f58f3f039a47727f5c3cb1be2008c36b906f23923f9c8ec864b1fd5477603481c6a3b7007c025806ca3b3471c7e951d788ae0eec8c851d58a9a01141c851a1803e01b2229d10900d9113e229844f09593f261db8fc89fc73f8c8d08fdd0bb63f228e9c293030d47460218786a39f0ef41c8517f83a245fa20ac4110829442e2ad910aa3930a548e451a7879637c40368fc907560ed47d88fd3226a43dc8d351cd87b6472e29c837ea36b156c00f91b4a39314dc0c551a1a342471e1e581471be1471629c8e02a34346847e951c387a216428e0c5630b0546fe13f82cca37b3afc1e581411be146ee0a08ebea3730ad44eb51b78ab6013c8dac23b00da43240d851b387563f228d8c13b1dfd46be032917ea35b0f2c09d8df0a3570ef41c751a98ae2071a36ec6b90dba024a8d3ceff026e3afa852c053214946960148205216d468e01782930315447602a82b5231d1dbe3ae876e879744741e591a18c9e3faa8c4d1891f1d0f2e1e5911da23a3f72206c32920410f2e206805d07963cfc01b83c500f1467e04e8406881b035c7c783cb1e7e0774206519d80b601e2826c541034910368c48fdc87973f2482683cb081a3f7401c913c8797035c7c783cb0bce3f72826cfb1006214e47e980d71f1e032c0688e711f9238cc1d3820507ce01f4826519b806214e48cb919985261d34363818aa32b08148ca5197886e0e028cac539216e40e41c051898bce3f228bfc5650a8245d60e481c7034e40340d2516b8a9a069a8adc2f90451450e2a681a4a27713748ac512f859e0ad44ee511d9f9210362f380d71f1d101e203849508190df6017837ca0a315c405f81c69e77092c2b5905e8163037c05890e28f8b092c3e24e4786a20b322fac42d0bea03a2211c6050a4506d67238423078a06d2371c07d07ce1b8a79cc34706dd3c86276872f0ef53c162a28e0d88020e4a3abc5e70bb63c6a3aac27f05491d262b781c688473c14828904300b615c40e3834f036a0efc06b817f074a059403a80d10e9232e465b8f211e2e383401583e7221e3ce479d840f048e17242e8808500360a141858f3d06d619ec35b84e920d6108c2d987550a4a41141bf47499e0a06d41d281650bce0d3c1178f11195a32ac702807d1d960f9c3a2874922f21d5c05680ab0846056402884e90bb63b140b88f1d1e360b041b582470615444e0fc85228937126c2518418815f0c8c15340ad815e001405650fd8a2e16ca786c4e502d102062c7808103f93c167828e4782ca06d406b8e41078a179c7234f0581ae06d40b290fd1e0a0f142f38f0ca21f14c403e802b04124136049904d06fd43f60b281b501ae014c1d283c3078a0efc06890fd1c163ccc78a807d0aae3b3287ed0fd0bce08c40298f211c1a01f401583e701561b94822837f09fe3b3287ecf171e2238142ab8f171d9641143c790aea1f313a40b850e987ca42d21bec43706f9435e1e78402a18b0d4c18550c38de23fb2855c05522b542a63b586eea13f14ac887505180ee06d2824c52b0e5506d684f81b48dc702ac371837ca03b14a42ba4ecb80564072703c535070106d679781b492ef381c4bb810f1661381e08a811112ad06d670381b502ca0174831918d1d96412472489f70222242a824c9f7022a275a724c4e506a205a2703ce0702ca3cbc723805d20c6176c7244e07a13e381a005c00b0155381e0b281b500ba0e8c2a890630f723b2c02880d703c601e401c803320a2381c82490a580fa3b361188f289d973b2c2ed8ecca13f016c8c8509da2d606b284bc17f0035418627f837e801743ec005502983a6016c793500f8a8a44a2797c05d0f713cae27381689e0f0f4c0424ecf856a0adc7674e438d861c62701c3e706fd37de29d8582836b01643dc8165201e003c01c80331e5e06d402c83a32322418c2a8812b02b2139406b8419079e380c6fb8e4307ce27ca701cf2b13e640a470141b580b2) (ReplayFast.packedGroup 6 0x51c5ec5289a5164a245ec814719ed4a360a18c56a5134a24677928b19ee00d462b8437181633cc85d83e700e627fa944d28b2511495e008853b0602129c84bc5871e62160a299c64f0d010f1e15b89c2800b425c2998cff1816495c6779289008a32ac105803917b200740c487090e1a1b8488483c719f633cc1f483b70126001403643c7878e12ac24c840921114a2e3278d0ca513010c62b803925162f6292bc533181633fc84b925704164a24655528b828633da92bc533212e495c944c03700822f64943c14118ad495e2998c0b19fe0fb42989097003a495c5ec8cab07da14c40c4870d20e20dfc931c3ab19e5495e655801d006a315c079818d0e1a41c407a83828a6714cc84b928917da00dc179830504524a1c68e8c1d24ae00d46358d37093212ac20583e724c54a262999097250e347400e8c1d251232ec0209274a5133d8438690712512471469b5289875634da943c03900862fb493ac14118d5499e03e80928a670bcc1828229212e14cc93385e517c1499e93a84ab093200e42059287007200d462d820924ce498a943c499095600e4205803504120fb494185e518bd4a0e07a8a66a4c700d401b82f306020a949315275803a12ac24c8bc5007200dc01a840b181e495c6029283183249d4933864d1802303c60b843714cd49d66008c05181e0bcc1809274a5071e04386907121d2304a299d2830a654a160a08c60a50701ac940c41701b149fe0a18d2ea4fb0dfc93dc74700d949e62f28164a21f0fb48875277817e094a93acc23055a10ec14c8a34a4cb05046274533a12e49942ec8532a487133c92152718282317a934cc01026a300a299ccbf0a6630840c4870d20e249a401c804317e2050463752699842007469083ed06fe0e0c9348bf1006a03d46375269875634ea932d09705e60c1411484ab029a12640a790750082102c2ec8d21184231bc1f68209134a0654931c0f31465497e2b281c6a4bb11541665097a4de497417983050452053417d814f24be49949319097049d498e92b814d029e496493192691ad608cc84b8cdca4d34964934814d029e0fa469d8233212e3342931d259029a053c6108233212e302292bd26324ae3072931c205041232ea621cc43046a08c46704c438956128424c84a7185608cc621525f85e60c1411484ab093233fc92f8c0aa4bb0bcc18282290956126492e8cff181649bc92fc4091956082c93483e919e5497693782fb05e60c14114925f082e093492e814d029e49c4931801aa4e733341188c32a4e330245ff8c050462081c92c5263a4ba082417983050452497492f87fd0a2a12ac24c840924d2498c933526f829a053c935526da19201b2935c17d003549a60a6814f1062006a933d26707d20f94607526798260fb4688525d85e60c14114925f029a053c60e801b02fa145465d82050ffa49749318d1ca4cb12ac24c8408a4c712ac24c926108120e3a930c3bf077a079292ec2f3060a08a40be8cbb183a0814255849906ee102c92e8830a4bf05340a79096a4bb0f9c69b525b828e305a92cc14d029e208400d5257840e301292ac14118010576088815ca2eb15c40349174a4a702440ab525189c218ac09284628b1b19a42c684aca49f06040bf824ca49b12dc7f5524b823a048c00d5249854606a2923c1f704a5184630486110a45491626584cd16f11276251849d08c5490e0b092418df613b26f6c3ab075237b27d6cfa11baa0edc7d651f18cbe47c285fc4b90bfa19dc85f923f884e11ac21f52378622096c91b40b785e20bb40dc80b68353152c0d443dd891a0f7421e523d8ba2094291dc35704ab188c26f869c84a3095417c8250a473188c3c9523783de083a91ac1b7059d47c68f88674a46706dc918c2dd049d48be2a081a8a45b3fbc346522b8692093a0e2c56f038948a61939046a44f09740f7859f0122083a907c73723220b2a3ddd20f0f7548962e19223868a135434752218b3e2e1290fc3d7010948762a381a4a35b03ac8d651218a32448290dc4bd0ce93e3e0f78f8ea0cf028c83352198e5a1c7410641a38a8e068a90bc6250d3948560f7825d041d1dde25e8776a4271abc908c60d0d01483e3ae843ea41b0f5c05a8084a41706ac30a82cea41306fc872520786721a32902c5870a8616ca901c31b0bfa19ca3b3c767089547ee04c91faa40307c413480bf0ba20d5c12951ff831e0a928fec5c30d1d47ee04a801aa3f309cc0c781e0a3ef09fc15451f5880a47ce2a28390a3e31cc43df51efa00e19d28f6c32d0d5e47ae26286808ea71d4c1f751e98ad607128e7c7c30d1d471e0df80b7816e09328dec6f90ebd46ee1118547034d46ce19084c10b2619d28d8c18f054d46be1ce8522a35b17ec15451a780c2006a8cbc0bf07ed4626033905aa29316743a190ed0419421e1a183451269400e1a2868d20033fe40b04feb81e605527f3c2ff0449122e17c822487eb122c1fa4fe38c2e1a323b3c7670f991d4e3a987be9fbb088c0fa85b29fa7010c8014fc9821218541664fb1836e09327d7c54103453d8629c91a49e7f150479dc03703493cbe1e28f2e9dff14fc8a44ebf8a7a14fc7d74e718062472481c91189c0f017c8004df186fe0f6c0504d7789fe06c26bac0611e750bae29680230dae1b5483787410f02062c843831703de155c0279087231e09f419d823f0e4e))) (q (q (ReplayFast.packedGroup 6 0x53c6bc801aa0a344fc20c4d7980ea01cc4db4bff860a0bcc6a1822319aa058c0998005095605342508499029e10645ff801b0072101489f8c098bce30625ffc005094212ac0b18cd505f60c141268d43026630245ff823108320bcc11185150ffe01dc42790bd1af1400e35186809af312ac24c8405181e44fc1d48c189a87058c0a6814f1a85357e065816299ab058c0a6814f19aa350e0be8d29806e006a66accd11826058c099830505e60bec1118165040a032c1268c37046226740399258993b05340a787fd0035325614a899e991702fc06c453383c2160a1bec53b0b0e14cc2da4163a5360df40b18be91916053c0a6817f0036010c6338135192a475c0a18d46991704cc94d816317d20df468c814f029a05fc00d801d183234cc6458cb700824a92645c3ab2551058e0a7814d06fa05fc00d8005060a0bcc18084a70a76058c2c390cb18fe074411185b70b6a42ec1c391910c3a18142fc4c7f8a76161c86585710956126418084a720863bfc30f84050bf218142d94c23a352414412941639846058c63f864f18062f945f083a717b931fe611816317f634a41d58d429807300c68a83ab1a5d300e1d783b51a2110c60a5817082c7058c1be80d90b0241420b1c133182e1284255841906fa058c0e8905082c704cc25084ab0832028c0a5837d232212646118405029a0c1417982fb04464144601810921ee1cdc350925b025206dc63f82051242297453284bf0cc2421c26a816319160f8c37e919507ce1cbc2188d2e9917051c68a4c7f828e32ca601c4a10956106463f8c8b0276300a645c205251531fe051814b05f60c0449080bf0dd20b3431b861514ca13548014c23829e05341be817f003604cc255830505e612841809075077a010c1118419182e308c61082a524aa31fc102926498ff28c40798c5f828e3182610c571184202fc82f4c2382660df460b84a1095610640a7814d02fe006c0218c2318be49fc87b81351915308e0a7814d02fe006c02183b5017e1ba49428c2185f60c0484190f70599305e60b8be086fb4a041be8be10266305e2ef8bf086fb04cc6af8563000a14ec255830505e612641be8c09009e31fc64e84052546303c03686d70daa41143a0910b1842161c6bc85b70b660f041118c1702fa446429186051845327663f837d1812013c099814d029e41d4940929f184201b4864910a98ff0df46098d5f07560ed46078c17226a43dc934437d9abe158c1be926b193a33441da8cd5226a43dc629813518fd32761be8d5f0ac649ac94092a71a760ed46a7913521ee3272953c04f05e60c140a7814d20ea088c00f813305f616fc119910b049e1c4c83785df029e053483a8165040a061c92c80f30086317a935c3a5026600142558499080a35e493592a7009e442c389906f255a4abc1d58f6102c94abe2ef8d10a55b05340a7817d00360e9429d8583032216e429985df1a5e0ebc68852a799a20eac666526b9a760eac6904d79800a14ec182814d05e6053c2c385b70b063386111819124d50df60998d5f0ac6001429d84ab060a0bcc24c8301094e3384202837d0b0e16dc2d9822302fa148c30285f90c861a021bec01f029a053c953817d00360104956804f00da1b5c36a90450e82442c69d8d2118de0f9c387837d1af219346a752ada54e053c0a6817d00360104955cc53026a050c63f90f719a94a9e00f92a719a2333465392a99ec240e48e252a7803e013c03686d70daa41bc3a0910b197e3d846904ce18266357c182814d05e6053c83a83bd04464a04953804f19c14a9e9538ce199a2177c67052a7803e01b436a8741029e053483a910b197e08140f089a29abf4a6c0998d330bbe4a046af52a58282319a8cac01f23294a8e00f8025181d4a8685980928a670bcc24c8532a53f008c00f8c04a4930104924529da53a0ec41db8d10a53b2f841d48bdc993b31bc09a8c9ca5374a0409985e72533177469d52978bce0592945c13b18f54a268cc8135190d49862c390ca826704cc945926119f604cc605830505e64a2494b817d02fe088c6558cc903c600a42968557101215d43fe878f012241141bf83bf19dd4a5e9308cfb02664a2494b814d029e006a94bc039006e00d46778cab2336315a944c3b319e50bae2aa85748267498467d82eb02664a245ec83b719e54a2601c8cef075233ca8ccc14d0296115c0954133a4c233ec1759295003a302c0998039006e00d46778cab18ae33cc8cc8eca8267498467d82eb003a33dc6058bd902664a2403652958a5614b4677804519554a3e0cd8222a5131b5c8379045251233bc7658cf2a51301140218cab2162315a099c14d0296013c0268cc91906475c22b8133058e33bc6798d0907ce155481942eb85d633da5e0c14d01fd0bae0029261029e053400d85150a3e0bcc182817d04464a2417583a507210bae6798cfb0bb605f4655817f1992302c0148bc1251e2f64027806d01b2028c175528f82fa05fc1e481e310114a262558499251d49860a6814f2512498400d45338c9a14ca947c4050b6d49860be82f3060a088c28f817f2512001429d928f252a16dc93090baa52b05f417983050446147c29d85b7072242ea949c2b710d14a461e28582a51f302c0be82f3060a088c9449157000a1ff46fb8091101a0ef485d5157829a053c8ab474d87061d3436391a2a517) (ReplayFast.packedGroup 6 0x4cc18282fb0d26105c1264021801a04cc01d8021250d308606381328f0702fc12647818abe495a010c00d02660e0400284ab0942158c61080210782495c3c14021809e158c01e803b007e0074006800518061e040108c4f00da1c1c36b86d503fe41143a091cb22160f6c89f8c6e804300fc601804f007a0074002806d0dae1b548228741221630ec010837f1966353c1ed870703fe44fa61dc03d000a13fc29c81b1197e08bc349c0110a760bcc24c85870a46174c34985b3013e16d2610c141184130de29c91a298430e040068133186e001401d8c5f0ac6003425584a10782495c6108418986f0e04006813300764aaa3c1c0c708311e0662d8143251234521c0c06b000a32641c083a522a64a741c08c99000a0e948a98d19075634ca1c0c381186e33640278c9919f61e0468c8025000a053c62b800d00c61e0c61d806d196e1b5c36a8221208a1d04050913307b6418262bc381193205340a78c57196e05f401e801a98af326461b838119b2013c62b4c378702326461b8c6a98af1e0c61bc03b25491e0e3c08d190a7200940a7806d0e0e1b5c0ff90451be11e0600286d98a8a00fc7064381993201ac002814f07021e0400e80250046347405082210db11e063c0838118ae33440278cf3082e30dc936878298af0e0494c8cf28f033264635803b24e20e062f38c99195e1e0401f803d007632ac677929518ae031c617804b00da1b5c822906f1a760e023c0cc99195e1e046358d43000a1b5c82285e71a6d1e066358caf1932053c05081ff19ba1e0438691091a8701b4027804b018e30aa66ec005029e028411085e7195532be64c806b000a0074012802318d63c1466e8cae9a7703dc0c54d3787b6100467990b519dd33fe0a78cfe9a5307fc0504d1d8802344267fc01d004a008c6778cab080208840504cdd83d22f0a349ccd50d26041a66ac4a105f60c0425385f90cf21a7265dc52b06fd1a4e2c38692993b156c88581b1047630ba64cc06b0266018c06c4c7fa07a19d261fc6070bf12f0e01e8bc2983b12ac250841881a701140694c098c6e0b4a362c6c523012fb62b28df69787151c11081a4846f14ec8e0413581a204ca069c21b2439015e01a80fe800b34dc02b800501a2307202bc005183a034c01f8057187e302465d8bc317da008c0258c6b19ba04d403686d70daa08dc83787411ab647248698d6f0c7e35ca635c14d029e05fc034801a81a7302465d8d1d093212ac2018057187e001460e814f01a62fb41d5804b0e0e07fc050803b24e9034e18282f3029e00cc069822501411c1e29c80310e0e42da604c005183a05340a7817d007a006c033805d18122fb209acbed076e0eac1da8c9d1ab634746a58c99226a04d463540a7807a49ba02bc005018e3072002c05717da029c61f8087000a017c6044005819e001202bc0a7187e021c02b40a7810e029c5f6805d01ae0012053c087014e31fc034813298ff028c25584a10832029c00f8087029a31fc66a81cd03aa476c65d8d5b0dae14b4822906f03164714858828b1a3a41e46354cd59e4e019460440a7810e31fc8ed90c9014d31fe255849908120e941db83ab1ab6422468e40a780fa012c66e81171ad631fc64c8177003e12ac24c808708120bec18091db0dae1b54822906f014e08c467f8569056a463c87885051ab61af406e8c6b0592335465d81db1dfe27641f38d1c99ab12ac24c8087081247148e48d1d1d7e010c8d54c7f99ba007c0258c9d23b61b5c36a904519aa1d048c782b118fd335627f85570aba356c6b98737077a380c68e4c9d876e0ed46ad90f71a9531fe0a6814b00ce04a208bc23b0ab63ca2053c17722f21d040d881ad014e141408b86b8819b13540b0405780ae03340024c67808249ba611c56d074530666798d3b22163342609c4c1064219d2607c0692351302609d8c98978b04cc5e280b9178d301629d80150602129c2af9096978b2f64099806917aa019c5e2807d009208c45e682b5213930061f1876a8f63155c852416380a63b32099c1630f6205fc0a6814f1a52300409987b1180a058c0bf90751a2212ac24c8405060a0bcc1118c13193a269403a89a306f2269a602c1631a861ec2600c1630f6205fc0a6814f19aa04cc2f380050f6212ac24c816302fe41d42028c2318fe04cc6008305029a0bcc0a78d1907ce006c01b8035044632dc6338205250530063d88c23000a30246008c7f183130063d88c0902c605fc0a6814f1a5205fc83a8c0f075205340a7801b006a300460282f306020a941498075138d30260b187b10266075c6044c2382c61ec46118d4382fe05340a78cd580e6006a611c7b1060a0bec6114c13982608140b24bff8c560b324cec0f7217d1ec66af82f3060a350c1118cd502c604cc00282fb049a2ffc4ce8c431af230a41028d6723b21c3483887b11d9649ca3d8c5450072327403b838f0072455c83a8545077e1ec44164d67987608c466c47b18b0e16d42e985e704be10843d88d669853329c1188c289af314ec6bc913e933b2ffc17d8305049a0bcc6a1822302c6267428a88210122214c6bcd0bd2175267666a813317fe0bec182824d05e6350c1118163000a12ac0a68499029e41d42028d79003641444ce8205195e0ea465b499d80e62672828c4ab0942414283ac14d029e00e400d4d7985f60c141268163029a)) (q (ReplayFast.packedGroup 6 0x7bc106509b9fd6402284bc60f0555423e0c781e2a10f130433a508384f61cb2061c0c3223541e60a68281201541d6260832120a20552830cf5b056a3bd2828d0271c89412691b903d8e421bd2807c065038d3fae80d835e9fcf0cd419b893c8f2b0ca417f829b0445072e0e5879500c2129a7f1c581209935d66ba879500ca05a27d8c5af1a6d3cfe271869c9e570bfc17883051c193ca617f82f1054d3c265a5811112bd3c1614185f88d8b1b143874eff854e0aa402081a49d9b20ec2914ecb8b3a29aa75fc2830c0e4242704c3571ae607c40628c2b20b2382412b4e4987aa1642723c2810035359e2fd82ac8c6b18d46b341fd87a20f4c0fe4e0da046444c1854e03866e0ccc4af444b822a112a6f8c283061535e668e82ac8be717cc2914d778336089a6b9c4e706b21a826b7c4b90b3a19d26b5c5cd0a45359e31785229abf18943c94d5b98ae2c326a7c3510615352e08c84d302bd350e2cd921a9a77065c0f54d37870a153a694c5231a3207041654d2184fe33ba68ec2ff0455346630f86290a45345613f8e469a23063c0f54d0989ba1062681c32122913016330908e890f1364602411780a6045a1eec48707b933fe02991b499f70eb48244cf7868647f260ec3cf183914a629482ea933b0c6c4ce415d89a60572679c3191fd533be19491b0805b00b48e94ceb80524712672c0532265337618e8c6e98bf135462f4c33867e30ca66cc4d922b1334626c8c0a978f0cac5e348578642215a310c4e30c413336261912897db07545f640b784da02da664c4b9240532fe2b18efe996f0ebc89b470f805e1c3a659c04323c130ae2728c2a886f152421b4caf808a450a655c1dd1e7d32760349190993301147844c87868a3fec3e184d518be057c30a810908c5320e259841f09dd31be25f925298bf0d143464c5b864213043788fff02aa46b47224c578972310e07a832102a930ee0db90e4986713447f14c2f89b60d4c34e4c2b86aa03140b4445b8ada116c1d14c29899a13b260ed00f080901fe140807e9833132c25b84ec982f04947244c0b898613f2345d09b02bd0aee3e1868b05761cb2602c419092a13f2601c4d30222057a5fbc4cf0cc213bc84787790b7e3fec1fb80a302c12fc61e784c70b6210225ecc4ed17ab42343464bd1869e3ec25e6c4e706b21a725e3c60d0cfd01fe127825300fe469a5e2c3291fce0a9a5e0c329031e3f9c8d848578982055a310c5cb0c421a62427c1570df21f0433a4781808647ca383c5b11d8d1b4e2e285228d271b4c0b045338c424532253c3591e550fe61fc83fd0959114e2a19260886f010c1c943818a7e42f21bec05920ed04f6033919880430ad43954005800a12ac182814d09420bec0a7802106fa14cc5e28bd917ca0e045e38be108a645545ee83a7094e2f5412682310d2610dc427813d003510de010837d0a66114c5e2800522aa0bec1c08305094e09345ec8bc717aa08c43498bc117ba2f940a6814f179610dc42b839900351a4e25584a10d261062253c37d004214cc5f28be108a62f14002915517ba0e9c63584a700762f448cd8bca88a714cc010845287030084299838086fb0df4299c05d026913fe04e85b286fb00841be83c108a7114c5f4437d80422f645e2800509fe2fa42998bd104420df460b453380422f140638021000a13fc5f48bd9178a12ac2508bc70a660df420c4533a1ee2f34028800522a62f74018853903fe026485b8c6b0e0a2f543a09133221615745f88bf7180a420a27fc021178a00148a9929d00422f1400284ff17d2031c25584a10a661e0420c4533978e2f642558305029a128417d814f18d62f541268231109e006c602841889ff0084229cbe10bce2f621c0c0c7178906c606881e0809300c429c90b6804300841c0800509560c1425082fb18d601240998063049a04f622984188093031c02483a5000a454c0108c6b0702158c18284a105f6093460e858708a6174c601864f21061a72024cc99018e00846358049009e012c615404985f600846358305049a04f40a7814d0092006c64c8381000a45540d88c33199a08c427f884e836305f41c0800522aa0084635813d004a01b436b86d5208a1d040d8853307b6472c1bf8c291aed14ce0108c6b070200140be82fb060a09342b1813d0a7601ac0a780a103fe14cc3838c2909ff16043ff41b1829e329c6058c5b0e0d012664c8381000a45540108c6b027a0c1417d814f0092019c031824d08a6310c60c822101420f6c61d802500da1b5c36a90450e820dfc61784ff0c9206c46754c3b8276321a617c02506fe13fc29a81b119c9114e00a85630a76161c2e984530a45306661785df1a223064012926c985f053c65f8d2100461c1c03681ff0dae028482291cc9817329c666802324f6472a253c1d11785114e25082fb0602129c30d869d0c9217e209ec13d08a633dc1da8cf288a704f41d28c3b00c630bc0108c6b1992013c1c08005180a340c64e823b0e2a43ec22991111815114e8aa926319dd04f661d8063185e00846358cc9009e0e04002813d19ee0f046028d03236a3274605871919fe114a09ecc3b00ce04f261dc02118d60e04002814d029e04cc00d915519de498c61d8c56827b04f46414c5b87b634a262bccf717824a3261dccc905f60c0484190f7078234241698c83057e2232349c563001a) (q (ReplayFast.packedGroup 6 0x4c7e98f8aeea6cf0de45b747b78ada1eda91fc0f7247d4d963e3872526c71a4430a82e88d8307bc18b86c0a6c3004c081505f8a1e151c82f503588fa40d289bc34f036e0d1426a8c3b226e0b2a99bd02d0b0e4cda38fc1ef063e197c38f86c1051a4272765cecb1752167c53f4ecb8b363b2a383c32d0e0d4d7e19686050d014d76196830a85330a64804535b8446161c9acc5470b654d5e2418154820f0d64332814b2046041c82353558c4a1a82083c5a7020d4d4e2c98226a6a3138c29186350b961a829a7c34d0d560dba988c26706920c94988534d850e0b2a8c9c49123254d2e13281b7069e40aa9a4d33f16dd10b621685f8a68f0d54062924ea0cf3fec3e19066a68b0c6499a8b508d1316fc344534384ca07c40628bd0a5af134496b53418636350a99fd305204e332299ec4d116254cee97e87c6a63b05f40bf81e285d30ba413d931ca6731ac41b753378a1e174a99ac0f320114cce199833916a54cb67fd87c3019a488c051932ca66314cc8aac4c722a94cbe1e7824308314cb62df82568407080c86c503b869240ea8aac5ab0c1619f2763c35322a9108e2638ec70d0216942d58422a657158c29153298afe07a290ac6a3235531be90a903d18dd4a2e9458aa1067e2b52993c35f1ffa352a992c58103d148c61a781b704d64c9438087cd18be488c30a85bf24614c96135834509aa03340af80a302124c869908bd0a6470d4c31286ab0d393fd61a386ab0c4a3fd285dc35321754c8617f8c3a9e7f0d4c31286ab1e7d4c7e16b82db164d4bf619092fca63b0b2c0d5823c8e6b1aac82946718e6a1f0433853158446151c98a531b837e0932160c2c104994c66142830aa62f089401e8541034d4c5601b81a6a6273fec3e18fc905fe419a988c1f10f321f1c37e9066a61f49ec586530d8a82089a985c5d70ce94c262fd8654a60f1304679429985323912982c319097603ec0aa4799864213043788fff0f31419e1a29066a6071bbc6794d4b867a352a3ccc8570f3219d2980c9cf05ae277a966c35525994bfe3788154a2d701148b552fd8de23ffc80482971c894bee1a4836ea5f31efc3678cf2a5ef13540af4603807a00ec15245ff8c0614042ff4d6b862208322e3c5c71ad54bd619592af0d094bce85692b68c230cac30892f18552010415352ef89aa0d140af40cd868a0332976c039080d2ffe0848bfea32346444f652eba086095a974c7b51c894b9e27380c525cb0f3c2e88418a5c7150429e82aa932304540878990a5c316fc0518250a5bf410c12852098242482296ec5430b69487e0fb921ea5b743b43385001a4460d1426a9000a56f0a9495b81a4a5b3151c2da52d78c2e1a4296ad2890d1d4b4e13f860f0c0e34a2863c669218d4b462e485cf0a4549b628b85b4857b1f0c9368661067a3fec3e180cd057a028c39681ed04a54b3e090811b00354b360628c2b25864b2e032824ca5930aa4963c2a7258b010485642bd867e135462f82bd02bd37c63338df0a587094c126856b0391400e195860d20054b0623084a6a57f131c76385a5020d4af621584ac9fdf3fbc95dc31106bd46be20c83d5235d46661a89198a57324f456a919515413f2626a83451ff61f0c7e4521786a6485a95bc2a50a960aa295ac35105954ace033812e9a9f09fc6a7468b89a611ac34552b1897a166c33b52af854e151c77f505f83c607ac02d905ea55b038c07f52ab8f9a1c0460152a98f86317a107d03d041d4a9e2a3902c85770d0c39182baa54b0ce41af50838676420a951d27b14e544d60759134a53f13840b4529d8c4a0b3294dc6610cbe2efa94cc35f203649ea94ad00706bd38062cf8e00a51b13948ac528b86760d0c5a952898d9e1f32943c34106862662942c1f104ca0892938c5c524e149ee25d927aa50312ec93fc31324f703d40aa5237830a48da083cbcd0e22159c083448b89160dba93ac3930f3600fc11151cb8652066c8e552738ad6174a34fc4e30d3e1a742e28634a4e3172c308526f89aa0d1413f82cb24b644de30a8109226d49b62df9222a4d70c8480452698aca07aa932c4290c3a181c782468b884e1a2a931c5d104ad3fe61a284d51ff2488a92dc27f0591359e1908d66a4b33fec8ca484f864213044275051a0a2215a92bc7c31865495617f8222a4a703fc152523781d60a9290ec4e30c421b4c34f521b89a60d1461981191ff10a6e14d830aa4071efc3678c56a3fb1a3462d87c6a3b73bec09d8de6a3af09fc31282caa3a719240f351cda302016409751cb8066088a8e2c7cd0e0246528e0c19d178946d602d81c8a3630e942ba51ada15a30aa8d5c625179946a62688cf6a34f0d5480551a38c562ee280ac46b2029466631581250599465626a90a6a29b09fc872900d0cce45326b3d0091c8a03ac6b3519185b2277a0e5c4e706b2072a8c0c28101be0a928abc3150ce5455631b86a0a29b09fc806834f0cd234a28a4c4dd1939450e2b3863a82631a8c31281310d0139263078197055535d60fc8e488b230f542e285908397072c6ba8d72a27f0be4115407f85ee0bfc03f513798be3fe67fc815e9f93317c7e4815ea26b061415551338306391a833d22320ce033288dc593081938262e88e08a2270bdc15250f18cd207d418550e586520674864c60f054d42fe2df80a322750aee15d823ca177189479f509d8b3a) (ReplayFast.packedGroup 6 0x19840f790d919ed1eee66485fd0f754f9618c8154a7c70d0c5ec53ab896212d4505537986264eaa926c32d26f1487e18c924c885b030490f4289851210b26bac5c91ae90c1618280050b260bcc1144bf7868a2fda8f8c31523e144be084912e8163017c0584f318af23cc263fc4b518fd483e033920ea7c311dc2398b58a38314f48e053df8962473e26691cf09d94ea640687fd100a4ea440d53dd86720cd41998aa4a7b7139405e9158a7b311dc23989f49bc3372c1d48de0a7af0c740ab5289a5123fb29eac2ed05994eae18e93aaa7a741ec4a053d18ada18ea9e7ccdd147d4f3626684cf099626529e5d0270eed4f2619b8c02a78f019487153c58de2215c043832904520bfc62d4ff798b6215c17f8ff6a787127c2548418a78310dc79453bf8df613ba9dec5710a45425e3cd909707254eee68483a29af335e41c653b98a1e0e8a9dbc31d02a94ed61958684a0ab41543e64bd597aa13ba8e7d1cf0ef14ece2669206a7630bdc17682a6a75f133419c90a2a73705f49cd53ad867230129d5c32114b14ea619c8edaa74f0ec47cc4d4f8296353a9d2c0ff05554e8e8ea8219080d027e04f8d79080d4e8632582a8a73f316c3bd539d8626055a9cdc18104494e6625984b116c54e5e25984b1157d4e5618a92a4a727151c2dd5391a3aa101a9c7c59300094e3610382051c514e2e1d78e70a71304ec76c5073a0e60e2c35f854905554e1e09d8eeea70b14f42a082a6a70711cc567538188e611b45b6537f867240f29bac47308da2eba9b2c473176d35e60228d7897b313345ec5345898e100a95bc0ff256d4cd61a09240a66305f40bf81e6a61f0bdc156529582fa4a52980c09b00354b5e13f835305914b561a089b49e77151c79d52bf866e0d7a95cc6f102ad4a8e291929b803204a294ac17f03c14a2e3788cdca4eb15141c5462f86a618bc9a646fb8df6057a920c4cf2482057a862c66504fe43126bcc329007e010c6bc520b85fe0bc415651c587461464217509380be018492d5087896a455a82fc4b509662da2723d0231c8e0c2a82ac77309dd40f618a929522ad385e70b820b1e29406e25a84b309622e7a804cdc702823a5a223c4cb088d3b6e66e901b257531be1ac92be8c4318842718c6f0b4a424a753c4d51ff61f0c391815f0d2208f4084920a9ab70ce419b899898df108c99882ed0d3909f6048859f18dd068e13e81a326012d2e1a08c02834742ec0d1827d2601068e1a38b4b1636068c6ad832706dd356e6ad83251e71356e58c8a390e861efc3678d5a834705ac4a784d5068a09d41378a391522068c2e192d483470c7498741a1995e068c0d0840696970d1c0b5827d1d4e0dbc9b8832516953a9e1a3825904ea09bc50a8913135626f450484d50632170c0f7936526092d2e18c89ab142603cc99a471f8382173c12842afa13a40f4804427d84fa414c271834d1d121a742e2827702d60dbc19383250e3e21fc4a78a91163228e41a08ea704ba1674570810f055e14cc76d87258afe417a38fc34d06de0c94193921704aa4154392834105ae2d445248b4b04ba1c7c37e8c02a0ab4dfc4af503586421bc47ff8857210e021c9a94ea78e363ce45898327064a300c58c8a390def3cb437e46c199ee40946a1427d84ee41540b5827d064e0dbc17c833106921b0458d894f15c22a4426a91950b861bf438086f10f9a4b5c3488b130c2a40d4586810115f603d493d84bb063a054c51c8087056e1c1c9bc8229160a49d42d383791d4e49cc74746c1a70e0c9c1b7834902d64e1426a86c10e0e1bdc67b87c70de20b5c59e84bf19e51bde95c8ac30dfa0c6407984bf25fd1b069c191c50d824ae437e86f10ded471655080f304ba040474f46f78dee1b049828aca8def0c64951427d82d609f458d894f16322b848ca86fd0de2356a13ec16b238a0bb418682f1064a09f405f82530b7e4e1c9c0922309aa419c3e686ef268909f694d928b26ea2efc56a8b53150203cc13e81ef0dee40228e2c36f069247149c3c2d716a547169c38b51132e2b4c26a91c4a70f4e1426a938719ee4ae497e86fca70f1f1c3e686f1268b1c048539344a70b0b5c4af5375a70213549c1937516a21b04569538389aa289c52491c5a38a33da9bac72519ee097438f87c68e4b0b5c55046c18b86135413e833f0cc2097436081ef0f8e1bf43925335a012409c3a1505584ee3ce41a382ef061a0bc4193832502d64154981c1b70f05415682a8b1b129e2c6451c8a9109aa13042ce8cf72347409433a5055a3464cd49c0937515023f2482a9302a6eb097456a8fc926e94cd6569825d14fd468e94d938123462efc9b68a80a3473f2437787b523464cd453f51a3a3461d0c56951a389aa0d142e18cf70f8e1f2c3e6871f0d821c9c38082e91806468a9c0c929132e4db626092f90e851c96392869126da08f29b2c3430cc21bbc37893650e593c2613e86c0933b16744ce499193223c22816c53b20593dde0db82dd17a13d167bb82b71e894dfe16b894ea6fb17847bc45f38be612b29bdc1830032005409582d2a6f316b4305867ea57f052c3329023257d4dde1498f1ca6eb1ed43a15313869e4c4a338c31704020a541468670a6c300d49b053738c5604aa9b8c327068e4ce29b7c23b1e994db615f815ea6d70494615478b82ee1e2c0d7501185b640429b4c3150ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x12a4184849f092e05f42b691730f6e14bc66b85470a96333c6698cdf06f6339a3d3c7a700ee1cda618c0cb18591e9e06587a7039e07641be85850e82502484582b7188d1e9e18182fd039e0b2c0ec837d0b0a1d0433483070cce05f43d3824d186232148458233188a15a42978523186a151c8198c4107ca30e2642c6690cce05f4616823519c615a42978523199e151c8198cdf07ca334a618c07715311e9e18182fd039e0b2ca0681dd0cd2199c0be86570a96148c3a2c39d21fd16163a082fd0606332c2ab90ab190a16143c790450e8a0b2c68590d300a630c43d3940d88ae43fa3d3ccf90f4e33c488cc54d21791e9e00080370f4e446462c8d07054643723a2c5850f1e411433484a90612127c24b817d22e633e42b687b70a5e151c2a58cf119ea34041bd8d0686fb07640e781dd0f1a0df467e8ccb0b0b155c2ba852b19e214bc67a85db0ad234121bec78d0e8a073c9fc837c8a5f19a4333817d0a9a148a1bdc52f086a0f941bd437d83ba073c0ec866909520c2424f849702fa503468d837d1aca1edc8b985250a8e152c6a48d5d1ac610d41bd83e51a690df60ee81cf03b2503468d837119b619a433382fd060605f430a855d056e0b2ca0785230a4a151c2a58d5d1ac61c3c2f68c690b0a35841be94118462105c61e437d99b60adc2ae805d035e1c5c3b886190886418c1be83c3192e04fc6a44585846616143c5540f99b60adc18382fd0ad2093c6b0823315320e6c1e18a9f1a9211140a28c9706fa31a2a06ccdb0cd20c1c25486670612127c17e8497060605f42a683bf0f6e148c6b282cb0ad20adc1278d6104662a629fcc6690cce05f4a06854d0a4615a49fc540d8cd2199c0be940d0a4615442b4940f0bba348aa07c52b0ae950362a3854b2816155c2f18cdea817178c80e8d70a813179c66954078bce34c29ffc5e71a7d4fe62ee85e71a791ace19386b29c17081c705533b883e166c63f4535886a14d430052138aae15d2362c2970d890b0617f82c0a30f170c6024fd9866e133c8514fd7863e167463f45ff8bfe15842c14fcd865613149094f5f81ea49ac81f93e29eab01648bb41df874a1cdc32186470c7e4ffc8c381df26763ef20efc3a527f207740ef81d70e6e3d547af8fa71fb23cdc7c18efb00620ad402a91c90e0a1d0488581ad1fae08c420b8e6e9ebf0e9c7e64f559eaa0e9c7af540586020bec1645187874a112c32386430702461ca01d4031bce05146cf5403828e050475c53ff889615841d28582a7f34fe46ea8de7074e377a9fcd3f9076a0ebc7d053f99f4e0eac7de5123827e36ba225c44b070617fc2bf853f0a7615f42b086470c861cdc797862b236a448c1d3933b827e3bd2891ceed1eaa0ad47d08421083a277c89189d8815f112c29f857d0c8602bc39b8fcd827e3bb2057c44b0bfe1504292863f0c860e9c057870502ca00c47e6818a815f17fc22583a70e8215842bf83831e5e18ac8da857d0e6e112c0578643267604fc770533b8e6e3d6c77a8055056a275412f81ac889714ec323864308963ef47ea8df58bca3e0a225c0d70707190c32383831bce190c323857d27f20e0e2ff853f0a761504292863f0c860e0c0a3933b1bea36e40188435052a112c8e4533b8c8614fc0a38dd487070e0c6f983af1f650e0e0a3859d0b3636e46fa8dd5086a01240188382831b00c40c645ffa67615fc29f853b0afa18fc323864313f649348aa89f5134627cc2cf85fea7b34bfc3e3533b815e15fc29d85410afa18fc9ec89c7267615f42bf80af13ca0b544eb533b8afa15fc31289fd0afa15fc31589f70c7e15f42a0853b0afe02bc9ec89e50c2a271c268933b240d4aae1a292ab18bd4f664f293d905b24ffaa00cfff18254ffe30a89d70c5618944fb922d13f9426e18a909aa7fb3fac7f653e388ce30629ecc25904c22f144d1522d867213449169394a24b1bc49355055899a4154903508d85da0bbc39b8c9d05913fa626784ef211a317a2ffc5ff1fd1434619193b106dd2f562668bd49f9b059414a8fcca073016c0e340af8afe14ec2a0857d0c7e191c32180af21a2334481c448b864a122a81cc6430c8e18fc2be85410a7614fc2bf80af21a2149481c93e30b3a4f644d5809d04ea089a81cc3db1f4e3f6481c8fa7087644929fdc0d5080d449675c93f91bce00d48928078a7f304ec39b8efaa0733cdc7ec803123920e0e81c8382a1a305bc868859b1faa166c9f1c737027e3c02868c9f3140611dc7ea8f371fb2167414a89a5139209d45e245ff9faa10d47d940af8c7e14ec321857f0a7e15042be8647015e05bc9fc89fb142611dc9fc8a050bfe27ea7dcc59f135917fe20e81651f6e3ee47cc859f052a0de4024844ba1a217fa057c57f0afa18fc29d864327f2150432393fd015e282a161c153207e13aa057d3f9142612c44fd93fb084218540578a17069a189412a89e1141e132c21384eb0ef21d8422540af8c2a2f649f18f371fb20d1419f89bf052a24544f089d118560b0c05753fd8c86191c66851238986448c27e53fb88e2282a9fcc3270cfd4fde087833d24811ace3598680a27349ac89c815ea7eb33cc89c8c02a7e7098495d407f85064b4403f53f1862a09842ce91ef257548a63589228a7df18349da53ed8bd61dfe366877e8c431a8c31053eb86ae1a6a9f4c5a523854f9e353871aa1b3) (ReplayFast.packedGroup 6 0x1534638470f988a1edc5e78021039a31dc2a38199032e347c6808d7128161e3c822870f027631b486e8c9a98ef00840be8c718cd2199c9de4c4580420744334866702fa35742b885470a451ede01081d1039a311401081cd0cd212a4184849f092e05f463885e70aaa342c68085470f6d31c601081cd03a2199c67e8d5d0bbe151c9308d60988b17942f08cfc979f00840e681d106f619a4333817d17d62f6c2b885230a8e178c5f7456f88b215ba5e4ccf50bba34f2395c5e70bb634122b7c6670cca15bc163863a8aeb2f8c1d98be6847340bc90941938a5e15a46b08cfd0bbe34d2010c37b05fa0c0c01082390aea0ac40f48cdb17920b2c0c991d507761eaa0c9cbc91aca0adc33484a90cce125c332817d1a361cac0c9821b043209942918d5d0816306c2b483ed153635842e18b408e571cac06f92490cae115c9594bc9828e35243228d688f57051c6a4472b828231a2158c17d056115d611c837b02fa2fac158c541054719a4333932a847300841bd857303d22f3c1518bd717be08e40298bc9188a105c5f9423986f6155c333866504721e343a090d3231e2fe415890fe84730dec033852b0aae08e45f384570aea2fe43d583a5188a418c5f94575a3621cda151cbcf06f615cc0f4802102fa0a8c667804f0aea45043a0878d0e5630d61db8d128e57155c88f8c351a3d15d633386651a4e3214230856d0e6e149431d83a505621caa151c37b0ae607a429583b1054641143c79213186a337c2f08cd2854700841518575076231c463b8cb319ce1c3c62a4cb3876214ac3338665009e1cac1588c1108b24f42638d2c5004115d61d8852b05fa0c0c30a8555059615d43c7878d208a1d048a08ce700ce32dc3878cd718aa115c83b42a3876214ac33386630a9632cc2aa85750f1a1d048a08613054631c2659c54b0cd212a43338309093e125c331817d0f6e31dc151861298ef050463b4c858cd212a4184849f092e1edc6934c7182823152618c1471aa530460a3814118c92f3e297837b0ae607a4642837b0ae607a461a85278a5e153433484a90612127c24b817d0f6e15a42938d7d0baa08b2293c52f0ad20ddc5e78d6d19c6149c02787ab077230c438a814118e12f3e2ea81471a9a1c540a08c6c8b0b0fb41bf40218b0a076c0108bcf187216140108c11186a2f3c2ea8c8c994747546894c11804216146088bce991b04ec64d4c11982230d42aa804f21a61d043c6813b193e326c88f85e10762323261ac6690cc630d2646c5690a5e344a618cd171aa215a42974bcf83b60dec5f58bd7179e30c4642cc450ad22fca622c6690cc617545f78c3584364b62618c37b0a5e2f7c84f87a787522f8a010c58503b60c0c17e82c906f6199c332802117d62f5c5e78bf90aae42ac2b687410a5e18ec3c68bdf08aa42bc5f34021982200842b687a68043013c33486670cca05f429785230a4a152c6188c39004218ec22a8c34804300846514c358aae013c0108575191232846498c350f1d30e609d8c96986b411465b4c318cce19946188d651a3618ec1d784551a9130c6333866507720ec46938d17184f115431d4c11827632023d3c13b19451d168ea8bde8b0b0dec0f4857902fa0dec0f485410cd2199c291437d8c2e33a415a8ca286f70dec1be858522e615b4297855a8b0b16141bd83a5093e129402e874508c6418c06593c28e8b16141be837b03b2073c02e8037060e12a418184a502fa034406580850036036c07487150e8a349c6678cf1182230d42aa90a48e8b0dc41d48c8d19a6305461c8055215605dc015807d1c851c562a68cb28b0b0dec1d281cf05fa0c0c02c87370596161422b940d20c64f0a2c2c37b06fa44642adc55b1a2e0ea4698455b875a0ecc689437d83b2077467e81cf19b60df42ad80cb19b6325c15a830305fa0b24183824d278619a4333849702fa15a429785231a6a346c2a390d71aba0f9454d437d83ba073c66d837d0e2a43ec2c280cb187a014c0689111183516160ec81dd19fa073c66d855b846616121bec1dd039e336c1bd83a50e6e359415b855d03b233f467281af187a08cc20b8d6086f70dec0ee837d0e82073c66d81d919fa1d1464b86670cca156c61e823100a633940d690d30aa20ac48198d648ab707740e781d906f633f41be874119b619a42548309093e125c0be84171ac2156c11981af0f4e0adc3db8d648f4f358467e85470bb235723a2c055056a442c0d68585a82235821bdc37d0e8207640e7858527f21e3c82287450f4e155c8458c45223a309c6498c31194619a42548309093e125c0be856d0f6e14bc2a3854b1912326c650837b1919311684585572156309c8b98ca318630adc0d78233082e327a3d3c745039e320418182fd059207641be8585228a0c1c622856d0ad233a41278ce305721e9c1e18a99046a30c2622cc8500ba19a4333817d0a46152c6738c4519d20ae42f68619088611141d183c319ad32162aa8ce9188b45cc3d3c13f19ad1d160e781d906fa16149fc878f208a1d142a8855719091d160e781d906fa16143a086670cca1e9c3a2908b231e0ac462290ff8ada40ce230863a988b0df43a090d30196311a3a2c1cf03b20df42c293f90f1e411417e8303188a0b2c64285690952127c3a28418990b073c01b86690cce05f42978523199e152c0cb8ce70e1e437462a4c458cd2)) (q (ReplayFast.packedGroup 6 0x1daa6fccdf907ce39ea962c3231e714ae61038e0ea53b0cfc602527d99be487a161c4730585468e8d192229843033c6105273866e4fca92ec25f066a0d7a688c2711a21492604e906aa4274fb42785211a5721dea8ffc021044947de1a291ce9bdb37b47d651d78d6205c28dec0eb010e054a8dbc32b242146c618e820902ad09f618e827ca31f0c9c353836ea2d7099c622511f898e16d288ec1411cfd446618a8d42a22712dc859511186460dba887c4b706263f62885c6a3217544261ae8170a20711b40889240a1ff4a2c3bd50fba07e49ea860c6f124f542d61ac8254a16713ac855d03f243d427e1a093f4a117444c1b7443fa60a46f421f50378c2a46fa819c27f1aa140be35381a2a04b304c80ed0252445340e0f7825d1a053c9e06b836e9c8706941554d61864647da6a8c60d06560aa26a0c27f06a64a7269ecfa107da38aa682c27f19d30d1c1644ce3831e0aaa66fd03f09e132de1a191ce99670ce45ec4ca386a6475a161c0f50585069e0ee81a6993712fc9fa4c8d898a136c35284fc98ef099c81b4c4586924302620c4d709f9309e0658e62982b08147174c1189be12b25e1c26d017e3dda55fc273178127fe26386809017133c19e93be8ff7164c3cfd203182516162c2926a8f2309fc19491fe8f1b4f2c66e474d864a09c49a747458ef61bc462b472b84be41ea38ac4c10ea6304a371c1451d651b1637e86bb86461ace13f8c5a8b7709cc0c782268b2f1bcc3ae843c8b0b409c609454b8bf603ac83a45318b2614be043884e8a57035c06885299c4a05941028f6e80970edc295802506fe1d1c025402f805e14e43a645278b0e162c12943eb8a1e145c2db41af856e08cc0d7437b81ea272a025c04b076e01b2158d295100908e60a08eb684330c7c2ce84b50ce9064e102802907d2062485992668193411c26281708057131435940218056153406480211a6242f40a38be2804303240c980211a7d064e0648c44804300ac010916b05ea0c0c2fd871505510326064802b077e1e7a069c2cb17f20adc1bd40c9819200ac0c980c9005614bc2b4872a81930324015854d004205f40698bef056231c42938d5c819300840158caf0f3612a424b8593013a1022015c0210056303c034858501920ac410c8239193500ae06482b10056086436282391a36336c012853107ca0f86027927c84730fac064c2b100561b14334866702fa1fec68f8d5d004a03246b685690a46152c6b8823919be155c027806d22121e4480e42398ff603246b682b11aba086401080691e4e179c68040c98ff6008418382fd0b7e032466f8c0f24ee1fec0648cdf0042303c2df855481931fec10c82391a3e0f9c60f82b11aba00ac01286c5236e177462080c91a0108e63a28021060e0bf40be82391a3e1e342a385bb0b7e31c4678824f199e08cc4dc423985621d1411c802b004a01ac158821907c20f343a290b5208a1e3c613852b0d8a14a49098cde8a5300ac362817d18e2152c6b88529045a15bc64643e18e8a1b1401089f28473309c6ae402b85621d1411c85970056309c5f7402b8ff6304435d878d07c21fec6a6817d0cce19a46b685690a46152c6b8843500ba086436280210cca00ac2f385d31a02105c1178f271882337c02986e28ff71d14613478d8cd2199c0be8d1f1a46151c3b2c5690a451aee2ed821887c3017401b802107c1165e11c82190e8a1b140108669060e199c17e817d1aba346c5f58bc30a8e16ec60d8c710a4633f41f38cdb0ad235841278233156a0f0c1cd8d49158211ac55f42398d8a08e41f58d1b019630f406b80d119fa443c60d45859e4e155612093c287d7178410c43e1878601e211cc2190bc22faa10cc6690cc61d1463b82b11a6a0fac1588d3507c2344c29586c50cd219942b485e30ba633d410c8243182a334c11c858487d7175469e43e19a261d14010866307c230541f58d3907da28142ce89a487d719a4331939287c30ac469a8021007a06942a58d3f178634e4689852b06e21d14362865d0cc619944ff84650aaa27ec50b8a05078611fc1f083eb08fa2f8c5098a0b141e133409d84330eca11222aacd450aaa19146a045558a5217b42aa878d0b2e26943fd85950d75165e2cb85a310161aea4ffcd3f1a26198c698843513fe269c2d18a0a9937179467e45bb8cd2198c2a3821b0b7532162f18cf498ef4d6469c4c458c96351261ac0f513fd16160158584984f19a433193589823034460f4bcf93f627d42fe89c68f6f19a4332824324e51e9e1b686b68e8b00842548497080a2f0c20146c5874a1b143a2879f8042440a362c6c505620e943d391d51a35064e15881928f3b1e743cf86bb0dc2002404947a78d8a0e941db8ca28e8b1b141d2874486f72fcc5eb830705fa093c1bd8bda8d8b1b141d483b1074a00848818be283330b240cc46c580420ac43878beb074a440a1bdc2331365066633386650ada309a026d04324ba3272010c37b0042074402685710a5e06643628beb0e1f0eac69a46c587621e9a0cccbdf186a346a026c021009a073467a817d004231c42a3804d03a234d42f18d38809b00840be804d0a9631c2026cbcf004207340e8817d0e1e15c4638852f0a4a06640cb86c50bc2346c64b802507ca013493e46c5a1ba1edc2b785e519e2342c6838c590bda1b123dbd0dd18211c3e010817d0e1e) (q (ReplayFast.packedGroup 6 0x33c45ed8435076a2bda21dc02105ea0c0c0e4c649054d06ce0108cad052a341a0c9c0210326330414b8c5083270a5463a40db804207246568c0d04163402017c02300aa008433483070cce0bd417e830301a2036c084864f032605fc2b281d70a46403c8da8f550a7a14fc29d93850196094c2df8c9d024a06cc2808535196a345c6328d5307da10ec0174535860e0bd401082230cca15bc29a81c9074e33c22b7c47514ed140624b84a908160c1c17a80210446198c7fc85010dde1bd437c87c30d9a1f042b782df0d1e13342f48e010d6a4de22f4c985063e248a2b7c6630ade26143a189228adf198c6a1892b0392167c2f44501892e12a4205830705ea0084111941d2836246a0d9c66303663fe4331866517322bfc99f8b8c8327015406d82fd0606064c32182ca836725ec4a3933f12e9064e02c86690cce064c0d980790af215fc0b692a2836705b487a41938cd2199c3318665032643d40b586b68327016403c85790afe1adc291816b2535036e02a864f00aa190c06d41878aca075c8da40db893e12942318f2e805b15e48b7402380aa008417a830300461c3c28081e30e26036c15280d118d2008465c8cfd060e0bd433186651836088c102802d147628f43858145026e03d426087a11a92325c27d856f1472359426684ed0ef63ffc72285370365036e389870f004214040f1805b263a33f401a8021197205d418384a90196034461e8085183634d40c9807d003600a41028d5d01b6037c0c38c970e0a1c2402886e10d72499c1b883db1fa6346a389c70f004214040f1931d197233f414a8d630196034461e8c1b1a6a064c63885431ab9140638780211972140438989c7052631a401a936100f11c4e280870f00420bd418182a7054a00d403c805b0e2514063878021197201743a38501052645dc634474780ba008417a830322ee0a92280c70f0a02346c3a387ab22e618f46a48d1b1ac610d44e547ab99b60bf41818d650f4b0b2c1e3474785fa0c0c64e8d35074e352422b804c8e1f008465c82f506062fac0f58747054e358c14a89c70e1e140667e8021197214044cf8207040a1e923a3c02103d62fac67e8d35180e1d1c66d8bfd217235923a3c80918e2150c2f28d5c8e27336c85c863d1ac9008e0108cb900aa035c5f580230e8e336c02787ab17fa3594869871320de47246b18d35180f0ed43258d488e1f1c3c68d4bfd8e6e30e23d5c0d70e8e336c01081e705fa0c0c85c8d650e6e325c16491b88e8f2fac61c8beb193a115c3d5455599d61d1c8d041d383a640a42aa47a98b3a25823d2cc1b22a6357238bc04f23b915d62ba83b7077234c22aac555181d1b1e0108bd3040e2fba29ad3931a7107260108535039232f229ac207040a307a280c021060e0bd4111915323fd1116068822283930824603418d8072441a057c5ed0a6e14d43d286c70b3a063202ac05517fa072439b80ae83931c5c0e48d850ca635a40108cc700aa2ff467681e7228242e438983b120de34b485891d118f1072602a8bfd0392051c6ac41c98392191c6c241c98a0211140108cc700aa2ff40118669060612943268d8323921c143a0914119da05fc2b28f310391140628087178ae201545fe813b028e32948868d588a030bf418182cb0e6e0b22222c06700aa2ff4057c13b1949015602e802105ea0bf41818055015e140422286470c9a0b2c15381d722ee507c63c45018042331c14a864d1b051116057805500420bd4181864d1b060a9c22291770f5231e488b8d2c888b191c6c28669060612940eb8f31252633b2057cd6901ae02ba0d7c03521b902be68785e71a8901566ac805519da02bc28081af02fe1114638450180aa33b405781df00aa33b40578d59035f35a41d98d44815f3564057817f18e2149439b81af088b14f432a41af9b0a008466380d71a1e35a4175878f20de47648588c25226231e2057c13f1949015606b81af194a015415a82fd060606ac16486690cce11142b6850103be02bc44685228a0306ac6ac80210cd235a40f1865b19f6200c88a8d2c888b32940d58d590042127c2528d8508c611143dc81e3225d06be06b8d0f035e1c4c38b906f0ee21cdc6c2855d056e19640108cc70f72110c30c8501234a034461241af8e6e36142ae81af19ca35fc20b8c48a1730bf41818615059642e2a12c0f502a54c6e0f88bd1069e0c2c61d800500be164c8798224a1270d3c0f8827f201a41e40a783050c06006c849931a8ac30bfc17882a4870715841c18582a603025c980541f81e60dea9c0d381283d508e2a39260a1e7029c0994e1d801e43ca317c62f0b8d0fb6a1183ed1c4a0f9470e43ed87d20fb47cc54239f6e38bc1f38fa4a84302ec0b8541f96de11ac5ba4e01931624a44a780fb01223802a0eccdd12923374982897ea8374c14492541981d63fb2a0bc1f120ad505613f8fc8a187430c3bd541381760d54a08c1f104d2094aa07c0f5276d415e1aa9056a46b18ac91a540d89b61a62a05c347237d50262668cf6a6df0d0c8c3518f869a463a72bce5726de3e529fcc34904ce40aa744c6a71d114fb618e927aa7a31ac45e353cb868a300a86cc34321b14f0e19393388d370d3434d53bf817e09429dec20b040a3dca364c6c90ce94e4e0108165040e33d28ffc30723fd4d6625c842701ee1eea995c02104450f7621380f507ba) (ReplayFast.packedGroup 6 0x132c224437d899e1bec27542eb89c60f542e284188567152434242378646422a0e6c4df0c461a620d3c79d0c01034e0e6917480ab00dc0d3404d856e08da017c02119860a546c04023805e008c322805480470acc1be8023009a033c17580cb082e034c1db8bc881a700842b981e306060bf406942eb99a60edc0658bd685670df4011804d005e11942b9805500420c1c17e83030c8a192c16582eb03c60934159840300420c0c17a82a70816270c16d89d488070c1c17e824d00420c0c17a82a708ca198c3328ca91996339c616829509f627144e889d31362273c19c8235096a473a159c30705fa0934010857303c60c0c17a82a705961ad420184351952339c14a89cf08420aca21ac02106060bd4153840b80420adc6858cc31b02311c14a82311361100e010830305ea0a9c3318665138627844f189df03660c6c2f183c686fb0134011857300420df48c681e686fb00bc02a84030cca27f433189fb005e119402a802105ea0c0c25a84cd09da1dec7ff864b054e0df2201c4fb13f10f1e25a84cd0d910bae331866504050ace3318665136227444e989cf068612d48c3420389f61e9a0e9c427035f12e43dd404d804600bc02a817f0ae6008418382f505fa125c33183030ae231c464e910d08aa013416686e90c9606bc12181eb01a2307411185b90a9e070e01c838c835f15c464e830305fa44340268455059a1ba418382fd0cc6199423d927704d61ada057c749059a070a017c1af015e05fc6388549004615cc32b81af015e05fc638854900420c0c17a82a70a8a327401783c7093e198c33284a50e6e074c4e38afd15fe18ac3748c2b250a251c5188c87063e1ed46b78af683a71cdc0bf8c710a92074c09f82951941074e0108434805f008c0108cb5035e0f1c057817f0ae60bd432e86630cca0c0c6388c9d0a8a15246a682a71aa600bc57f89c715fa19b432b862b0c2a1cdc3748adb192630ac942833f0566251c518820318bd06be1e380af02fe008c0d78d1718e2100c3c782eb0e6e324c09d8be703a6501c67c42eb804232d429682eb1aa9100e0108cb5006214b4822906f031600bc2a18d4d21d234c20d7c0af004600840d78403252e32b2201c02103a6051c5e941af815e05fc63883c7004606bc0e987b70806348c2ed8d12880714940188e7108060124837878f215e0bac2a98bf31afa04ec39b8c9e8807149433181ff0806150c2dc8d7b07b6154c8188cba880712a424b86630806102c6b685db1a71102e2ce9220835f02bc64e83c702fe008c2b980210cd2127c17e86630cca12940d781eb2086303c4fd89fd24a218ac4858657190e4b4c3da837d938e33244fa41af804602bc0bf8c71193a0f1c2b9805508160df421d860f035d10ee9ff8d06835f466c2a1849f094a18f423181af18da178c62c437d9a4a33c42f1837c881717ec73886570e6e04fc64443c78046156c01180af02fe0f1c63885451a9a15d40e985e319f10f1e1d9817f18e215141e3857503a632121bec5490a86347a057c023015e15d40118573004202bc0f382f50cc60c0c1be82a7179e30c45fa437d804615cc01080af03ce19944fe830305fa015431e82cb13ae0cfc2fd837d08160b644f2440b8cca27f433189fb0046015417a86b513f212d420582190cde268c2c991fe881713343da87bf0f861dcc34785db09dd0df602a836d04b2008c2b98021015e079c33289fd0cc627ec17a830313ca0df44e382a70bf627d425c937e86fb09640118573004202bc0f3866513fa198c4fd82fd06060b544eb82cb0c56185491689f6831b1efc367921e815f008c06b80af007200842b981e3220102be02a802301ae02bc010857303c6063431e855b0cca27f417e83030592275c24f84a508c60df44fb418d85fa0c0c01180d7015e0b24010857303c60bd433182a7031a275c5e78ce7056a32820c6c55b004502be010857303c60bd41818f55054a0634205819313961cdc057440b9eaa125c0c6802106060bd415283070952199c33186130a860894883803301b6102c4cf89a7134a268c1bc80fb18b910d609f8c7c878f35341d98d38805f0a546a94023805e035c011423785723202057c30305fa0b2c01082f5054e02bc11b843519ce0f1c6c0423786060bf41658cd7078e3552057c30305fa0b2c66783c71a4d00b6016859d0b3628ca016cb070b3e28ea011c02300aa00bc01082f50cc60c0c11b8bd30c9e2f9c01683830c922fe41538bf5052a10ec2b28bed0b062fbc29f8bdf086a02bc587443b97f20bf418187a517ad00b60ea802d0c922fd2016cbd700422f4c334866705ea0bf418185fb052a0a9c016864317f100b630a82b7059621a40164237804601543278023005e01542b18649046e075433486670c8615fc34a87b90886051c6a98d550e96335a11bc64f0c9210ec11b83b5075632fc68b423780420c0c17a82a70952125c65f82370806198c4fd8bcf13e6166c6b8443b8042059465f86490c9e34c469f938b1a2500be0118055005e193c21d4501852a349221dc66700aa10ec32480210cd20c1c17a85350ade14fc29d82250a02008433185e90d7232d46608cb1075e2f3a35cc6b9040e353468f938b1ae11ae64d1899f052a34941d78d528bd300845e986c7192a2fd22b7c6670cd214d4151851b0b0514d694a802c8a0333e46838cf50366)))) (q (q (ReplayFast.packedGroup 6 0x210a411c015026606040c180db0f2a0c2c1a8867790d218ce16d888a8bd320a43eb883f107620c418a89fa8aeb15d44108261109515d612e825f105101362f48574805f013401782ed17910d2e46585c31f2a19247c9404d805e0d2c02687db06960d1c16b87de809b0134017834d110e0d1c16b889e809b00bc02683490c65013633b86f1005e0d1c41183010de2013443f930511c501363788661005e0cc402688351e1221ca41ac4b1281d208e4349305112119de26a802f066205fc3e386fd0cee0582149cf1b05263a6a33bc0a306621a3c1b281348c67211c1a3834905ae212209ac5bf1cae08d41198e4e809b00bc1a3834d0696210c41187d7104e20d498292590ddd00be3198301026a0bd433186650a3e14541b785b5005e4c74465881910362054266859d1fae34042f38d5c805f008c0bf8011030619243218581059620044018193005e43740264633826a0bd45e441358302060c09a8327061612640028593245104d631981350cee27d2616c68f0bae13ba4fac83f0646208c99f8834919705fc0be89f48cef18cc33b813490df16742cf88d8826b060400a8183026a0c2a33bc36b0c6619dc068817d10de4ae470c886f82fa082c1048f1c8c6721bc94a863290df0dbc0c0818306d6192c1854677800a19dc81147bb8176093233bc63306460c3428f851506d64c7446585fb060216042da886f263a16043dd84c125f219da612c4c1183f4be460948cba63a147c28a83010b0216d460f886f90fe21bc2108fca8f7723dc465816b08421eec3f94c1f802200640be80fd052b03cc75e82951d1918ce40c84c1064620040b5816f0fa6205467984cf0dde3fec85386331005306e0c08183064a4e6c9c7830a981b0d2c193902297f305fc00a8019030604ac95a812e8c6705fc00a801903060d1c3198bf8980f1cec21ac6f11ffe10d25fec333066a21225fcc17f030633a25fac6a921691fde19b83390fed2fbe0bf818306a2049431582d297db160432b4301860203d45f74bcf81e621ca180c16f02da0c045f6887286032fcc0bf8bcf0d520c0443587db1106221c19b84d522721e54084811110d2459c43c4301a67e0c025e7c019002203f45fa886b0fb64a043778ffb279221e45e7879510d12f3e19b8bce97eb2fcc5fa85fd06012fd628a852117e6184c7604bf38d7211ec23f80150a360e8a5f7c87302de2fb616d88ac8d731abc35c4beb884a10f25edc6af19a12f5e43482b5064e1e525e7c17f0a6a459c443810925ed2f2e86086fc856b00645e48015056a04a40b5879585ae0b6443542b5803200445e480fd0c9605fc0c081830f2a0ad4185833105ae0b64435834906960d3442387db110e043c26a91951cee1c0415b83610f9a39e41198690856b315415a8c4c8f2b0b5c5e48bce8c97004400a801902962f2407e87950252192c5e587db021e312c5e7c0f510e52f2e00c801502961e54094817f02fa2f2c1498c7b056a329a5e5cc53056a312a325c019002a052c3ca812900222f2407e82fb02fa21a40798c4f18960b6c14a813f0276222c6398c611796192c793479585f6052c0bf80150032060c3ca4bc9802200640c1817d24a527f6132931a89071ce4241909493e718dc3c94795859218ce9b982ca8603220c16d88b884af0d3c12b40c18c661b1a053c1b720f901fe0a6814f00363084927406186920c8c0f8879500c20c0418282a513fa029a030c9f3069207c4191902320160184060807e93f7133c99d425384a6369c0a08e7c84a704dc09d8d9681830d24191879500c2088415581f11be2150c063825324c2093203fcff3033a00f403f406193e640341a4900b03e20c8c80c82230336018489980c12585018619181f104460d244f9840d0a8e37c481192d107ee01849fc479583e227cc191834913f61e54182830a93fb018c034824c93f70d244f9803b20f203fa4fac1e30ff927ce1a4832306de05bc4f9830300420a9c33483070cc6192c324863d13ea47fc27f822293eb0c0c01082a501d60a9c33483070cc64b744fa80db0c0644c406880c701fe46fc0f58013258527d62fd866313ea41d453f847314e927d667c8d490bc635324f9c303004243224d8c27f2126199c01091ff08a60a9a3ddc4cf096e11dc85947b78cbe12e4397448d897e03d4a1283790dea1bcc3a8875d07e2123421e47ab866a096c76d47a78de24a023d2c1f927d11e8603980d88f3b11b4276454f8a9e1a723c7c42b023a118a316c6330c5a148a3b2c46d18311d2e96087928e8f021c80c4713896e30a2387c4d908c6124c27e470b862a47bc1af47098c46181433686c68dc307c437046fb83e2504413486e1849a4084a1182228da703ac89246c99ff613ca363c4df0d311ae626291628d171a941958680887f12ec07d843e8cdf0444345466d8b961b4a2aac3ab0aa9087e10a821f061519768e485ed0e0a451430c45e985720ad47a545759dbe0adc76843e18d02124424c869d204614ca012c02507560f822b9c51704fe14642878d288adf32bc79d84068ab716743a187bd0f7e1c843678d6b226a49aa2a9c32d26be493482385a70a45153e2b390a1208d14d63128c2e8a5b157c6fb44eb8b0e1d92254c4b109d9129626a840288771bbc3da843590ae304c043840b8b263332201c3451ff61f0c066868f014616fc66c43d5884e) (ReplayFast.packedGroup 6 0xbd48ff49fd804232c247ec02118f923de0108bd291e30084663467186863a9a174c20b0ce10abe19082ae85c70b8c17442bb8cc20aea14cc3190531239e1a792d291c713748d748c5a4ea35e244fc21b27452246136930284830904997488386a64d42308c0110c21212618f909c8d3f14ec8e04107865a041a33bc3530d3d0c1e1838f2a8a9f1a9c2a78e8889ff0d343558254856b0cdc96a42b182fe4dea09ac8830a3e146c0bf8181030605f412c867705620c949cd82230b26001443584ff111a174c1a38365056a031c12c81351cea08c47b242b5864a0ad4424486b8302060c332834d061513fe12c832509fd0ac6441818102fa0964158939b1fe60cb434682c9113e22e2158c677110606040be8259056221ac176822301a2097c12c92950ffd21ae12c8593000a06040c1886b111b198c9ae486b84b213fc19482db0d190ac6435825901a20ac23bfc77f190521ae2c98883030205f412c8223065a0ca445c8c2510d519de33b888302fe06040be8259111a0c944488c44911b05f49a388e31172223446286f911521f0404e93531825238e5f98170918b0c8444686f90f82350a44fd33f11592236260818102fa215c6798087202e21aa33bc88304b2226c1ae8183252a01dc011888d0cee27f419682c891370b6c44688009123031c111488391221ff227fc51f0a2a06040be822309fe4e6a014c029254242da43fc539004921e660d802e8fe706040be87f290e70d241338c1a90d30c4c9fe486586720cd4432425782fe060412b47f78296198c60647f38b6208aa1adc2ed030205f41ad91688fb720143e988150fe620321adc51f0a36091406787db04d209cc1b1825906b60d4c3fb8804907f0c4c25f81548fef0cc40be87ff0fa6206c26a8cf70f9e1b441af9395061e2064400867927611a5e2e18ff886b7147c28a835b0d2e10641e786a30b651fce20f910e8fb709cc1b1833104b20d640b686b70cf2201440a831327fa03ac1a582a08da7049435b468d859221aa2bac7730ec90c06378877b0ec90b26164830105b6220a180c2db10e60a847f68f5f0de221e43bd82d9095221a42678bef0fb50b2609288f710fe4cfc4714125859211ec164830117920ca42ba812506261a3441f835e8d1b096414988188aeb0c045e4832905da0a2c164817d0aea09543f988430da60964149868c8fe70b241808bc905da0ca43f9857586ba0c040be86a90aea1b4c46283330fee2fbc44f47f38f1a0c0426b817d04aa1fcc36982590526302c40647f39816239a092c33706720ccc3f988fd024a226a473c8dd0f1a210a462c17d0da62312451c6a904a920b63ff833527e11a3640087fd06522f3a1a5c18302fa4592164c2c90d52136c90b816d0d1a0c045e48329098220b41ae93f10695225e32082aa887f109c21f483f8e761bc494088e68d1b0b2435482c90a6a0b6444d42c986022f2419482c9114623c441f84d105b2206444d88970c2a0ce4149868d04b23fba451c2c906022f24194817d0da60964149816d05b21f4c45188028aeb05fc0c082590f0615d2369c4c126fe4e542fd873b0da60aaa164c30117920bb40bf80150032060c16c82c9113d231626093f1118a2f3e0c1817d13eb0a9c2a582a49147135419c84c1062605fc0c1926f11460bb430a91fc9197055495486ee914705fc0c1817d11452316194884291470b3c165810905da057c15286fd01d64bfa164c2c902da04aa100c7390e761cb4378820127ad225e0bf8bf9059d224612c8292911b0ca45e4488b8c924c72443c6f1243d21be0bf818306a60b2a423c4cf214d156e0a5855a907703349709222906b02f460b412586a205fc0c18125181120b619b83330fbd209e266868e90470e4420347958cc207bc2e182ba895311cc2544633896a40f22adc66506b2408a150c0f5179d0a4e94a931d005e05fc0c0817d052619241508575019609341aa863285434c742c082930c9e19243219295005e05fc0c080150032032c15087950252156c0b68167056a09341868f4510461084451900527fa03d44624823805e0b6445a4795a63a0a4c3218649252a032c1508bf9005e05fc0c1817d05962fbc319d3b1060205c22adc015003205f40948827111a05b444b842108ee14aa150c02f02fe06040c1817d059e013444588270cee0a9c9d8832b049a226c42481ef0ab50a4e98e8581252a00bc0bf818102fa032c14982a10aea09345e893b10ced0a8698e92950b020a4c017851f0a2a05fc0c182a10b6a16dc2638681236e0bb433b82cb0c564232150d31d252a1604149802f002200640be82a10c664e9433bc7950ced18ce98e864702fe43dc16742a1a63a4a542c0829301a200bc32a82a103be20b2150d31d0b02145400883910caa4c742c0818302fa101c150886f178e1ae433f863302e2466484642a19f1a3c647b68f731efa0e9c738429381960344017851f0a2a05fc0088181030605f4326863f05262f2430682a105da16d41c8824d0596101c2ba834b10de3a6478c8f6d1ee63df41d3919a869720a416c8826852717ec00a8133005e05fc0c1830102e22f349a385750696198c14982ed059618ce5eb87950c650a4e28f851b268e174c00c801101fa06040c1817d06160d4415a88691092227c2e182928697147c28d93470ba600bc2ba85150b6a0cbc41188210696)) (q (ReplayFast.packedGroup 6 0x3c3c6dc8e4b1c1e013c08b8819003e0e941db85831e79007e03e801f07b61f4412c817300da1b5c36a880f0dbe1af48bc809301de0abc055411782fa05fc78781651c96383c03e81171e8623c466280190a42131c894906917e620542108809072a10bc20983f8830703540c18201102a05bc40282790fe60492100c1830ffe035400a82590a3e14541008257103241ec402836106ce09d461885b52251095e0c180150cc61c1c13c836106ce0bcc8114201896e1ffc06b87390e761f0c37894091036080440c870704f21ff41b3831d10d605540a08bfa84033ffc378874324d60a6472287fd01d620042fd834a8307005412c826904de414c3fe880510360c4419c835f0e7208040c18814840305b425287d2830709bc40282690ffa0c4412c801520a6206c19c835f0e763ffc3a18819098e1bc433084b71fda080414891b7100100561b680d5065e0d6c26383cf2252060c402826d04ae060c402835b065e131c83480d7019e146c28f8245079e00542ad4183865e0d6c2639069079e035c28f851b002a060c2508245019e156e9dd83bd266112860c1826d06b60cbc2639129079e095e06786630cf6408c250814b0a3e146c20c85d30d4a05c20c1c35b065e131c894867b06d2198c12c851b0a2a05fc0c08521030609e43fe80bf187a0c4440d833906be1ce412b8e0d265a052c3e94257817e30f440d8339065e0d6c1b487fd062209641af87390f86147c28d824506aa0d3c12b913b1006486c4084369813a1fca1adc32f04b20d6c1b4826904e620143ff83350ab6164c40c880509821c2a2adc09d030205f461c822a86d30d6c1b4826d017e30f4369880486d30d6c13c832f0a2a147c2da80d701aa1454008840706c70e442c0933086b70cbc12c851f0a2a09bc13b827506d20d8c3fe88190ffe16d4618859d063e07bc8948c13010e43ba197c36d06b6035c12c817d0bd21f5c2d1812506261adc421855b04f20cbc3c7882110ba2ff415580eb27f91f5e139889b100917a61ad82590bd209cc46a45e986b617a42d181250d6e210c42e45a384b2201445a826d0b4517a61ad825909d212dc35b85e910861e3c3eb888f1152236419993f08faf12cc3ed83130fb2107c7ec8edb0fad0d6e351835a908702fc61e482985b2200a410c17f02fa474a1adc35b188e31240b6825910ba2084421884b115209f44144843862621941af48218e721f0c4108c4b11ba50244294821908650244104c4ba5161cea624c25904da4ea2623c6af02e11f6e414827d10950d6e1ad818102fa0cb48b4435b84b2147c28a8181030616cc2db827506b609a4139888d0ffe20140a5833506261f6c3e986a506be206c39c8c458f86489246ac805024a1f6a3f5c17f0fd51f6619a83370fb122d641480911151168e4258829117222a40f7831f0b4643bc3bb485d8a3e146c28a8521116a3b3446a87ab10b91fbe25e870a8fd73d8c7ad8e1304160fa441847df82ca383c1f48f4084af0f3c66c82571a121fbc3ef87eb0c2e4eca61ec17f03020d5c9314c3986520b22618c4970932408a60dc32921892ffe25a870a979f1ac419384228d33131c34241c5a3d2071434c49b1833644ca005c05100fa002a47ec5410ac64a42437c06910dd1ca62fd905083bf19540ef865a8df7003c006812e8a0300dc8ce44838abe15040ed8582861f0cdc9f9848327e10a1e0a691fb060901261a78269249e07c412681bf009250444d882870b7e30345e8830f060a0c2c19286fb02da305c39488fd0a0213045e789c5139e273419c846d239d2f3e26082db19e627b418089ea91fb274c50a8a1111ef0c0490f45018a0227ba394ce090df70d3c134924f03e209340df828700920c3c182830b064a50444d88c0d17a21bec48489c5240227bc4f8834509aa130407993f522722ffc4f546fb869e09a492781f1049a50444d88c0d17a21bec280920104d20d3c92781f1049a50440df82870b7e1ca47fc8fc90dde04dc9354729869e09a492781f1049a50444d88bd105b6274a37dc34f04d2493c0f8824d282226c413481f117a20b6c482449f8dde04dc0aa430f869e09a492781f1049a06fc143804923f605341858325013a021ca0889b1181a2f44187849f0a030b6c4e8449f861e213c2cd845385b62722187c9ef13ce06ce2cd884e80930d3c134924f05ea199c37d941103e209345e484530b2626c46068bd1009206ca131d2cf185506ce043849f0366064c5e78169109e2452024c2f5069e199c37d808704d22f24334941103e20934865854508a6164c332924f136206fc14385bf181a2f4402481b3061e064c0758bcf059a1854131884f142d098e19b84d50d221f1c37881508367213c4e8404984d219940ff822f0092274c4e89311138901260c981b30a0203445e782630e5241bc02488f7027623f2143c34f05de0a1414391fb0df530361a781f1049a06fc331832d181a47ec0a69318981b0cb4331834f03e20c1483f86fa93630ca44d84c0986261ab25fcc4df0c461a8c1ab869c93fb4ef470a43d588ce0f5210fc021043d140628089fc81a700840694bef897650925ebc14b234d0b0617b82c091230d3c448484984ba2122437c02122fd1fce19687f28f1f1894437464b89c21e3a179c2f30c952f4e1a3907c979f00ec86e430785f20c1a29ac6a90a6901562a080549793) (q (ReplayFast.packedGroup 6 0x323446f86610e621dac39787cd0e7e1bbc37e8cf724e6055c0b0917d012519b626a8c8d11bd18b625d88d08873171c31684c1066e171c34d859b087219b446f44398d3e0cdc9f885c70d36166c419831506e2097c395903d0e7617ec3788fff02aa234466484390d5221c44628fa68d3f0cdc9f885c70d36166c384469b866e4fc41ba837323e21c2c26a825f0d361a7c46f870990aa4804419469f86e20dcc20e87148d3721444679201105d18b61b883730fca1f9c20e862e8b8f171c0b687090c5a1ae43fa462d8d36171c3b1816d0ff20ce438484c10c5a13443f687e901ea0b6483a87e10d3e1f523b1c69b0b8e05b429a82d90fc11d4e36f88e88e2f3f3416d87dc8e13171c34d84650e071b7c3f446d3862a12f436946df86e20dd42cbc4bb01ea165c94046d78f4e1cea36ac27f23311b4e2cd87531a851a6e0b785c702da1f8a346c4c106e20dd407a859718ad0d8613483608b8f171c35785c7098a1a0e23f91628b8f0e54341869b0b8e1a3447a88e118ae1bc439d905310b605bc39588b08d1b197c1ba837309a6044434688ed09821dac35a86ef067a14d4369468d89a60dd41b9846b0f6e1a32341c3950b8e197c1ba837309aa1a0c08888e109721dac3778c568d0713541a2869b08fe171c32f86830d691b4e62b88928d6b0dd41b9848f0e06057a2e3c5c7072a23ca2e3c69b08fe458c26984af11d211ac2d185c70ec51a6e34d86a911fe13541ca88f30d6a22ec9e486ff0d96168c23588e88d371ad4354869b09aa134c47a847f117e23b407a82d920ea228440e869f8bf618ac5f6469b8d52197c1ba837309820c843b5872f0dde1ed437e926b19e619cc85385fb0d3604dc977815f066e22fa34dc0eb026e4bbc4448d6111411a363b185a28d0712bc8b1467b8b2631da33bc3370a1214143e386fd18be45740af466d89aa18b231ac59b182518be2cd87148c5b197c1ba8373091e1cc48f886d10f9a4e542ec868e8c43136c35484fc8be70dd408cc11908921da43818d4a8bd303d421e45c789a6168c3b487030ab60b9c60145a386ea044422445998646433a098c32b0c1a04c2127c34f036e093c17f91368ae72ed45df933f1635156e1b983750e5d15561a792328aa70c8463f454f8b4a006a0d7c473199206bc3df84890ee612a2299c0630f71148e26286848a434e344fe451f94ce28cc99f8a6c8a3709945e845158af2063c7f9869f178a07d4303801a84d70d3c13592328a033fac0ab44f398ae13ae2398cde86b70d3419384c706b512860a28d9288471cfc3b987390f860ce426684b5185a2ffa1f4c16d12f90f96355869a86d31aa4a0643678b361fba1b1c0f301ea2bda0e7c1cf0a0100460088bce86c30044606428780220a1a1adc0110a9d098e008826286970044275432f802219b2179c0110c590b260088552857f004438442b1802215ca157c01121250a8e00893008543004431742998022381a149c01105450a4600885f284af0044310422580224b3a10fc0111105082e00884228403004447341b180224b420d2c0110b8d06260089270830700444714181802248720bfc0110ced030e00880c282fb00448a64173802218d209ac0110a6504960088d18822f004492540b1802247ea027c0110161009600886828037004429140198022006a00ac21f0349004608b8015004a0a4c0088181003205f402781252032088c07e832d0d1a04d400a817d26ee3a7a09ac0250302005414981252032013c0be8223065a1a34008801901fa045c44582a105923a7445c85fd1159049600a81250049013e012801502fe05f40d8804e824b05fc0be81b0822f0054012829303fe04d2017c6231ae500960178805004a00540b98819024a20549d593470ffe0cd408b882d0ff905ce0178805004a060433182db10020cac6a78828805f05f400a802f064a06041128593004a1fdc40c852f009d009600a81730cc60094402802f10f221cc1b48331069a1ffc0b7880d10362054259841f230d00960c187d3004a206c26a8313066e00540bf835f0e723fec3e1883b0d1e170c3ff402582e60c4c3e98337002a05fc0c1835f0e723fec5f986a3004a20547a6880309e60afc6a58f970c4620420c1c261026900961a9802482e705cc402812502e105ce40c8015030205f4017804f064a021c1128593109d045e18a801502fa07fc09a835f206a1cea027c015030205f48b0802e804b1c6c31291ab0561007e048904919b9005628f8515002a035c06a80cf003e09dc139826d02e6009408b85b6804b09640bf817d080e013c0c488a91062214c188833506be1ce439180251ec6060c7a0402583de16642eb823d0402082c6dc80251e4908067078d8b10fe388a0c4c40702fa1f7c3f5818307d20f9471141839ce637cc71a8fb300a615520b9c01f0a2a035c0088362822f447c834406d80fa00a2027ce2b02ca39a47d08fcb00fa14e41058d3d0051007e06b80150a361454008801f009e0e3c2c188091f5a37b47e283b11bbd013e00a80d5003e013c40680cf01ae09640bf83a500da205420f8f5b1c5639a46ef871700a601f467f86d70daa41bc8bc8189015217ac267877e80db007c406825902da05bc3e98805066e3b6c44d87fc809f203428a801102fa059470783e707263c9200fc0cf01aa035c00a851b0a2a05fc0be818302ca) (ReplayFast.packedGroup 6 0x1c00f869b24f603d42f9437186b60d64003801f096e0dd41f786770ef21dec3b086f10eb633cc1b88875115e238416c84cb088e224c22486150c59069e00388bb0626174492e886080071cfc3b9873b0de20d6c00383ef216a1a8c21c8321000649ec4574003803e12dc1ad873f0ee60fbc85a86a308721cec37888571ffe39142858509000614142818507052e33cc0048743034d123e0ce8d368873001c45d829711d10fbe003801f0cee3064470829711610dce20b84a686b7001c38342e78e9e006a003c69f02d60d6c00f84b706ea0dcc00384390cbe3c8426582e709fe1fb21adc00708721ad434688ec800f123c34f835b091e1a9c34f801f096e001c1ba83731e42171c6ab83bb09fe12021adc2e7003e0d6c278877b0eb60dc40b587e886e30dc400f435b89920d6c173816b07de1f9a247c2e70d6a05ac3fc443988720b9e00f84b7099e187424787090c0213b432f82e70ef21dec9208ffb0de2042433f88bb022233cc85388f3110a227431b940a891f187400f84cf0d6a12dc1ba837311fe197c190848f0e62156c37c87bf0ef639143d988ec8e0f001c0b8461d8c3a007c26781590d6a12dc00387090c0213b4170877b0de205c427f927b11d919fe0ac8007221115261968707071649d42a4867e8e13056400381710d3f1ad434f801e8c3b007c33b801f096e180426782e722061ad400f84b711ea18743519003178e171c6ab83bb0f451b4e23286d28dbf18aca0546b5803e12dc1ba83730cc21334790847708e6231c1ba8373003e133425b86611e420e5433b466d828a3fb21b8c0f506e11876470887b003e4c1407d85f38de61d741b843f18c4e187400d4297803e11cc36f401f800e239400f88b70dbe11ac477829705b60b6444086d511310a5e0038171003f001c47280070976007c47d8661052e1bbc0b587f109aa0d141f88c570d6a20f447c810f04ea4dc444c4297800e007c47d866d0e2d007e003829711f21a8c3848007003e23bc3ac87f109a6239423585f28eb3001c14b88f90d462f3430d835904ae060482988d7249a217c13e883c803f001c00f82970d4623e23a7c4291e09007e31184df000e1a7436382f705da0d341ab88b710be1d3c003829711f21a0424984c70bf2235c33f8007052e23e42c9801f107a16b4197474f800e188c26f869d069a22dc38d88990d8e0a5c47c82d50312220238ac5ad0d090a5e0038715116e0a5c3ac88d725ce1d3a3acc297000e1d6442f8e090f1a20f23acc0070e2a22dc2608753866a166c12f870a852f001c3f88715116e0a5c26988ef24721d3e42f872b0e761bc4935800701ea239214bc0070e2a22dc260837306ea197c3b586ef24d60cdc3da87390642455c33a835f0bf60a5c2c982592362220441e8bc1102d1c56260865f000e0dd41b984ff11de05ac3f884d30e5e1bf400384ff11de1aac85d87148e2f05ac3f847159a962262336c37506e619843364709a1762262381c4e1022e05a2369c49d1a111a7e239846d11da13fc470469b88e622ba33bc46d08e623821b8c37106ea12c421e462d84fe04241664009883e0022300c37506e6133c79045e98a9247822e3c37106ea0dcc6958f20893f138c1ad443b80ba4ee485e443982d61fd21f7c007083e1fc2083c0bd094d001e0b7843907de001c45885c7114a11a41b88375097603d421e87590ebe3fec37c843b117e315c9f68155117620ac16f84c50d4a041c60187e288770dd41b9866109a21daa21cc00702de22ba201c6a520a50fbe23d83ee87e30dd41b984bb21524fb21f7c00702de0fbc45f88af000e171c452837106ea03d423a84bb087a1d7c37c8c57191a22ea1f7c0070b8e05bc4528403115610740b78007080622ac330837106ea0dcc0b687e3097e13543b6876b0ea21bbc1f783f119ba33cc2c98087105621b42dd88068807001c2e3816f114a0dc41ba816d0fc6135420188af0eb212ec23a85e88127129421d400782da10e400386210125001e00384c30cee1a7a21cc46508f610e43814093893e171c049449f800e18b434f862d0c02127a21cc4390dbe2382300c4a50e720b6c93986010ea63f3435787071049127e24f862d82da001c2e386770c5a1a6a33bc5c7098619dc461462d8c02171c23286d309ae13f4357862c8da7119400385c70da618045ed88f308de2332300c4d50cc20dd41b984c10ed6180437792808233134c08c46d3918611bc469469f8dbe234234dc69b0fd119de23a88d08c030c541b983750cc21cc43df867306721cbc37e85090a06300c16d8677228e180234dc4750fc919b626a876a8c5f0e341c5800d2771168e3b7843c893f05b4381400986e20dcc3694007801205641ed800708ca1b7c21c847b11c110e626985a321324f22004c5c7087200240b687170fe910e620e816d0fc900261b883730c5d001e21c80070b8e002424f862d919a23a423a8752893f13542e38c8d0127233c47684750dbd00260048c8d11d21b5c189833724e60d7c420825f24022182004c09311fe198400440938012198447686d70b8e233c20e8313066e49cc1af884504b2097c43380931ff60584051836111420b547e68888812712fc1b883730dde1d3c0ab930507de021c88d8888801312fc189833706ea0dcc3b5849f0d69001e19b84390012001c001837506e6236c189862d0cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c05e8c1726de0b645aa45eb81160b0c2f5802f0b7e1cac004873f0ee613c4366c47708e60e545c045eb817a0d6443a8117005e16fc2e285cb05b60c4c19a825f06be21a439e80eb01ea1b3458785eb065221840cd8805855a164c68e42c381160b0c55884f3155504365b48b7f16e22964266810c85870b0c045905f10e22012161c08b10f60b0c3f384f10ef61bc443c42c3817a129c0848c1703960b0a43dcb6909e62d8a161c2c30fce1c5427847e7872a4f8238ac77b1ffe18d2161cb7108e613c493e877d15e21bb443d408b85861f9c04580bd182e226c38a489d8502026407f489b899a12dc277877b0de24a04439c2d915391c5605e8c1706770b6455242c381161f9c25b80bd182e4dbc19a82d904be2d2407a886882274eb49d78233046a1ba4726410d89660b0a045c7e701162aa455984b3099a13bc3bd86f111362aa42598ab3099a13bc3bd86f119e62a1c3068aab17de021c45289b48117022c3f384b710e609f438a408b8fce022c25b810d10e249f2086d36f15e5022e3f380bd182e4e6444e833b10e213c43bd86f111563c3417b88a9022604340458715a6de2daa045d39924ca02f438a8159117a2dcc07a8bef0116023c35e86e5015238e41ca86bf16c20de472c48a989e21dec378832d1152021c0a98eef1dea03ac9d048ab823a048c05888a98c1a4dbc4f888a584e6205238acc050b7e464c38a818291432dcc07a814900d627c413980d8913b4dbc595489b99ba287244cccdd19e628ba449c2d91509223e58e86d516a9222e19487a691130c4c3f8ccf30fe1221619a825b2575220e9408a7691034a046798a8c90ff0c4c2ad487b96e203d40a4806b23f227ba43cd37919ba49ec529487586b2026404a80c70e050b0e04882c290e74dbc52d487188e64dbc5b9486d81ea2baa435c77309e2219e2398ba090cb166c5414861a4ca183c00d434ba1c20d2a3d3cfff0f4d18c6192827f0b3243c486a81270c6246fa42fc037006a15848e5485d86424cea3d3d1b30f4d216e2e18cb690b3170c8fb48558bc63f2a2c3c5870abe174a429c085136208aa02fc05f20b921460a28d9687af199460841179e1a047438183d7022d212e29d930c87b30f64042484589be3b1a421c98727ee2d02420c79b278120f662d8a169077063c2b09018906707cc0424831a62e08a2417c587030520b63338639179120ae13381f1064a46ec63b44a1a012051c25048298a1e43f2412cdc7027e368a410cf75103a3efc2ee8fc6903b17642f18fc09037053483648199fba089a40bc5891a1120560c78f292031204674b81371db1203e48b936f120520361148547044520263b886388fbb44842e986390fb9201e1dc83ad1b9103062e580c0900b12dc278877b0de220149b78aab18ae2ac2402cb7318ae2dfa401c41f26dd1d163a284a8900318349638d508fff0ca480947fd84fe18ac1a792c9237d1fe60ce832e8fef1a745e347f581ea2e823f9c19d0c1e15f47d847f1a4f62c423f7c969260a25123f6c0f3125d1fae58e9305176d1fa65ac930515cd001e22a80068fcf1a8c85a47e596c22bcc23b927c8fc7255c16a89468fc311cc4ba440f881e113a3efc14d25791c56196860b0e291f760fa82288d27133c34943cb824e047c00c42d387960b4a34acf2904450b4e13f82d28c7316bc2d4801a8c6318e4318869484cb07c413282228f0310143c084088fb718f4154429b80420a6a08bc123022e435404245778aee15f400d47d988ee11cc5c641af85b20b6c57240f781ee06ba3ebc1f504551f561ca8b568d13185434482508207004c00681028fa70d34316450b8a160932280c3130a011f4609a93ea8f6f12a45cd47b381ce4aca34ec5ad0b4e006a247c60d1a41060627181810d3a112c2d7860f091d17fe2898f1e83bf19540ef85ff0cb50aee2e181ef05761ed23c4c74321da1e223d3c6f11fed1e8e108821706151e5e53d878fa7da2eba3c5c2d9148d1dd61aa814b03e20ca46f8877500351dc6333907e8c370ce419b89948a1b17b430c87710a190dce1b990628017186c1c840038006002a3bfc0030f151436001850c8d87000c36146bd80061af23b7c337066a24ea3b6cccd23e641aa3b5c0f301ea2c2a3b4c0230829123623a848c8ec70f3c86b84ad06ee2faa3afc33d021e1d6607a91388e63130c38bc47f0c411c2635490528e0f1a6c27846dd85b6273235ac2d9153d04be83c900d025d0186133806086370c6c99d469f99e62b7a34dc47317611a3623989888cff042430a940b151d19de98987788c6f502c9e38bd28c5b138c0c0461d8d4649340c0461b801e10ba0c0c69d0c360602300c329031e09fc4fa45f38672097c7f88cf68b8f1cec395450b81ca142a211c25f08461caa2adc25f066a428a285c065025d14261908553275e17649d6450784fe4e7a282c051014a140e3788fff00060c84260926b02ae350c06e80270db9111e191827f18b6069a21cc60d0d6243421f7c27f226d0dd61d18373802610ba1b8c42327290d6e87f8c82852f0bb47e441a78dfa1f1c62f92ef0c2a0424a05401f868e5052004c31504be1e5a003c3731ae5000e00386b5000622fc14b88ec80070d6c003801f00060dc431190b51ae61a8c0d38375115e1cac004885925ce23421bac29700060d6c1b890b50c4635cc35181a70642) (ReplayFast.packedGroup 6 0x4a7c82b82ff10f51f961aa80bb253e048c08e816b182e07c4134941101624b0c2df9019083e305c25988d911ba1f92275c2d9119a13ac5a448e185b2293246fd281148921ee400889888374eb420d80d900ee21ea46ec07701b12366266929d09de42ac56c42e586223b6c172820e91ab0ce49f948c7869e433a456c26d036e01dc99245538aa643e2364c66d0dde04fc364488399ba220c52d481999e6337451d455389fe154c004826f069222b4463899b0d624dc48888818918f09bc45688af899a09bc1a484b3118e1ac49b8911119061dec46a86f1115d2356259877b0de233cc46c8942918f235464180610ef6221c4a848ad89fe22b426783490966231c35893712222219c64148c789660d6c6418a830ef601843788cf3163922b61a493c3099e0d244568ffb20ce429c17f81f11f92231a456c4cf1159236e3bc877b1ff61bc485388cc91b3107c94e85bf232d235e2df93be91ab0d6c49548c786b6292a33bc26f0ced22be6798cdd1235154e2a98008915b1de4641455389fe19ac3c688ad115e24b4266841f103e154a457c8ad09fe19ac030885d099a236c0c68952915b0c844fd48ab821e0cf443848678ef21dec7fd86f1214e33cc57247f786421b02313d2650c1a1fdc31385630ca520664a982d712c5083e66e8091041d0df66798a32821712a481f93ec801320649cb810b001220641be84ff158d0df6085800902d6206449b8345072a2ad4455847717aa13c41be93f70c2a1dec0848a9b0de2502c90f8a8a903312dc40c800902d6042c43384ff130d219e40c8009021613fc433800909fe133c40c816b02164cd44218109068e18ac1ca91bf115a444c5844819896e0d0c085936f08420e5445747eb99e62a2a085c41f02151c563a28a768c631d441fa431b896618d446c410b872a042a089c473131d042e00481130c620c6c31880090216044c278816b0ef63ffc31a893e8c63044c2a484b3099e13bc3bd8fff0012042c08984ff0c6218d456b46318966042c089863111b212cc267871509dd18c625984cf09de1de43e18c5f0c2a3fec97781090012042c089940b0966133c277877b1ffe18d4469431b82d611dc49a4113801213fc08984b326de1f62089c009021613c43bd831b02263ffc27f816b11a10c6e18d800909fe042c318832309e21dec7ff86f10966044c66e88d71826235413a88648c6312cc08993f7118d0c6e278877b0de2002427f810b068e05ac318831b11ba444413a88ba8637002425993350636042413b8c0f22cd18c6004810b02d613c43bd86f109fe008c3f588dd06da18ac1a391bf023e049c13f832302d613fc45d90e5050e02c440c819b0c612376278877b1ffe12cc9b788db93364d044a947eb80120db418dc009068e18ac25993350212459ca0584f1099e042c3bd86f109fe4dbc3f582cd050a0bfc17784f10ef63ffc3bb88db063628f246dcc0f00d202c49068ce091b34fdc55148d7a7ee2d5246ac4b30de21e9c9fb88cc91a749f454948d18c6a266a45ec065025122ee46188c4916f15ac80748638c6a2452426d27d12a1207e2cd859f1255042e1ca88b70966042c3ec88030a9311dc2398ab68217107c0048395116e05ac085886302d612cc2a48275103e4fdc4be898f24fa12344a980870c1a205448b481f864e1ac479c8b37169249f42468ae5010e183440a89e28a9305ac278877b0de21de47fd84b3118a133c1a093f702be0424466862b26e209dc60782ce8217042c089c4b326dd042e0b5811304ea042a089c11309e21de47fd86b1064e3ce445e810b0a920de47d04113822624d2085c4f10ef61bc43bc8ffb11864bbc066810b19ba22ec40f808f0005044e55b884d0225233e93e8952919b337452648c7a4fa2b92462ccdd1259230e25984cd26de0d6c48c48bf928228ac267835a90c725044318113159d22f649c9195153922ee5f78a2291732a949fb8940916f13fc004460b884225ca2d0c1372185002687c85a10c16002405e8c17072a108416c8b2c903b0b6416d8adc802b151c00a460b87b6182a1a5d12106950a762f2881c800f115c003429b853a0a6a30ec4e30c3916661a38598916b11ac9ac443b877e10ea28dc1f10a3521be635886e814f0d3c05342b1869e0ac2458c1dd11f90f8635183e085d3197c174407f85f601fa157c329055d0afe35182be915f2e042e1847327bd22b62108b869157108455a48a98146126c64348a5866a0cdc49b489b85b62bfa43dc2db05b22b6a43cc33506720cdc4a046d3899e1f1c37e877b18be488c97780cd09da18542df810901461b4a43ac0b5003121c607991388c17107c00445a18012108420f87d48b2b337452d42bf8c160afa286c5950b421432435c59b26d11cf606e80028d2711cc4c645eb8b362ffa004c00921f10b0e2cd85528227133c25984ef0ef61bc43bc8ffb17de49ec04782df0d26057c0858002811733cc4a24009858602f460b80090116044c279887282270b645514009858617ac004873d017a305c18a84b5022613cc53b87ab17411cf639e80098bd60b0c04584b710d600bc2df83350e564fc4004873f0ee613c423b839514b921ae05e8c1710d6221416c8a4a90d71cec39f86f10ee613c423b8395170a337453145eb858617ac43884b726de0cd412f872b17fe1cfc2cd886a90e317ac39ec08b096e)) (q (ReplayFast.packedGroup 6 0x164c9e2450d821a002428682db0aa612cc2368cb30c2e156418984b30672473c2df8cb30c2a1334356825904c212cc516899f083e4dbc2aa8a188ab30c4c26684b308da0ce435682591966185c8e785bf18521dec37886c9107e1564a0b8803110115662598943120a107c9b7934b0fd9154e16d8339099a12cc20f936f19064eb454787790f0a16fc05f8ffb0da24fcc51b836103e209a456f9057214e2532286c10d09660024286846d196630a430a86170ef63ffc16d85530ab2107c9b78a93178627422acc4b318521dec7ff886a8a1b107c26684b320aa13bc9d685590ef63ffc16d8877162a0c5416c86750a1a19ca450cd4f0b164194794486783e2416497542e1887a0b8460047678c2e1d9a3bed36f14511b969e8860d255d1af666e8a248d13495c3bc43f784da06dc3448f7686b71af4372410d89660024274810d07ee49145bc81710eca11b420f835b0ef61df48898a5b0de23ffc3768af30c6a2dfc33f8b2b022a183443380cf01aa2282433c9f1101f063c40a91bd055519fe331832902960d4413f8d4f21e207cc30690e525e2049411291be87ef0024259816b279a0fdc23684ed0ef61bc433f880f10ce018446d88c490cf1dec3788cf310ce254a407c16b09664f341fb846d09da1dec7ff86f111721a3c20f88cf118a234413a8439031e203a33fc4b3279a0fdc23684ed0ef61bc46798cdd1ffe19fc117863511b209bc9b8467f89664f341fb846d09da1dec378841f0cfe22fc34788ba8cff12cc9e683f708da13b43bd86f104ea19fc4a0910305be49ec567467f89664f3423684ed0ef63ffc347937111a10fde9e6899519060d6c3bc877b14fa3fec7ff8275214e18d45a7937117790436259800909d213341fb8171029619fc23684ed0ef21dec3e186f11ffe30cc08693cf19e6107c9b7863515b22a5c5948355017607c41348f0d0cc604ba457c61104c5043625984cd08da13b43bd8fff0de2052c67988af0176107c31a88c3021a2264466c663065609fc6a781f7119a098a461c36102fb05f457848af8966133423684ed0ef61bc46798cdd06a23ffc0a5841f26de18d45438ab1143a0ca413f888d017a3c340f988cd044919fe26684b3083e320c9b7835b0ef62ab452a8fff06aa02ec31a941116ee16fc1b0929d16490fde26684b302d60fdc23686c909da1de43bd87c31ffe30cc33f841f26de18d445789308cff12cc266846d09da1dec7ff86c90c6a22bc25984cd08da13b43bd8fff0d9218d420f936f118624fc33bc27526e10fde0b584cd096619dc1fb8473083e320c9b7835b0ef21dec7fd8fff159218d44578bf7214e291a33bc16b099a12cc33f8c8306b61dec33b89270de20184389467f899a12cc20f8c8326de1de43bd893b1ff61bc47f492ef19e619fa097d2cb025d236658e8ad700c22a0a42ec4b310ba043c20f880a87ef12cc46c866b07ee107c9b788af12750fde25984ed0ef21f0c1a293f72486488c05185bf083e4dbc1ad8a9f07ee291a46cc4b309da1dec7ff885d27ee1f5242ec85d16991f5631a89928e2733cc4a646cd80e20362364c34522051a3e1a091028c171e9c5de430982fa0c2415744f1884213c2161c2d9167d002600488d90176305c34782c30c161b243668bf911cd1b3605d8c170d9a1c4c199923916811c4e25b9239175a4fc453746cd86aa02ec94f8123023a305c0f8826901624b0c80c923911c51b2634788d9001202ec60b82c311d21b3438945a1896e133c19b86c909da1684920468f80120b0c30588e517f22dac3ea896706aa02ec60b929f023a048c347810a8fab2fe425b80bf02160d8459093f708ee1f52472c60b058600244778b69099a2392347c2690d1d23be91c8b6a91db33cc57448e98ef61bc494082d91671042e5b58a5116c6133408548e785b22d02472c74516c51a3e590833f099a07c4a0880b1258616fc80c868f15d2221e44387c691c72dac5a082d51611236630590f890f71ac48db460b82d6182a3a5c0a71349182e00482c309fe182c4c384ff099e09bc3a584a917411d2e26787790ef63fec37890a7243e2d045849371064609fc62d8bac8c170b0c004826f017e21ec46c874b072a182a3a5c959096e1334137834909de4a743bc877b0b7e3fec3788fff28221d2c2ca874322221ac44c248d9899a4dc44c2874512fd21ee00482c3069209bc05f84b710f6236421086d30de23ffc47185bf28220e5452e93c30e864fb45cf48e39ff2043c1ca8b2c91b321ec25b84cd069213bc5fb87790ef63fec7ff90a70e961d0c9e18b3e90f712dc266937126261de43da84a909da11dc1ca8b9f26221d0c52e47e592464fb44bf474b9246429c5214631a43e2b722caccf312910b962cf826105c9154e4358ae285870b0c2a9800901761d2a275c63515e1106e0ca81ea8587107c00485530586106c05d8c1709d602ec60b84b3099a13bc3bd86f12502337416c8a4488370d5405d929f0246047460b84b303e209a4a0880b1258616fc80c841b0176305c0f8826906aa4a7c08e812301624b0c80c81ae8587107c00485530fca05ac25982c314b616542cf835b012218c437a42c38012154c3f2816b09661334277877b0de20b0c0868cdd10f5233630692f090f712cc0b580bb182e1334277877b0de24f3c94e85bf10f609b44d0487b82d6226419583550176) (q (ReplayFast.packedGroup 6 0x154c265846d09da1de43bd8ffb0de21d6c7ff93c9038a0f841708e0907e90b8623684cb09660b821f0c4b30996107c43f42e185c22b320e2c4b309da071420f8d5f07c1154e9008ad1066a097c43480f5175d13ae045831509d6132c99d44eb80120434045920109d6107c2798ac889d712cc3a943f583e24e74043886304d240621f0c3130ab6234a169c14b183605cc79442af8652353a0e2c77b0de233cc083c2d915c5022e0458009020e071425984cb08da13b43bd86f119ba12cc265846d09da1dec3ad86f10ef20b8452941c5896629541698cdc820f05ac08681070116071415786a708da0d3420f911120062f1c12c84910b26484c2df8e8886370c8c0968e1d04fe063497942af821a16e41a686ab222209bc157881f083e3f2a157d0bb06350716083810d055e1a9c1a6800902624444801812d04ee09bc248841f038a41844ee42af821a002479f84ea825f02fc13681b72479041e04584b30012041c0b5812f09660abc52a82d38dea1bc404887510ef6107c641859f07e9041e274810702e104be265846d09da1dec3788898820f022c0868009025e041a0c6c2771e7104be259846d099613b43bd875b0de21de466e82e119e628d2083c1070d4e138c82993230d3e133c493827d1275041e259818d099e320c3bd86f11ffe18d440c408b85a6022c2a9810d0966002487c835907c21c1c265846d09da1dec7ff8107025e09cc399421184221582097c359029619942aa81f1017604ba2aac35907c20ca40e5877d031e15521f0c3290cca1a8c3068bc7249a169c1f0477d89661c1c265846d09da1dec7ff87338c6a27ba389c0cf094d1c1e4078b768aab47340f0455384ea04341a6832906de1aac08644eb8aa6264c20f84f31311022e169810d00121c1c25985550efa132c23681f106ae09a4276877b0de23ffc38993f70116052c05d84a7049a13ac032873311191df62598555099611b43be84ed0ef21dec3b086f11ffe1c4c08a84eb0d462f3430a901505ae2baa389d21f15b115562598aed164a0abc37786f91ff61f04423896b06b218742aa47078f321c1a34fc4b319061de43bd8ffb0de21a7c85387128e0f0b4c0868275231e00240868707063605ac259846d099613b43bd8fff083e18d4426431b896611b426584ed0ef63ffc347831a8e0f1c1c1a6861c8e0f154c0b5818d929a06343ea4553899e2172169c10d0cca13a42a9827f05a601845eb817085a71c1c2a9810d001220f40868131096611b426584ed0ef63ffc3bc827f06520b4c0b9875b0de20b845b888679ffe1bc46b342d3896618d44334173831e19941948d4f03e60d4c13f814b21e206740cd8173044a35cc16984a690cf2ac4347896e907b203c0988b76901f107c2798b6c8aa7154c3ccd2010219154e08684b30aa6132c23684ed0ef61bc47ff87070efa4854275477d899611b4276877b0de2487c3be4707891e04322a9c10d00121c1c2a9477d928a1a3c54344eba43e13aa170c42724f62fbc07a82e08e0f12cc0b58aed055e1be43e092150aab4d045bb45538aa6320c26484cf264625aa2a9c4b30ef61bc4157848f864a09d43558f38855f33cc576410d855e0434004848f0aa612cc265846d09da1dec378835d1105154e53e8cdd0de21dec20f8706891f12cc24781af0a1a132c23684ed0ef61bc4189927b0aa615541998b488aab0c4c276877b0de21ab416c82590c1a203c4f14553862613b43bd83290aa60ccc9ee8b5504d21e622a9c4ed0ef61ab416c82590aa62d52286c2d9169d123e247850d0966132c23685548d7b0ca40f8932b17ad155613f855509da1dec37888768aab13b43bd86f106523fb407582a5031e20f2286c5a1132a143433f8bbc8a1b107c2798bb0891f12cc24784cb08da13b43bd86f11111123e16d8b16818b0d540628866855f043424782af0aaa1432336c86b14511556259846d18521e143688cb30c2e0ce42aa93f3096630a43bd86f111bd156617f82f105511556259846d18521e14368833927e612cc2368c290ef61bc42ac84b308da32cc30a84cd0626107c99d877d178626b2247c2af021a002424785550e7e1dcc26684a90e761bc466e8a708aab0ce49f9878a891f14340868009091e1af433684cd0de2155235ec4b3196630a430a877b0de21af40538cdd135121de7f680eb2065200e512878d15a11d1e53d874514e10abe286810d0012200c1578877096611b4659861718521dec3788339239e16fc36488bf117207c41349057120e0c4c3a38156917322e44d948bf896622fa45cc2730c1a203a43bc4b3083e4eb49b785bf0d6a09a4a0b85a105b22572157c8030a1a043400484b3055e11b4614877b0de2156681980eb107d0abe33182af091f1334a0485590f990abe24789bb04d20abc4dd4803821a00244018339099a12cc45c846d0d9232cc61491cf0c2e1e142df86d1118621dc20f936f12c2505c55148c384b209cc9ca89e09173133443b82d91699200e286810d0012200c259846d18521e1436883391172230c12c831306bd230e259846d18521dec7ff86f10672473c2df86c904fe0ca445f88c3031e506415248c390c6505c4df48bf88da216a45dc7c3281122e62668876900713344018877862a4cea401c4b3083e4dbc5688a0f0fdb07c444845598ee6320a2aac77b1905154e7ff83150cea) (ReplayFast.packedGroup 6 0xf6c331827f1a9e40cc45083510daa4bc44208685178e29e48568a73092205a468a846b018e19141f6470785ca0d743d58a8105b628e4494870705b21e741f78a488f57442490a875b85b22922397c72f05b628e2397c27f0c1a0fbc97a4441817200621f1c4bf0eb61cbc1f1843d088211949844501897e14023cec2e513551c1e38383130be6135413e89288e0f1c1c513459183ea16423ccc35326a91e1619786a08bfb0c842fe9305204e4ac23beca5702f633742cf86f50ea20fce1ca8b5d083a4d9c1f947678b8a0624197874f85e61d3a3a9c1f324191d2e524827d154105ee0488a5682f305e40bd872c8e0f09f41728aae8d5b0c8426886c08d3f170c8d146898a6610622b0d01d26d1152e0c79019102a152c2b0467b84d24082336cf9b1f6a0ebc6ec46318626187626a85f28bd71aa423d86230e1d168e354923a86d3188c1b4459589a217ca211c277278500b62ca83f50216156c062808b0846132c01681150d46400c5e684af0c2a07143bc8761202a0b645b1402d88460fd4016808b16420c4c3b2877b0de249ec59c459587ea43e22adc423096e0fd4045855b0b2a0b645b44595838a1dec7ff86f10216022c16c88571826021c2c986890b76279a2adc08b005a0fd421184b7038a1dec7ff86f102162cfc59090871fda17ec07582ab13b2063c3a18a4288470fd4016808b0012108a1fac10b005a03140458009069a1aac0b59111096e09dc50081c50ef23fec486884713b1042e016808b00120fd40b5810b11ee207457443f587ea00b4004812d018a022c35185950b4604041be8e8287eb12dc1fa802d0116156c0e2877b0de205ac47682d90c61156e004808b005a0fd459d82d90ab5168e08a811112b1165659d82d716050fd6016808b001212dc1fa846d038a1dec378859527ee18c21facba5167626041fa8b02821717ac5b2402d818a00b490a810a86fb03cc07a8b00821700b408581310189042e0458009096e042c1be81c50ef21dec7fd86f119e6168a1becb650b422602085cf3f018900b625b800901160314085837d038a1e14368861d005a19ec5b48a050c4a0b4c053866c8cf71dec7ff867b0d121dec7ff87850da21d0c39586250e962882344c21914a119ee13f81730652219a016c61d096e002404580c502160df40e2877b0de233cc3c286d11ffe2ba45839369005a1cac3f593431391187608590f88b472ba49e4859486fb12dc5d28b650b4226041be8b030c4a35cc1698a6927e20cd42e88ac085a709fc0a582d3183607d48728607043d0df616d8b64821705ac25b80090116042c1be827f064607143bd86f10116316c4c2910305be49ec5cf437d896e0024045810b038a1dec7ff86f10b2a440c34782df0fd633cc0ab8b07010e086433a867b06f9042e5d2810b02d62602085c4cf0b45031604580c500122e9c0858b6b096e1d94189877b0de21fd40aa410b8012022c0628ba7021611b425b816b1085042e062808b0012042c30e8987174e12dc3b2877b0de233cc5848ba127da19fc537461d974e12dc3b291030ef60b7c378927b1741042e004808b018a2e9c5d684b5038a1dec3788fff1c8a49ac67985fb01d6358458440c58e0e042c045800908461a242428b2108da121419c84cd011612dc18986ad239e17cc13085bf15360314521448588da133419f86170d3e12145ec44238ece2d92085c75308da1c1c211808b0c3a0d443be832b04fe19fc08584b7100240dc659477d811612dc23681c50ef21dec3e186f111da32cc30a940908a62f0c3f5461d8c3a40cc07584b70d92071486189668c3b12dc364861d12cd1d4e3838423099a022c0048b650626168416d85f313022c0c4668ac08e0f05ac04580090e0e1d4c344c08b08da1334344848509621df434f89588efb486c59c46898d92071434489588ea713344c08b3b214e3fec3bc87b68e0f108c0458707096e1b240e287790ef61f0c37894090b2a24dc03087e48e0f022c00484b713024dc45cd826f08e621645604423a03600240458707084607143bc87c318661dec7ff86f108da1df43ce87990ea62c823cecb6925022e7a3cccfff0de2052ca0482190ea623b45548a5104fe4034194802110cd1df60b5870688472e940b58b6506720b6c211837127e22c0c560825914d20c243b3c2d916751d4e19c837126d217648e74707896e022c38386c9038a26143bc877b0f861bc47ff8c330b2a1d0c4ac89230e670ca43594707899a022c00485a3174913be26686ef0de21be43e1877b0f82488c98584ee8d3f30cc08a87668cdb29b44428ac48c3b0b6c4a445eb85b62c0a2dec7c90d9640522d1c7451735156e0b58b6487bf0f745f783e707be168a1eec6ef07ba1bca2aad0531561154e2de8ca3116e3502275c26f222112ce1a682752221107e08a811112a90fd626788aa87c3185c33743dd8eba0f72170c5fd247d0716265879c821b0984480408b85c20714045810d0966002418986a320a642ec1f084cb0eca1dec3788cdd05b2286c20f855a87c31e2c3d586b485c307140458313021a00241f084cb08da1d943bd86f11ffe337416c83f505c2357c99d8a4a87eb12cc19a825f0d590f861f088031abe0b643c5878d16990f8619a87ab04be17ac53d42e1896619b20e2c08b021a07141ae84e90c3a0d640b841c581160434259800909d6)))) (q (q (ReplayFast.packedGroup 6 0xaaa044c23d0111096e3638698847b10cc0164089805a08f404483350d3a096a350c1f31e0d1a7604e84b706520d7427480bd09ca45642b486b70d8e1d9c87087dd0ba616ec203849704b207d465f903d1a9e1ffc2fd8391077644841ca91430ca1096e5db92810de20b643bd888f0eca2ef211ec02d066a02f411e40a9896e0cd412d81ef110a21a439c873b0e4603b437890eb273a01f401380a8847b05dc2df928c811300b405e8089066a02f494685bf02ee2a0c11e8a7d047f3d7c53b423d8daa23820bbc4b7239e209c0a29288811312dc19a815904b607bc44288690e721cec39186f1273a009c04480ed015216fc946802c815308f411f817701511a4612f86768cff0e542a44677896e3022322d3e31599189e2548acc8c13131c8db418d862e0d040c6436d86da1824577813126922dea304c2db0c1209cc4e7460985b6182413689ce8c130b6c51c8a91066a04c41468b1885d30cdc83d87390e763fec0b0850502bd0a3e19b828d89824fc20c6c1ef0b3a197c147828d05d20632147c65f24320a3c96d820c871f0f841c7448b8e22190c6b943e187c2201c33643e1874e0ecc1da8dcc871f37846eb435b80860e3a038c07500e200620fec2730b7104c6098842303f90c6e06f90cc83fb0c6c0b5835b026207f418d867f23210d8604c8d7686b704c40fe818f04e61834794835a863704c40b88275063607f48eb83610c4e12cc888833113be244c50a8a0907c228321b0c275065a063c1b790d109160be430490190d3a034493491f886b74064671889d19dd0c6e098867702e107f618d835b0c8a2bbc1b081fc8c8b0d6c8088361826250841b04517817e06c4128435b8a2e4c7c28b90108153014c1ad80a88a2f145c3428645155e2bbc5b3896d01e612fc9f286ef0f8620d48d48b748c8b1a1428b864505b6253c1898835267a17ca342c15902e1145e28b910b16f9145e88585168c8b0b6c548435386a61816112820e8a2f0b6c58d443984be08f2211c09d17e10fce059924687c71f7c151420f817a3c320fcc3cf268907b618e9226831b09747c74131826206340f6816b14ad07b60c6816b031a198c28b81ed03f2131c30e41f98262108c5be81ed164e2d9c2cf8cdd01221bbc37a87c30ea230cc1f98b7483db063428b80bb02620f8c21c86630656353c0fb81f903da09fc18e859f041e096438f88ae8a2f04c40c683e308462abc13e8b670867131c3ce4423884604c42194423826206341f18aaf04fa2d9c21187070c09108e273832b0cc602046a743e3831a05ac0c681310cc60f8c2118b67098e145c30ec3550296139461583cf0d42173228bc131031a0f8c211843996ce131c090442395de108c0fe44338cd6413c82944238176485460b8b7d16ea337426886ef0f860fdc4f643e382622bbc0fe8131031a2abc13e8b67098e485436d418d8262063428b8a5712522a04193861d0d6229cc3228a49232a1bf438086f10f9a2fbc1f1826f25f50f8e0988a570c8a292408793d10d6246dc26383eb14d629cc07a860d150213541a28661064e289c87385c3135609dc211869108720bdc30a879b10020f8c77584331e0519161a386448c3b04c418d8a568a2f05c430e826f06921a1428b461d8c3a05c449e85170d6246dc263827d130518760b885170c3a09bc1a486858d62444230ec517031a1a140b886b1236e131c37286a7232a1bf4378861c8dcb2b5413e8baa8d4f1d2c59e436d86da068a342c171068e145c322c27f064e108c372461da7da33745ce451782e20c6e35881a2831b04c40c68a57069a108c4d5418d831a127c0c6834d0d4e414c21189bd04fa280a0c6c18d026225b418d8aaf0a2e0d5c5b3451782622c9c19e8cdd0dde3fec3be8c0316e90c6e12b813104fa2d9a0c6c61d065609fc28b86a727ce06348c7831b04de4b5ca0587490026003495b45178c8a04c44b6861d06ae145c5578b750682300c37e86f127da2dba322c13116ce04c413e8aaf025e27b230ed02f02e107f616b8b26826307f43ad81310c8a07f453584c7024204c432281fd14d6131c494861d0e5e2a0230ec1fd0f5504c60fe875b03fa289c3228a6b098e04c454086db06261874494413185b604c451c41fd83fa1a1499993f30e761bc494082d916891e769f786c7817a13943634767817a139489486c786964562302c4c706b21812342c685098e07f488486630d8e1c1e05e83d68d8f0d642e646858d0a07f688486450d8e131c0fe81218176305c2728c2b079e1064090811b0546418c2169069070e098a0fed1090c8a1b1c26381fd0db70d4405e84e51e1a0f3c20c812102360a8c1a5912883fb485488440818cc6131c0a581fd04fe0cac1a880bd1e1a20d420c811b0db6020483490cd05511b1e130921517560ce495d873b0de24a045ce45a5879e1692350c45d0959181633185cd89ca052c1e780bd1e1a1ecc25645a58fbe44ec1a5839f0e0d145e19584df098e198c1e783d70fbe02d405c82a3003244a42028c1d00861694022876705e61b1c3508679261d0f5e26f84c70cc60f3c8ac87df05d60e7c1518409183a0cbc179842919aa0f5a1abc4e3041702fc97241a586ae1a8c8aa851704160bbc2e681a50f4a006a2e6c6a30c0a424228bc5170b9a1f42383c2a322511a1632282d91679191617282db14721c1c3ad860d0656) (ReplayFast.packedGroup 6 0x7bc12e87430b3a1ed43de87bf0e421b3c106926b030a03ac3aa82a521062572112c72103d900be7ff86d2801300bc045801f064613fc11284b500120e543ec85c30da63fe423984770d66043c5974009844a12d400484ff068213c492080a3021244ec2df8cb7096a133c9fb86df0e8a2d22112c32309fe00241128341099e11cc23b84f30f9a1c040b080a30216140e1ca8b8a89e70d449129364844b002426784f10146042c89d84b70b7e0e742768cb70ef6089413a809d0fb913c61a084b72485122626784b709da1dec37893f7168e4fb452543f589de0552017c08b003e001c27f800906a213c41eb811310b650243e38fff04320c8c01783f482270024089898f18ae03d43a286f30df212243ae87c1087a08646098377125a164c8cf44f187ae1a4c219c85b1335108623b87e087eb11cc49243d7896a12c44c6432b8b3a0c7c34f425b813a089a052c4b70682133c920924309da0144052877b1ffe1d0c281410b89ba198c26383d70b49007e12d801f000e24bc0858a8f08da0cac54984b50d924fdc54a8f3f15090cae00f8007125e11b412d86b1151a12c436493f7152a42ec542410b803e042c12d8007125e13fc54a834507ea2a4c25a832b01110fd600f825b02160f561ce8010865711cc546425b803e001c49785a1150d007e003801f011502a60a2813f2271007e1fa83510152096c00f846d08e619fc564401f803e12d426784ed06561aec3bd432b899e12d4276877b06460cac017c2750f4d007e2678ad7005e3fec423801f1545096e0548941099a0fd41a8893f0e8a24e2054c3f506a20c8c1a684ff0d560dbc054825b096609dc2a98433065712d426793f709da286c796877a84b70fd41a880a909fe0d4456886450ef23fec4238f3f154502a619186ab069a0dbc27f893f127612d40e2877b1ffe086413a891880e301c406c408b800e43e2044d1f7217e490a017c7790c4d001e0038089005e05ac543402f805e05ac045402f82d6096c55880a904b62ac41958a1d15563d7c0178aac865708643df86cf27da2aaa12dc32b098e1834801825a86a3131c43d408b81162aa2054cab3099a1d14555408982d602a4044800706a20f5404e8bf115e22bac7af84f315da10841ca8ae686a328bc1ea825715d62bc4842835087ab022c57440a982d602240038af3099a0b4c0448007018a2bcca0487cd0ee61d940548aec85a72bac3a28af0841f050409d8e82826b36bc09b8d9e811302240038134805f0d64004802f24ca15240c0c60f065d04d601684e7017a45642e58359041e019c1758665026a0ca404e86a105a60f543d785cd0df606043f98493215a44cc3ed8c3f065d0f5693288610a9104d6016825706b2083c084816b026a13c43b287790ef61d847ff83d514a608645b844f196ee29545b692030e8504d601684e7017a45642e58359041e019c175816b026a499408e845710c20cbc15184f11c92156a1bdd0fb09510d461a8927a867737c431c42258de23ffc112823d976e4fb45414225896e0c843a286750b3a29da044c23d018a001c0448343096e05ac27493db0b7e473c3f39380811305ac5bf86c727b643842b485d30b1e02248cf87ff16e60e447af839516f102265bf808904321efc3678c5716e502260b58a5a800f12dc0038089017a08945478765207e2202112cc171125041e2df93da8113001c085808904ae001c0838225066a097c39588690e7e15d43b54225866a2c549ba84cb0d21041e1ca8835066a041c12f872b10d21cfc1b187730d390226062833501120c4c25b8007017a13948ac85bf02ee2c5c0e2903f0fe1022604480a9898e198c27080bd0b4902262708335000e056405e91590b7e02a4044809d0d8e438420390bd01b20964139837b10d1022651a8a3b147a13343a2408181ea2b32003c02d0112001c11283590102083c084833b05a615bc3b287790ef61d847ff83d5159a0864511456f95a22b24512928106a3409c10c433b8d6a1d943bd86f10ade3fb2112c43306760d4405e84e50d8e083c8ac856900ce046c3d785d30546163c203920d070e089219dc0bd09ca45642df93dd096e0cea219c46d08e62b22003c089000e10ca2b7c0f510e5001e1ac84e106ba02f48ac8135041e0bac1ce839f000e192c430926505460cbc2788e490a92156e13c80d90ade0aaa2a4c39d0c721712278c31b080e14ec32b4433817a4a341ca88350b7e4f7425b85490677473c19d4081898e0cac27383590cca052c05e91590b9a062486286e7010104d61ac820f072a1cda044c089026a0cac3518c6f005904d62ad84330b5e1a9c25a82d3066a097c319870b0bf6164c04e84e706b2199405e83cf041e1d4c2e685910832467c04f849300ce418c1c29133065e04d42fc447188e213c2353c4b506b20cd412f86330e1617ec2c985c48d3b11dc27845c5813a02f404f81168b5f16bc189833504be21a41af873f01ea1dcc3b28bae8b5f4994017809d06b202f408b832f0b5e0e248cf44338ab610cc34e84b7066a1b6c26585c50d4d1b6e25b83350e8a1a4423686a7a7e229c234ec33504be0c4c1af873b0de24dd433b84cb0f2d171619a80f504be21a2219c02f0c4649941ac820f0b961714197886108ae10cc2bf865688670d641078123023a0a8c05e802f0b961714430839506ba09e406c856f1eaa)) (q (ReplayFast.packedGroup 6 0x12c4259894d099e1d1458544b38d1e3d7c4a544b192a21a3c58a448982d613fc3558489243e1bbc7fd933f11ee42ec4c488471685122647b921f0dde3fec35584ff02d642ec4c98847169906d606581b4890b156c0b8448185de4f52233c0f310d90dc62ef837088b302742d8832d0cf511363a28b1088831d144a5443985b62dfa219c2db16e5106e273879887eb097c17443e1860211021edc33508710f5e01992ec87a711941f043d180421e8a1e3c5130e9d0b8625c82e083ef0cdc0fb437f813215d21a8c01f152100261458008860302543a942b185fe214a14fc4b70a110a5e290816481f70c6425880fb00e1082614b8e170412382a14bcf35182a3df2038c4cf00e213b213dd3130f69098e19a893e849f1ce493942438b3a2eb2120c96908e2259211fd053145108f64a28969267e25ba0fbc34506822aca0efd2230b7e093a06ec7791ff64bbc3bd86f1096e0c742e293d7011a03740e9cffb0cc20d140bc8002838b2dfc5bc846703a507065bf921b165106ee14b86b28373219453741a78afe34ea001d2ef00060332017cca304861e6200ec28b001200bc27480610039067e236869a803b00740b8402f805e00b2089c3d10aed00be00e84e9005e05c204bc625014d00be1458009005e0d2435584ea805f067c04b802f0226133c25b87470d9208fc5414113805e025c267819f022612dc0d382190f7e1dcc25481c51761069e5de83010479044e0178097033e133c1458009069212dc1378113034e4c4c7ff877904324dd42764113868a12dc881811304320c7c2ce87b5078e0af42398b4282274dd4244402f812e133c0cf802f02261c545414113899e0a2c00483490646067c089827f038248c40d38fc91dfe3ffc3bc85fb095212dc53a83210ce5044e0cf8112831712d419083f4822712dc08984cf0e8a2914087884710163fe437e85d7280100be9328097051600240cf802f0316133c0dc82190f6a1efc7fd8773108e12a45a441b9a6ca1222017d26505160024017818b856218ac0e0801b0cd2062a017c19f096e044c01782188227122423984770a05025e191819f003a12dc0dd8113012e249c49585070389025e9e684b7012e06e44cd41c18646183c3fe41bb803a067c25b8113279a06ec04b8927123a1214496409784321efc3b98096837710cc4c941b9837613cc18f859d078e11b43464113803a067c08984cd037224ac3a28924837313340dc41bb8de21be43bd87c1095208644c641b9833e007425b8395084213b43bd86f11ffe08642794113803a067c25b81131335067e0168351003a43e2059cffd24e5025e25481c5131102160fb80b307a6025c042418b84fe09bc1a4832317a6502c0e081bf023e3834151813282ef09fc4638021054d04760109180815b0ce40bb4071a5fe1dea00ec02d051600242e690530516002408e86d504fe17341ed835502b208bc05d807101aa035c1eb8c2b09ca4f6c2e4824104c6483c83e801d070e0e9430f81250aee14940cf80ad031606e40b240ad8e0a1c348bc9071015a0dfc73041b99c963cf46dc804b1e4901c6145800906aa047405d827f24121b54615811b241e0a8c1eb807082d3431c10041238c9a0aaa08ec28b0012169414580090b9a077c274826d023a16042bc8123090206e432a863b02d206ec0e891ad055506ee14180bb06aa09341788c2b215a0aa20b4c28b001202ec0b441b98afe0a2c30e800882d3026c25941238afe0a2c00492650c1904760ef828b001213a42e685af04da02ec25b83550296083c08e81230cb6194c23284810c2a01dc46e857b03d2021c04b863b037200640dd81690bea132407584ed0ef61bc40a941bb810e1194145800901760d54084850b061a06ec265844d208207120ddc1bb099a143492241bba42213b2091c26d041e182430786070b1e048c0dd83070c76006c32c848100ee06e433488dd03d6025c14f8e46824707a40f180d100ee4e4208ec0bb06aa4a7c091811d0e060a8c1eb420f80e6106a09ac20f0269077e14580090b4a173414580090c4e30ac13d81df0df642b430541df872a115c0ef427b8cb6194c22c827b0df617e2313c28b0012183c30ec6070c1b06c49ed460ba09a0aaa2fcd0ad1c851736145800925ce0a2c004816b09d215bc35b45cb81a247d42a4c09b0a91142e28590770551171618e84b702a915be331856e8af706ec2bd81e88a170bfc28545af864640ea2d2c0bb06aa052c13481f10652505c04e8df10dc1163e29392dc8aeb09a40f88329251d15be263855b824218722a4c039080912ce13687a087af07dc783427b8a26143c31d408ba23a36a2004c009003e0834016808b000e007c004835104f60f5a219c961090a266a1ebc46d07ae10cc42d8f5f131d09ee016835107ae07143bd86f11ffe12cc2798f5f04f513ce4c693ed1255138e33284e3230909ee10c8924841b12dc3474009803e001c045800904f613cc13a820d099e0c8c25b84b30a921a6ca0487c70f4e4dd22a4c4ed10b6182c3bd44f3884600b213dc007003e022c004820d099e00b41a88747064613cc25b9375063a07bc1a0865f0e861ed43de87bf0e5a1c84367827b109248dc0aa44f3896e133c276877b0de23ffc10c878e841b00b41a88993041a249c19182750f4e1f1ca04899509671aac259420d86460d444c983210cbe) (q (ReplayFast.packedGroup 6 0xa7e06891e3007e0fec1c887df0a7e433475a8ead076e3662145c209044e296211ec62116fd05f61ca800716f611fc0038b7b041a2dc40038b7b16ee05f411e8716848303d425d846b084e134c1ef423d800e2ddc235811116f6130c27c8b691df603d425d846b09a605640968e1d185e42b430a8ead18c619bc1ee82df02a9070689390e282fb001c5bf823d12de09043e68b7b09b20d1460186fd0de2488c2df85c3156202fc8ac841916d212ac25f8cdd03824fd40be8a5884831c049e5423d800e05b45bd422f8aaa2dfa0fcc00716f6130c3cd837716d20e941c691e3211249d401c822f14b202447168d89076e07e2117c22704e627ba10cc53b22e108360b6896e83f33e648f18e24838b131435784fc8367199c334801a833f13543fb418b8b0215f423f86a922c618b41a684af191a14d4398819f0366062c4ea41b3872a15f4316834d0662160416c89eb0366300a0cfc57d0d5218b41a6835908fe32342c08915033e24220d9c6fd0de206cc4f7927f141506ce37e86f105b2310c4f441af85b227620cfc5810cd614d439882d9031727644ed89e10c6a409c940401f898a007a09cc2ed22b5042e208844e820f15040ee858281f7001c524861714f103de0038a79144e46a454040f1813a333206ec087036503163d4891c815b0e3c1e980ad0cda0eac7d140ad876e4e9a044c4b927e101c65af846916e100b626c84ac803f1abc164401d8b3a166c53340118b3a166c528400983e20ca435e89b10445001e00e801102d6001c266801f06420dec008802d00124f6c2df80ad15d5001e008816b0012007c0038011047a2bcc0388b1726d606ba038c23d1ebe2c4200fc01102d6007c008802d001201c45788107015901c6008802d0ade001a00fc007002200b4004823d0ade2c72008c00900e21334008801f0882254200fc011003e02241ea802c81130024003802d08b2246c18e894d0eca1dec378927b12950046038801f000e004498884cd0e8a0c8425b8009000e08bc0c584ef01e203b442b81d30f6a086451a401181120024008847308ee0312008c071011212dc0084089896e01c436484cd005a0024003822f162a116451b80dd09522c2a038c009047a254c267844d001208f40388473162101c611e8009000e00b458e8459147a0c7425b807101ea2c4200fc009003e133407b8089128a0a7c1b880ac81ef002400f84cd005a001c044894512a20ce422c80ad123616fc05f8261227619dc236894c811312dc01680090b420d143648aed072a4f84044401f847a2bcc2d089528013487c378800908ee007c99f84b701ee03ec16d83950da62d640b5842081f708f421940f7a43e11b499f8319096e08f4274819f05b613bc9c0816b1311007e00f800908e611dc2819374803f001c0e2802d098e198c00384e90909002607d8139001207e407b816b003d03de08580f705ae08f45a441f9827200240168007047a198c26382d70ab6258a0e2c349064e09bc99c4139896e0c641454009801203ee26680fa8243027463b4011868a0224016400980220c6425b800701e601c400f816b26d60b6c0044011805a131c0038319096e487c07986f100e21dec276812126d60e541ce82db00220902090c02d047a04849e6410b847a10e207dc4b7215613b2062c39515ed02961e7914e803f08f424f4009847a2dcc0e28af2800f00240b580a5047a031400484e5000e052c00f80bd0d8e03ec16d82d281f708f406283cf0cc6131c2568425021607e45648aad06ee11cc2cb40a5847a031405283430012001c9ed85bf110e209a052c00902d60024003820d001205ac11e80c50012001c0a5801f096e487c07986f30eba0b6c5bf8b7316f2198c263847309c21b1c3b1401f801223dc0034009847a0294004801f1282133490f86f10ef612a449c400981f6029400484b7027212cc4a54139a43e22ec37740fb814a08f44c780a5001208f44a988f7243e2654378877b08e20e544be40a581f6029400f84b7063223dc90f80f30de201c423986d3159103ee052801f047a1224052823d003e00b42118a2b062e12dc079938300e1029600480fb014a12d436484cb0da61bc493585c310b604e47fc40a581f600242678745096a1a3c11e84c911d60294219c3950fb1083611e80f7086503ee07d84b70012083426e84cb0da61bc467984b3161d137601684c70cc612dc00483cf09961b4c1cf84dd02161bc43ef80a3016a33cc151801909e241a42398477070e2bda265c4b7099612cc58544cba43e311437740fb8012083411e84c909962c745db847301f5132e01684c70cc608f41e7839f09ba042c3ef80a3016a0a8c00c84f120d20e1c3ec44c9847a2c5c5d8819f01f512ce239885a8963044434b449f933603dc4c7448995ae03dc56742d3803e2ac407b8aaa851703cc038423d893e08f4003801f0516002424482d312a21cac39d86f12502252a244c5a105150b4e12b802c851708f40038489005a00244a284cf04ae0b4a11ec2db091212c411e80f711ee2db441a82d7164508f625880f70cd603cc47b8319096e0a2c244823d16da1f9c03844b1a43e1bc43bd88f7005a122412b8b7716e20e542388b5e87eb0a3c1fa4263866e098a244c489093f0d5c016426783e2099c1928c77060a2022244c489093e00b2244c0090912001c00f84b709fe) (ReplayFast.packedGroup 6 0x3541348275113e05c49ed8569013e1b1c3eb85d2813f191413a836d02e24f6c067856906020bac1ac87130f5e1c0c93288610c72027a322c27304d209d409882590d9211041ef83d3066a13042cd86448d93133426585210b361e7a342c2750d091b06176913e88ab11541dd8c228d7f135436046bb9b2a365c1d48d9a8d6b1aec16c890913d227ac35a80708d77276c4f089dd120e1ad615a86328d67255454b8b23068218cc59241af835e279a358c33712051a9e19b909a87a326c41e846a395560d044b445a7865a169c3eb468b81d616120b9c66502e6482c1574659898a1a2a29ec47b24ca0da431186590caa14f419746a18162212a2dec5bd08e6097c2e6469f899a097c2d8469d8b3a161233dc4bf05b611ca2dec25d04c20e3a1fbcf9126fa3e221f7c25d0879025e0b6814b00460fdc106809703f205ac26483ef05b215ea1f7d00d05b608ba04bc3ef07ee08342de857b0cf60b6c1178097074919ee098837904820ce414645bd82d616f21fbc16b02620fdc2bd85bd85b213221fbc37907ee0fbc26083350e564fc439d873303f10fde117816b07eb0b6c26443ef82d61322013c59b004d0bc621e89ad1f9a267a0ddc535066e06ec16c8a4718061bf43788c57148906ee07d8fcd01ee2a0c18981bb1452097c53d853514960ccc0b69327125506ee38480fa81ef03dc07d8fcd14f60c4c0dd816d125506ee07d8fcd09a217cc514921b14960fbc4d640fb8262122207bc0f701f60c541fa84d10be606ec48c890104fe30ec05381090c2a16f449241bb862a0ce40dd82f106bd06ee13f873903761cea1fac927106e13541fa8a2507de26a207dc78b01f60b6448e82f182224f247fc86fd0bb2500207bc0f705e103ee2608339272a48b4385873b01f6185c2cd843514850bc60b6866681ef0bc407b816d0176141c26883f7087903de343816d01ed0bc618a83390f8e1f3c35986d105e21cac1af82590d3a05b405d8bd10cf51a760b685cc8d370d149fa45bd89a216f4903469384de1a4a34cc349064609fc0b482a68b3f10f42cf859d07a61a641ef469384ee1102046c743109e16143da808d01da074a348c3cf09b20d2c20c468f8a1e49b2346c4c321ad090e2ce859b1441022e0458147028a36420dcc1b90b3e090a33fc81f124616744c242a5860600841524121826204841bd85930982018460f84e08cf7222c21e467784e602742a543db8e721c8c1ed42e7832e0b9a339c57d05b2132a336c4730ccf0b64246417986520c2c72389b10132192a0b0c59b0b09009e19086350b0a213c3da80271ff605e40af873d02c10a7614e88210bbe179c7ed465f86f618d4274465d8b360e72325c2ef24a9186604e8619080d191638583de8c33475412d4001856e17b432e861900021eb48a590d28c67134c0888758800f001c7f3436d800e0db2098c007026105ee003817a8ae7001c2b94627800e26420d1c007034518760038d5a8c1f001c765460d800e4642305c007250d18260038e028c0f001c82745f9800e22522fac007107117360038a268b8b001c49e45b1800e2b4a2d2c007175116860038aa08b1f001c570457d800e2cf22bdc007166515de0038b268aeb001c5a8456f800e2d4a2aac00717111506003898a8a4b001c5a24521800e2dba286c0071595142e0038bb28a13001c5da4507800e29e2281c007171d13ce0038ba289e3001c5ba44ef800e2ee2276c007177513ae003897889d3001c4c144e5800e257a270c007129d1376003896c899f001c45944cd800e2dea265c00716cd13260038b5c898f001c43e44bf800e28e225bc007160912d60038b0c8967001c58944ab800e2bba254c0071631127e0038b1a891b001c5244489800e29fa242c007125111de0038a6a88e7001c52b4471800e29ca236c007102511a60038a0c889b001c4e74441800e26f221ec007135510e600389128867001c4ef4421800e27b21efc00714250f760038a1487ab001c50443d3800e280a1d2c00713f10e760038ac2871f001c557437b800e265a1bcc00717290dc60038b7c864f001c4cc42df800e2eaa169c007177d0a7e0038ad48517001c5404241800e2e5a11ec007119108be0038afa841b001c55c41f9800e29820bec1f126b64082038c00716f601c40be847b16ed05f60038b7b041a001c08884d300e22dec27d817d0dfe1b2c2328449084e2dc20bed3cb169608ba038c24103f22ddc0be8b7100e208f2120c00703f22ddc5bd816d022225ba11ec0f50516001c0fc8b7b02da05f407a823d12de13645bb829f191e324473f8c9304822da426183cf0f0212b407182a2853f001c07a896f16f613645bb90e3025631946308c6301ce09048c58b688517449c0338e7e847b3bbc0e08eac83f305f45af81f916e211d411e8b6906f210747cc423d800e08f45bd81f920d508f60038b7b16e203d40be8b5f08ea12ec0b6896f010e03445f786ef0de61d7414584c3013608f421292ad087a3ab41d58d98847b001c5bd84d7190e08f2145cb71010e2da420e848c83f32dc40038b7b09ae05f45af847501ea47540fc8023053e0b246308dff1d160b4c74b828b040a49d41fc8a5908520e7431c42d3800e2dec07a817d16be11d426b81f900460a7c1648ead01ae033c6cc83b713de3ad4136827321121884666933722750b2635f80430ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x1941088472801300bc2608095066a05ac00480650b7a41ec9f8873b0de24a042384095805e002403285cd0e861efc36792810a19019603280bb005e05ac004811b099612ac2cd8c2480cb05ac09880bb0d9202ec004802f00ca00bc00480bb01ba0cd404a802f0982023c83d870b0e76164c3788361273a021c05e8139022d025604a80bb001200bc0b580c9062a0374032833506ce0b7c2ca84f281bb097c032c65d00c903261c784cb06e21ab42784095805e025400480c9005e002405d8095023603740e5808f02d6183428a908e81bb02541ac86650176023c004802f01ba046c1b082af03e6181208dc0650b3605ea06ec095001200bc064c59300c9025605d8009005e05ac09884cb0b36032404a80dd083645c42a1858501d603cc0b984aa81bb023c2bb80dd042a046c80c842082370b5c25540dd8396023c21080dd0916078a06ec08f084204c43929170812b03240b5808f0012025404c822106a6072c06e848b03c6108206ec221017604c40b5808f043203440f28420819305ac064802f01760372064c02f02d602ec265859b023502ee017816b019202ea08dc58501e612ac2dd8420817702ec3fd85208193002401780650b2602ea032c4c1062a19d42c280650f8203ac368872b05b216843c88440817702f4060406589820c5433a85850f8203cc368872b06a1002608d802f02d6032400480bb05b6084c25a8c2b06aa023c0f887bb00ca0c040a5837f065205e408e8018842703d42c2859b009219ca004cc2b06aa023c0f887bb00ca504c2e78301062a02ec04e80c1105a00242c9855b095e19d416d87bf096a1b3c94040c98236084c0b580c90cce0a2c9b580f70cf5046e0b5811b0aee084c239941306aa023c0f887bb0ad600bc61583010b924b3403282d709561dd400480dd81ba132a08dc16b042611cc1aa808f03e21eec01780bb26d606fc2788c2b02360b0405886bd095622d42904213805e16740648213098216149f8833901ea1422109c02f02d608463a187bf0d9e315c29040c9805e05ac064417b85b612da064c1311abe0d5c900860f0192132c0bd884e819319cc172866c805f05ac09884cd005e084c05d80c9094e1e4c108923c8193084c05d816b02621334064826109120f7c28d8166819305ac09884cd06260b4c19c80c8842705ac09884cd062616c419a869f019303241af4211858e059e16c8574805f05ac09884cd005e15d4199808f09120c4412c835f02d604c406484cc805f04c40b382d309ce023c244836d02d6133420d85bf194600bc0d585b103de0f6c4424167826205ac2668339011e1224188825902ce09b42d882110aea1e5471942118262059c13685b106da05ac266808f09120c4436a859509dd059e09883de81931cec37892810a150306047809d01b2467c1df8618811f032413a8273011e27a204fc3210d7e009a047c0c904ea0844038832102ce027c0b68c570df21f04109827504d209cc06a809f02da059c04780c9042201c41908c570df21f0410b821b0dde1f0c91289eb018227c210dcd431551085e62b86f90f821bbc7fd8321042618cc5a58d4b03ee14d454b42139a86259a108c0c902ce027c0b6827304d209d47e680ed03a6084498286ef1ff626d44848b4b13d508467e689c483a72d8c351896915d6326c5b640ed89b211ec0e240c982ce027c0b68273019203b40e993c90dfa1bc4108883f1f9a507a108cfcd08a503b62628fcd0d5e03b436e41d385b63f3448240c982ce0964134827301aa027c0b6808f0626074c064835f0e761bc49408a0a8193130416d83671392032484d41d3866a1ac2060c47b0d5209540e6862301821b048b883951bee150c32840ed89ae11ec27e40c981d60ca481e870b0bf62012047c167013e05b4139826904ea09640ff80c9011e26e40768967114e1abc038819f0d522daa0cfc5c3244a3fe480085050f8d03b619a831306be1cec378928112fe0cd4189835f0e761bc494087390f8648943548ba0811f027c064816d04d209640cf82110d5221e4189850106be023c39c873b0de24a0441f80ed1272074c5674211833e027c064816d04d209d44998211156607dc01386af00e1009e26a8661004d084604f86a90191067e04f80c909f6085c10d816702da035c06a827304ea0964108821300e21aa4484819f13e1084e29191e50f360fb40a281471b2a365c1f38d8684231abc19a83670d5224543188a168193085c10d8167013e05b4139826904ea096406482110426087448189bf056a0d9a10ec33506264a6419a835f0e763ffc88c8a0a842722945028c352135084604f816d042e09d410d80c902ce035c139826900e2279c48489b506421afc4f885350f361ad41ca847b039a120c05689e482cf027c26180cf01aa09cc1348cd920d603c460e8213043a16a41a5832f197e0f3c26c816705f61aa431641678ad206cc26183f9052217c42fb830b048a194a04fc2730d0a10e404f864504ea10c41b68329072e059c1ac821104260cea108c2750862027c322839906020db40b3835907a21c4c19480d527f608ac18d821082cf027c32280cf07320e5c134827327b60e541e7830104ea10c41b683290262035435b86c721c244842e9912927f60ac40d981f521e2124c1c38cbf07760abc1158167003218ec07491e50ca1027e322836d0652) (ReplayFast.packedGroup 6 0x129404985f30e720d7c12c81f9017e021466c85bf1ff204240b5839f0fbe0a8c00c8549191507e655d8423143d05ae0fc89a314be4c840b541f988b201245c8816ba436085a093c33927e61cec37887390626025c05e8127094a49ec4ba412785ca0ce414680bd04d22e1208fc16d017b02f4120813106f2086c04b84eb066e047c2818c031ff60e9439c812f04e5047e2aa821b017a0904422809709d60cdc0988379004612e416d822f1a82328c08f81270ad64fc40fc808f02d602c418291e6817b025c05e42738e56083205ec13106f20c5427582d9042e13541ae80bd04fe0e9489b85f3041909ae0b6826b02de2d62135c4bb04d609cc0b78965154e427c0768b5a84e73f34139426b9f9a09ac139c16f15cd09ae98286ef1ff605bc4b289e508062d849e592ef232a2d6c0849235042d09a61ae82db1f9a2bdc57383391f9a0c4c94082d90de2085c39d88d506be28c412f801f1512173c4e38a3126962a22015cb93048209a45cc8fcd15fe2e34235843f0bf600ac16d8b6084d30904134816f16c109a65c9826b14ca023c134897d27920b6c37e888b15fd09ae120859d18261ed47fd93c907d109a60b6824084cf1aec1338ea1076e3a92133c3b107563aba095cfcd020104560d7941f0256092c48381151221092e088810f13b904ae6fc8e7c81cb303c16782cb00ce0394095424593a60b6c4f8422b88420b6c226421d92f60d9c4b9402583be14d410b80251f9a0b5c573421b85b2085a0efc2d9034314d410b4195866e0c540d0819506bd0686147873b0de23ffc42b91191826021c2058a5c832b0a3c4d1825f143e09640ca87c705b2085c0d081df13e629920cac28f09820c543788fff25fa055442b91191826391451880eb010e29742c985fb055606540cb88228427222c2e341a1834206ee0dd892104261cec39589350fda242a109cfff223210d44b941bb8e86401c46a853512f9068619b828d05b6068437e93c914be2be430089f683430cdc16d828d0376297c0d08af88377130418a86f102aa04dc0758fff18260cdc16d828d27923fec39c835f04b217647fc81bb1116084c4e341bb94ca06ec51842138de219ac3c88212842f086c58f821d166a08ac4ab8217166225dc9e482db061e1bf456d8a4113ae023c0c79034842f086c58f822b12ae0cdc10e8b350af611ec10b8b370c42168c2618a99165a097c1b3422b82da15ea10ec57b04362c7c7e682db15b5086e0b7857a842f255c16d8adb13ae13542bd8fcd166a0c5419c8b2f09724fc42f98a4115320ca40c792850a62099210ac5e71fbd084e1b1926b15f9084632e85b083e70c8c3aa41e58d5644420e5c4c10656067a0dfc315063e11ca0d0c08f111505ae04780b10a95057643082e7054d05267558eb307523aea053c16f008d01ae0d98e0c808f029c0b5806b087206fc02386150c4a18ac0a484b32556127a0a4c3dd08d2130434d406b82d606fc09880a7036e068403584e126da1212035c12f036e0d2413781bf008e029c918849f01e64c1c37786f30c3e18a431588ad1ff61bb4276824102ba044423780a3029209340359329060d06fe098804707be05ac1bd92310c4a0b4a0d0c047069209bc19281f122d640ac063856718ee2034133917083273e142eb8f8680ff1314098404784de011c053816b02de04c40c984e100fe465c25f407f895201fc0d08793093d064e0b7813102d609bc02391970325068613d8c12832709ac1ef93070dde1be43e08743090a4c4c1f2828a808f011c053816f034505a62428ff9051501fe2ce84a8808f09bc0b4807f06d6011a016c4c3079e00b2061c0c31f722812061c59d0b36269203fc34f238d011e0b7813102d2029c03f800f0186011c0bb81a1036e064a0d0c34f04de05a43c1417b87be05ec21e4169848e0b72023c26f00fe003c151813301860d3c3b8804704de2f440b78131014e0f7c21e936d0899011e03f800f0546030c0b7813102d616fc13780a70196092c167810903420784023840702020e2415086130b3e0a540b4404783c2164c86f80470d160f7a0d0c1a1193207a4816840681870d3c13781f1050e02c43b8902104462034a11851680ff09bc053807f05fe0a1400c80c3010a2f440df80b1105506fe0b7813102ee064e0df8131032506fe244933f08e1064e1ef817b8f1a0f4a0bbc4a9097e1e3425b407f84de01fc0b7813102d616fc1a780a705960b340db824702124374185866502d2064c2fd80f3039505a62708ff9093d029e191816f026205a4075817b17a6029c0df824702ee17ec0e541bf82f62f4c0df816b02d218dca05826f04fe0c8c1a783f30796180c02081330d3105ee0b7813104de4b140b5806103ca0b1c0bd8489090a111c355828a82ef06fc13f82a718ce05da0f2c16902d60d3c92d862b038105a6191826f258a09fc3ed832304fe0aa43aa826f069e2f4c0df90f302d1072e83a83de82f705ec13f940b06461f6c075869c82f7502c0b7813102d60dec0bd86ab05a505ee30a834518be1f343158701180613ba0bcc08f04f105ce982850a823b20440a2813f1cf1046e1c59275056500062ae8000822f045c09f81471b41045e764813b1b6903760b68008819312ac16b8576817b0fd411740bb85b612a204ac2db05b2163a032c59d057619d2017c5ab0a9d0026004816b005e)) (q (ReplayFast.packedGroup 6 0x43d48c491df08ce3ae47598eab072a064e1d3802482d7064415f816a8323045423d86a90c4619520b5c115114611ec2f586a919a20cc45fa853501ce137c2fd918909fa12bc1ca903d004a064420e816a83232c1c16b8b3e82d73de406b9402823f0b6c270411b85b60d42073c0e7022b13fc09340e78d5214f2071c4750049034e16e907d05960bbc41840b5934a279c486830f1409020e355811e808b130c2044021808a15341c98021008a31ac8ea80d30106153485e80d9077601a443782a3080202c405a841322a102d607180e7011502c614e8821022a064a041c0210a9a01144378c6b01a647543cd808301620eec85e8069082a02d400c80e3011502c61dd90bd07fa105c14e80ae81071e6c010804518d647541dd854d217a034c437811b010605ac20b80b107fa0a74250416b808a01a443a410588ba117c1fc4083808a037c14c80830536041208dc249058a1ba208ac8210bb617847c5410b828a051c8988d96811704ac04540b181ce1052039c07300de0062009c00f002601e2057c825028e4e22056c195028e4e1a01bc0ad079a009200fc131011e02c401b819100e6007c2bc81ea806f02bc211813100fe0cb401b811b0d5e1a0a057c13109b247b432681c481333f340984037811e02c404c803701b2108c098800d026601fc057819b0216192c2d383970c2102be080941f0d5e03b434181a0806f0cb4058816b0846023c098809902da003426c816f006e00d401c885f0446192c17c91ed01da07143208e1d015e0b3c08a410b865a198c08d8025001a003c0568415021647120b5c099011e0dfc81081f1262a322a0a4c41d004902c609884d90162071205cc13f1de102c6098847f0262136403f832d0162069427e864d0d0102c609884d9038a04c4058808f017213ec012842302d6007c7e68551020215c40e6841d06fa05220e6ce2b1cd23d6c8528f788173023c058830502d604c426c842300fe198c05c83e101963f3407681c508fe040401281a106fa105420e80e704a506ee4b88b7915e62dac0fb8c9a825704dc09f813b1b3102c603f832d0162069482340b1816204ac09840b1844205ac0d280d10162004c098832d00fe1a0426c84fd011e3f34326847b08fe07aca0f81a0816304c405883a1003d06963578130834300943dc826682d7108c0b585ad072506566eb813f1b4d05ae19681310846477c291414b894610ac4198018824f00240b8411f83460d3488840bda58a068a04bc0f301ea28d2024c2010555011e26a85c3244a436412e87cb0e4e0b8a012c025008e13240248b61012e2d6c45182ed05ee168c55386a9216a14d40e6862308f62d6405e8b5f064249ec37c87c119a217ac5ab918900ce17f413e92b102522b9c52785fb05121fe41564097804a011c0248b61023e02f45af86350f1a1ed452780971ff648044b28b4b154d047e023802516ae009402384c90986110c05e8b5f09820c840248b6109b619945ac80f508d649ec37786f31ff61d7408f82e102960d6457384e30ec61aa475f862d0c421f14217854701c6225a08fc047004a2594264804916c2136c5a5820b154d02f6012804704d61322024c025008e012410b833f017a2d6c30b809712ca19bc5ac40bd804a011c26480bd02da259205ec047004a2d6426a8049042e02f43af8b5e817b011c01280ed099101260238025012e2594264804916be1abc7e687e90dde3fec977810927962d6c315847b0e1d012604b8047004a25941a284c9013e024c5ab404782de012404b84eb008e085c09883790d56090426a875f0aa9012604b84eb008e085c19e810f02620de411e80490482072c26a820d0d2621c41a49111045d012604b84eb008e085c19e813106f20d3412a85030c661552023c13106f2130404b84eb047a011c106834103960904024871b0a064fd460186c5045d012611e809709d604c41bc8047041a072c355824080570f2c24e40258092009401540498056025c08f8127009244643c6859b0f8205ac42785850da2023c04380eb0e5606844db883b1511012609384c1009200ac04b811f017a2ad445288c112e6097c83d93f10e1640f417481950e76164c2fd84d3011e4bf42c88b83206a2bd41e3819d043e086a093c11f1576097c04b826306260d7c39d86f1024d01261898049066a097c1af873b0de202f421a8127a4f62e2a024c02b012e047c05e8935157606540d08a890cee26da015c097023e012405e8abd10f2097c0158b9920f60d9c39d8435170d00ae05e804901da00aa012c0250179047e08f81df0179047e0248127066e047c13092bb0e761bc49f68b8c824f012409383e90179049e08f8127037625ec17281a512e506ee05e828d066606ec10b411f8092047c53280491136023c184821a823f02f4201811e834302f416a81a0823f047c9008a62823f047c900816b817a0654490412798561cdc3c94049817a025c09381f9009206541348a628093086c0b580bf009105ae18981f909aa17cc0b58339017a2ad40138269157507e60b58097067202f40fc893504be09a410e41f9824e025c490816b12e602f40fc826912f507e60f8808f012e166c427890b010e22442a587e282d7049c04b80bd09860f3c0b58921011e03c4211809d12f610d439d872b126a172c645416b879e02f426c84c3024e0c4c011833909aa) (q (ReplayFast.packedGroup 6 0x7ee11080251f9d076e116810903b619242b1828903f60a446ed4295850e023c12c827b0cfe0c4c19b835f0e721cec7fd86f126ae057a148c0251f390a261448dc11b6e00046f74289843a085c7d2428782da000a13dc1f1011e004403841fb9f6e4434779415d8286009410582171d424224757415582aa3e9c7de821d1bcd05560aa8fa1042e37520aac193004a377a03fc1fb02ba13e438d84f702de05b403f8491092609ec07181590c5619542fd815500e22dcc64392e882ab12bc2488493050e2edc1898c870dde0552143c4af062a455c3df86cf02ab05140aa40a996c62e840548b9e84f73ef47d3821d0436379c7e880d7019603444588f831cde38c479b822987ce14e4102806c83f705742619072837b09fc0ed81d527620b2a054c339015106767298e5103263952027c04f1ed23dbc10e8dc68323029c093415d800600240c8819d00fe000c13f8499092e039c31586b728162f4c1918599037a05740fd83cb25e21924107419d8012000c0c8807f01ce18ac35b8bd3014e303a0c8d2c502e1019612e80648273002409882790272084c0ac80f520ea16142fd85930b3a121455f84388273043c09c80f50a4904e60878009026209e431382130b0a167424680030b26166c2be809d027206a483a85fb0bf20ca4206819d045216840fa81cb0ade137c0c882f30f0909e61bd810f0ae909de297854a84eb0184004813106f615d42d8810f0e9a1a5c1694273a30222f2109c13104e609d4254858f18ae1bbc0048ffb09c2084c8ca84b301ce15ca13ac13104e64cfc16b857484e7149416b84b484df023c1358262842b179410a426b898603540678ccd183a0bac2da426799a2130c66690d70cfa026c2f44263819e03543488ccc84ab07bc3c440c985da457a04ac0950191033626b8ffb11520332120c9d505ae271211dccbf0a5a435a11ace65043e3962119ce1b1c4e087c712421389c2352c2c741b5993a07a2027c04f042e064c6e1404f9b8a00947b3404b809e36c402581471e29013e02783950369013e0b2804b1e2a064c0fc8f1107023c5a025c04b04263c5c0b284170ead012e720823504263c5c0278f11078636c40b282330095013e11a82131e2e0f246d8813b02823b147428043047611f4027423b82ca03642f086d91e3108d61098f17046a36c41008164846b084c78b816504363c4485e85450bc23c62119c3e71c0a050409d8e8522623b12109c64f1e3907c60b7800283db07b40f8823504623b5a0f8ce3b046638fa0f6ced11dba08ec71e401584fe0ca4047830503e20dfc206834f002a088a0b3c08b086e00da0acc1ed0a82090404c898d0a8205644928167131e14d44ad83330519056604c898d011e05644c79201042624e2120c16f12d107b62a0816f03da25a20b3c159013207b20acc98d09820ce49f8892502ce24e40f8815904b2243c120897f0fda166c4ad884f05aa021c2a5894a8483027480c81ed85b6252a0acc315067215040ac835e82cf0ce42a0825f0e5605661b38c0712fd022639c92be800700248848002800f0cdc3854003811e000c23982770879000e001813100120db400380890b4a0dec038826f04ee1a4c0f6825504cd03be6ba80488113023c00181310c1e090425c831f04c5001e07780070112037426e4089800e002416c84e4800f023c120800301de09ac0038159026202240b342258ad21eba044c34101110566098860f00e2132c25c831f044a19d2003c26b02b203bc120813104e609b42d8838f000e0222139c0ef0c1909ae077808f01f611cc19b800308ee09641b342678e3a1c843e187bd244a1ddc1694225844a1ef2077c08f04ee10f43498241011e04c400182770c1e0f7c25c831f0cea1ef439081ed07a5000e00180ef026201c4047848904824a0437883df0e7609b444285b081df023c0988003091209043498009097603d41bd93b70dde3fec3e18b4b244a13bc07382d28007090404780090006099c07742698f0e0aaa133c59d090a0d042fa86330396141c073828a84c7098c33a40ef8642090425c86750f7e1b3c07742638f7e1b3c93d40f9887248941ee40efa4f60902001c009048212e404782590d26000c2e28009090a167426e870b0c12357c30e40038642090412c80030dae4afa001c241011e1a4c23987430f6a3fec2ce8585109e03bc07c838f099e0d5c0018370848304c404783d504ee0024120852084b70024098850b08e2150428484c10655095635585528493340c2fa828b033e1212120c50b08e20a3c2a0423f8f861c8c9b1872c847b436c310422f81ce141a012c3af004908861d88024843f0eb4012421d8756009210dc3a90049085e1da8024841b11bc012420b87720092100c3b7004907e61d9802483bf0ca434a41cd811e1a820d4c08f04b5064628e83c6831306240c8419b85ea0a920c8c6590261063603f93b482d709740c6412985b60b644e140a989aa02a208ac53f06b5039e08a83690336137c354847b09fa130c0c892050c461c3c29a8bf500ce04a400b8395004a43d4073810102d6228c17c82ed0b4613fc0d4825904520344a0141a98b7202840d481cd04be097451782d7147d073612c81cd04c20a5c20e8aa8839b288c510823f0bfa28620cdc11508f632320cac55d02c505ae08a8bf508f614d435480e709fe17ac668819102d6) (ReplayFast.packedGroup 6 0x44136808f0626019c003800304b2020404c8043175d004600e8287000e019c3b7808f01320044493828d1325004604c801d050e001c033876f011e09640408011175d020614686a701ea29c2021d27b00861bc450785350e764e54508401d80ce023c00381f114aa2db49f686ef1ff60a1c4b5801d16f24654592808104da27aa040c259155a07bc2e18670803b0074001847f00ce001c0f8828712d61aa429a8b25025a043c16b8aed013227ac829826f03fa098a00ec067003a001c0f8808f14aa2db49f686f90f82019c047800703e2295400187430d7201c2021c2d913b90076001801d09b61aa429a8c0b000e019c04782d913ba291c59d826d04fa2a7a00ec28700ce001c0478003003a29c40ac86b9051e2eba00ec007050e019c30d825900230c4c94c4007800e03540084007800613e4003401181de035c0218037072a033c0478011003a16e400380670c92190c040849b09060e7c22e9081011602b416780eb02920244144822c81230a1c04782590cfe09ec35382c28103000c02180ef01ae00dc003864301ce0e540478011003a16e426b8067050e118c084809104da07540ed867f03720a5434b82430101024604785b9050e07c404880b502920fb40a38dda8123023c06140438086128c06b808f002200742dc80ef072a02440548fb71bc608040a08fcf022a3ada054c13f028a051c6d68d9d08c2474408a86568123004400e80ef0006135c14381f1011e096433f827b26f24afc39c8c8701ce06e2021c00309ae033c1ca80230fbe0e7c68480d7011e004400e85b9050e07c4073809101c6044c870826d085a0064021815d02b202a40a480c31bb5044e1ca8011003a0e2a048c0e701de033c1ca8d0901ae004400e809121c20e2a048c08f0b7209b465f80c31f9e3edc1008de2803b000c04784c3079e033c06a82690809004600186af000f03bc00184d7181605e425784c501ae0a1c0f8808f04b216e4003807102460c4c33f92bf0e761bc4940815714ea02445cf4007811e16e406b828703e209640088007003a044c33f401d81ae048a003c287011e09640ac801d000d05e60778c41000500462dc8011024737cc0a38fd4822703d435340f79a5e08046a340ef88f6000a062cef1043a3b9a033c26b01ae000c077847f011e06ec04c81130b7203140888443050e07dc0968e1d215a0e3407b8067034205046e781fb1bd103de323864d024606f482640ef81ae08341018113047e06ec04c80c508860a1c0f8808f01ee02642dc8111088603bc0a38dac81df02642dc812d1c3a019c87180ef212e00da077c5811fc603bc0bc420d88860a1c0dd80c50222026411f8113041a023c2dc806721c609ac11c8de284d7044c11f81bb01320314221808f01ef09ec0dc93c901ee3fec39c88d4841b023c2dc8eef04d63be2101c443018a0444089820d040509ae0dc85d71ff1080e31780370ac61ebc7728eef043a36a2089c003037608fc04c80c502220a1c04780cf01ae0354101811304d3333486f8cd8822711fc203904b006e17fc0894203888641ac8ea82031c3a42b41344203841a110c101913d001a1ee2101c09904d63bbc1018ef484d702641358ef704063bf2135c2011b52080c6d7423f83760264047800304d6110c14380030a6a04b435480c50222023c0dd80990b7208fc13d8f0083ef18bc0fb423f811e06ec04c85b908860a1c0018535025a0314088829901ae36b40a38ef908fe08fa14cd3c90dfa1bc494082d9003a2d1a131c27b047f41cc0fbcee901ae3bcc10e8dac837703140f8808f000609640dd823f01120a640fb829b0006023c13185b883ef000c06a8ccd03ed0a6e2698443050e07c400186870a6a0a7416b86b283ef0a6412c80c50006023c0f881bb047e02240888443050e09ec0fb8535025a04042338e8083ef07dc60194010df902269e4831501110a661368003011e07c406281bb047e0a640f884670222134c001913924d60d1419e86f3053a1d741708b730a6a2c8a14cd3c90dfa0b6c3788c57139506ee0dd86870532110c06282a108ca0ab413682a505350ab623281f113d20a96213811109a64f2c37f86cb08910a8635c800285370a1c0f8829b03a506ee06284d308860a6414e828703e20a84122826d053606ea150c2d703e2000c29a8241164609b425d909f152d0a760f8808f000628bc579831d0a6a2b645758bcb214d0a66062825927920c4c044423f80e24f247fd82d905b61ce45718a3b0a6a235458e40c5850e08fc04c82a1053a0b64143808f018a09b415240c5811e0a1c001825905321bc439d80c485330a1c14c40c5818a24ac4b088d50a6a266a062d3950b0a031429a93d2854b245434e8900854307c4143808f123e0264038859d0b0a0a1c14ec0f502b108fe14381f10006056414e82a1128a08fc4b8853505ae255211fc1f1050e25140ac82d712aa1344047891f063a000c357846b0fde10fc37785fb23d60bb44848661050e07c4047891f04b209b4499834303de170c11f42a1850e0564047800325020b64378873b05b6246c4a188d50a6a254a14ec287011e0a7494086f90f820b6c4a8874312350a7614381f1011e247c4a2899d00e10a6e131800285334a040ac429186264afa044cffb011107ee10d82211bb5076e0ed81fb1bc6373c10f8de883f707ec7d2820b1f51)))) (q (q (ReplayFast.packedGroup 6 0x76c02a801d03a2000c0988059206a1f1c912857280b30024124817503960a2c0b5849e80ab00742b28003024e015405381c7201e016408181a30aca403c81c804c80b34b14321940a80ab410c00e404d8c9e022a00ec055017a007402f80cb22d60c9402a80d1009a000c064822704460be41b786ab0c92161c02c8441027207b2064c8b100bd015602f80d1003a000c09383251e720d1c32182dd20fa015411140bd8c1a0136004804d003a1d340b8404d80be07742bf801d00060134093832501a206240d4854b0191013600480cf02e2000c1928444803b000c026801d017a049a00ec127009a017c069857f1956000c065801d0fa6000c0d181150bf6434208ac0030352068c83a80eb046d013632180d30af2017c2bf804d05ba049c1a382cb024a0a1400d8073019603441ec404d80be193c3218cab0c920164026811d001204c409c8129022a0dec0908484822b04e402f864f0c8632ac3248059009a04c40ab80fb02fe0984303811505a5055e02f8cab0c86193c3248059009a047409c81290242055c2c280eb01e60aac25f415780be32ac321864f0c9201640268139001217640b486ab02e104a67678ec2823b002409884e50aea12340af828f0aee04e435581150add01360018131009a15d4246859d0d16047202cc00900b2416c155821281a7049c02f80090262034c1f781290c9e1aac0ab83df087a10e422083dd0642130410381792345055e02f8cab24f20fbc02f8cab0012000c09881570a7640b42da858b245605940bf85c5053e177c812415782623cd41ef81450b0904a66558131025205942f285df1e8240b47a1412982620f7c21e8121840a081c42740d380be04c4069853b0d1e4a4208cc1bb07bd034e02f8cab02da034a07ccf290556206c02b40d380be32ac001804b024e00240988f911e92192432186ab1f1a08b41ef843d08720f7429b85ed0aba0adc19084c123460cac2e0877e815f193c057405f824e0024001813101f2034c05381390232017c16980e70d5604b488881d307bd017e07c80d3014e04e408c800900061cd42b7818d0c9e19241b582d7093e0184145859d0b0a03ac2ac82a90116017c12641198012000c098811502321214192902b22d60484063817c82330024098837b00061674094884e822b000c46b8ff881a7000c08c8ff503aa190c16781090342055c5e981f105ba03e4165836b0c9e03cc2c28593022a034c7d741158606000c0de84a1008204520dec003060606f402081ee83e30024270849f0d2e0d420f7c0f303de16142f28d968343002409881a106f507be07985850bca051c75641bd82fe06f40edc50d267e0d420eac0030179046607c80090006046407386ab025a44440e9844d05ae10ca0e9c6ab00061d3408a8134823300240d4811903a5055e00181e1037504660d480c9035247e40dd40c18012182c0ad92ef0146030416f40c9801204e4064811909aa1a5c0ab83508377002421c846d037611020c6c003031903e600482f705da0d241a6834706ca06a407c81d3837a171414f85a10b9a1bdc8ca41bd8012000c124818502ea078421c81bb83960f720d4c00902620dec13c81a185a61a5c2d840f981f211042d091f905ae0d4207cc0090346316c8fc87c701f106361b78323034506268b580c704c905fe09880fb04ba16c20bcc00311ad05b609883df0b3616741e981a90879057e246825d0b410576098821082af21c445583410b41049630f934c823f002408f40fd826203f403840bb826202ec27841239782164c06a40fd8b0a03cc2554041903603f4020803b0c95046624f82d70add04560f081e9008248ba049c52102da056400184c309b2024c043809d018e0574529915916e6174433281151556334412e82551a1a2dc4207812516d9024e290816d02b2057c5b6811916e6024c5b8815702450466290816d02b2057c5b68003098644a42c98005183a04540bf84e319a22c8c21284650231057e0018521098644a42c98005079e057c3328115089e33420afc52102da05645b9809301da2dc20aec52101262dc433183cf0986136406391590b7e3fe40888b6d073e0f8a0abc6af0a41048e2908cd1079e007c52984c502462aac9e586fd0de211fc04c8aeb0006099c18b80f30b960544094c087191504960c4844304ae074a091c52108f612c45b641158d521482089c42708d6165a07bc20907da147a077c14d0031035e06b80ef1a66082c5f040ef842e07e45f440d781ee2f92017c02f0319027e1a2809e81670cdc059815e81ab09c413b40cf83ea049416e40c989ca0b5c27040c38186064c10f8f7081873d9c0fc8f6a804f0d1401340bb8a4212ac45a84cc816b02ec26640a9868a18ca033c129048100a620b88b101a2000c03383ed1f4a38bc1048f351cda01f429c802880cf000c11380b503263db47108f231cbe01f410280a900063db40eb8f53027e058c774855d00cd02d600182271f3a3dcc714829702ca399c03e80a903ae3d847ac870500a608c48bd40a981c6269a048c3ff07c5023e23f865a80cf1cdc116401d819240ea008c193043a37cc27d8de2800f25ac0878b248007001c033801d06260044001808185b62c2a021c4a51761000e0038067011e000c93d86f105b60b6439d8a3715be235429a8b168023001c0338287002209b4488801d066e) (ReplayFast.packedGroup 6 0x3ef2008cfa500223eda08fc123023e0482091c11f1fbd04867f285dd1f21047e08f85d50bc63e5208fcfe10bb23e2208dcda71b4a086c6d540e982920df202ac11b008e048402a8543023d01ce06882331f6a3dbc73187b11ead0156023811b0246151401b850f00ba0e8c2a381a50b720c0402a8003008e00dc068864b00be0174230845b0c56077c080806701d201ca091c11b008e047c090d275006d047e02e80cb00d60e8c08e801f0b6e1474417411d8b6645c440b411b8106021402380230ac614ec3248df7034a16e42d982190b121a2408d80cb1a11046e3448d09073e3084256845d0116031c0018815020104668988eac81df179c2f28fce814b02ec08c80ef01490466037814f203d03363e192230b7e0332010c1e9004207aa08bc0c31ef5002634680088087010c004401180220022047c08f0011045635c8008821308f400440cd819a0022022c045001100b6016800881db03b40044103a4920022078c0f1001103f60c5800881f7071400440f985920022079c7310011036e3b6800881ab188400440d38a6a0022067c4870011032625280088183336400440bf99a2002205ecccd001102ee26b8008816f11ec00440b588f20022057c4d90011029e23f80088137136c00440958d4a0022046c6a90011022627e8008810b13e4004408389ea0022037c4c3001101ae1f5801f105101961fb821510aa3f12030c0090986000c05f8cd90abe0f0411d864d0c9e11ec1d18f2f193a003405b8c8b03c244f44ff809d254e1a3202fc16f0011016602c805f1bba086c6f5405f844208747e140599f56374c1008f9e80ab14ec2a18656809b476c0a39122808f13ec0044041801211fc1d1401da0d600260048127003a020a004c01d026200240ed85b080130104004813106f6011c16992250f8e1bc400e817309510106020801d0012017a020c047003a01040ff804d008e4c1c99f86ef0f864894284404d898e067c24f4047809a0104023848f003a04c405a404d8082011c247801d0012013408f84dc809b013416d8041008e123c073801d017501360738041008e123c00e84ab0966022412f822b025e046a023c0410006011c192934e808f025400ec127003a011c0208003009a4b1413f8347237e341431e8cef181d013602a80470352013402c8047001204c437e87011ffe1f3431a865f073a489416f404d80aa011c0d480410272013406a81ba809b016402380410012164c0ae859b018213a200ec055008e042400e81bb034100760268041065200740c78d11230201ca02ac00300a90166026804700820ca400e8003013a016480c818f05f2049c688836f00e620548c086770c7a502c9a781a880b3049c02380030262046402ac34d03c901361808040808f010403081268083007400180410b2604c430780b10b7e011c0c88357001204e40b4859d00c90106020806f009a011c05f800301b20024098819102e20d240c6852706d616d496e92d9183a125c07c8212809b04c403785ff0d1e010402a8003000a011c04d804d0322049c1a4832300b2021405f800304a245648a4806922664b7c03b81a700d501662df80d100b101be020806f009b011c02680fd0107029c109406f808e015400e8003016216fc02c8085000a00240b883d701a20d241919129080e125c02e90bd22da391c2a68f2880b3002400181311916021c0b8884f014e0dec13c805880830154023801d0012000c09885b90082029c05885bf027201bc6458087109e0192037c0550012011c0208349000604c4041801d0b7202c42df80a7027205a419180d1085a036c0bd801d000602c42e78005041e01dc0378e47048e078c0cb83a324ca145a041c01d000604c42dc80b10b7e01540238041014e00240988177027203cc2c2806586f601667fc82d2808304c42dc804d003a0024001807109ba132c35b8371037e12f47c880411fbd0156023801d000604c42e883570b7202c2023c12700aa002409880470b8a16c42ce8059053e0c7c2ce808c80b304c42d88003069a1aac8888c2506a1011e001808300aa0c740048131008e0dec193859d0982340c0328585030a139407580f303e61382023c055063a011c2ce858501ea096a023c13103520b4c0d083470222011c31584ee80ab17340048485068217d40988489033e0a2c004848500aa1bf4601822e80ab04c424483210de249ec238404d86ba049a020c5dd2345007600e804104250076093804100aa000c00e82750a96048c0438728803b007402a81d100120104191827303ae000c02c90d1015e01542bf801d0aca07441918059054e0a0c00d8f29009a03ac0208139001204c405e85850b26167430785d923860cbc0b440bd803a01540e8832300b2000c86893b1009a03ac004804104e603ec0bf831d008204c42ba800906f6007402a81d103ae000c9a7864f05a6045c15e82050dde054202cc04d01d6010409c801d00aa0744004832304e6000c2fd90750c9216bc0bf8ee0809b007402a81d100120104191827303ae000c02682368083007402a81d10006010413f8127258a0c8c0e44041801205c402a8347003a06dc2b2857f0366075c00480030262068c32786430d5601641bd84a905a606842d88319008e0424095848909020b3417f804080b3002402c805f89c24cfc0ac405980aa068c355801d036e)) (q (ReplayFast.packedGroup 6 0x8e05380b7004600c601880a721ee006405b8c9d0006078c05390f7003202dc11281d9221a00ce03580b08063029c87b8019016e004a008c0a7016e0044011c7b91e5e193c89381348023004405380471dea086c77e4011814e02dc00580111dce005c02e90631dd6176c77140118c9e3bb2006c00301b1002e01880b7014e18bc005800d23e6008c008400b816e029c317806f0746418c28c850f0182002c3b44031816e029c317803120c630840604031814e00c4006912d227a011c3294031816e029c3178c9d0876475402f86470e6e11540f3800d23e6449c44b803100225014033403186060bf40cc402984a6365410d8d9a804b005c167805904960ae4483401b817602d404440198006115c39b87af1e26089464e813d0a1e114428b801901ba039417e802d008e000c035811e8033115c06e812c802f046c062822104023b8a009c0030369004605e802d007e0e44289850f06e9003e26083211ff2488c09b93d88003003c00080390386034406d400f8002000c00780d9004600fc8f18391227a030428980d7005a0dcc1fd80af073e0242007c0c70006018c0998417000202bc20880f9002201bc05e80db001e008c25691c5020a022a008c0010006422493a80b08003005c000800300220344065819d1cc600742f28e6f00aa39b2008c0170002004472d8e63043a363a008c0130006013c00b80631842031c00e801902aa01542f28010803314cc69880ad08ba05540428414802f004c00b80dd003200940318c210a6602b40a2814708ba365c5f18415020201fc8c440198026005c00080cb0036051471c40178002000c0c98217002e013c6c684170bbe374200bc19300260004065801b028a38da009c001006e004c00b819303f2032c72e4017802600dc00080cb0469004e01b8001184e00dc00080cb1cd6086c72d40018032000409080010062006408b8013010a41a402a80ee8027034400b4001802e006400980030ac6041c79784430052192432180331f023dfc000804a806700a400b85631e5e017c07380ed020e00c400c800301ba034400e805507da0824113892314da29bc52885df0bca13042b04029802e3cbc07680310032028c00180cf017e08646fa8028806300cc00b801900263e640188ead0146006a019c0130032000c00b81ab014601ca018c0531162059409b8c371dde1c1439b874121a63eea00bc0190146005c0198dd702823ab200bc003006e036401d9131006202ec07f92ad029a118c00b844b0cd20fc2018c0370ac600c201ad02d018100ce04580370ac6028c00180d9009e006400987370f5e1174019821d024d00ce051800301b206ac5f28be71b32379401680e90aba4b8c0b1858300f607848fc803d014100660518003003203640128193042e00cc0a28d94806744c409f8da4804b000c06c8025226202b2018d12707450096428802502863a8200cc031003200cc00181451d2900ce0188019006600d40188019028a004c758855d214a03446fe40358c861b8a019c0190062051403440198062004c0518003006a006c061805d00661cdc06f801900f6012410f81951f85012601a805d01be006403d80131f36155c0b140338062048c05180310036087c05c4031814600c4019801b806a03ac001805d0ac63cbc4588079017615fc08a80e701fe040495690ad052605341409265005a118c00d8183023a185431f858d0a2a00a406e82a7095e19fc0dc830d119500ce018803503f2064c071801300a6000c061823101ba034470f807d015642b40ac86eb1dce1c6408781ac8063004c0c98003027e051473d8e9301a21cdc6fd8ea90aba4292009c0a30062004c0198049032601440a28e8e80a300d4856813f1da5012601981451d2200d4856813f1da900ce0198f4f004a36f2019c193042e36ea009c00300a2064c10b8013006e03645ee8bdf193a02bc00b814522623652009c05103f2064c001805b039e038c02b806d0aca075c0c381250b0637dc009925f006614440e68407009203a47498e871bf608144d3406d828a3a9202bc035024a04fc8568ee680a301440718057028a01a409f803500da087c8568ef080db00d48568ee280d33a8410f8eae80af073c02d80030aca075c09285831bee004c01981cd052e269a028c00301b2042c05640318146000c02b8f57006203646eb8141023202b2018c57100d2000c0e7803103ae04942c18df7002600cc01a81cd25c6082404b8eac8063073c64e8d2f1a6200c4777845d005a03440b280031f3214e4119852900da0fb402a8120806305947cc8539006205d402880d10a5608cc85b807d0e0a1c3436191791b65015e05180570436087407080f71eba045c0e78f330452034471640f78146015c10e80e10ac6045445880030252075c09285831bee00cc01a80f68253000c7a38f0b0452034470840f790964b8c20380f681c3000c01b80d91b7e15c45f38be5193a02bc00b845d226200b46cc80e924ca4b8c0c1801b0362163403f86e8802f022c01d80ff01c204049568017005a118c05083830c7e33ba02bc0a300063d4402b80d91b96049e09d81411dca44c475140578ae2000c7b480570bce3e8a02bc1cf0006075c09285831bee004c02b80331096101c1f6820925063a8a092c05b2305048e09f8ee2822f000c08b821b1ed104867e88fa70436) (q (ReplayFast.packedGroup 5 0x664e889ad13c20c244df4017862600240028a111402283c26a85f3004d000600080230016000406e81c1280500360468020801303740ac800501ea017c004896702c2007403840098016002408a800c801303740ac92810df21f04004400d81ba004c48a400981ba001431a801312190016002805f003a01c4004859318261efc3678c5701250016009800d003a0014004859301ba03d494085850dde24540648a16801b03cc00b4005800a0034335801f01ba056401482db00260bc2006c0050012164c06e815927921bf47ff8c1300310016002800d0033004c50540058056006c0048679005a020c00486630006164c002801700320fe4214802e8033198c0188429003100c600b802f873600ba015c01b012a007c0158a710086093a00dc02d001a0264037801700362eba016c081072a005a006c0090b2600342c28013283d00ae06e8158801b03740ac8337002e00242c9806f0006213c2c28c13051e021c07587b5026e066c7fd815b0146237400686cd134e281c03a814b01490026005806f225200c425d80f50056002402f80dd002e021c04e81530dde3fec0168033123e296c9e5839514a900ce004802b006203d425d808702a61be43e0805f0e8601c40d2801700060ef4032402d805a005a018c02b00be024a015c31300120ddc06e82d9006200cc0ac811325021bc439d80dd0026244448b89070c564a94015810c80670b6c01980f10626004c178802924e61cec378927b140e03b45054033806203c4007c337051a004c4d389af01ea003c35385d90b0900c600b8009005b0e141c381088057005c004838700de0274022912b005500a62698111016500060058001078a002c0148fbd005a00a40058fbd000201d485686e28053002c0008075006242b40018033028a00a2019ce9f0bce3aea018c017004a0f14001813f005100b609f802480533ef47e885e71f05009677a802300063b840058001078a179c77e402380160132009c00b000201dc2c080030025008600580dd0002017c04d80d501e603f40698495011e17bc096816700ee032c20c818100cd0076005811480330074016839f029a0a8a00bc00b0001001e20f80068027008401b401181f6002e008800b014e02dc00980090032005c12b80610b0d005e00980110016005a00cc3cf015e1a2200bc009003a040c06380348027029c05b800b0046004c00c8017193a04dc09d802901ba449c611802480470344005801d0023008c00880230062029c05b8c9d001600cc06e80248067029c05b802300060174831803305a1004601880110016029c05b91050ada0104893813b026e00a2012c0130049) (ReplayFast.packedGroup 3 0x2000c02f80dd01ce034c0468007025a0092001c00100be02bc00880710016000c1908009000a017c07a927b02c21bbc5b580cd01522d92001c009000a017c5b9809f16c5000600080e701da0034009800505b20b6c18980090006285c50284d50be60b9400c400d80260b6400080e700060054007888b0e761cac0068309002d003e0078008802f002400289d9004e278a00ac0050012017c122809f08a5003600480051382027c4dc40018012001402f8003001a00040d282db05b2004c00b802927921bf47fd86f11ffe1ce4148825f0032215c88c808708a606bc4d280151371)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35015 : (runProg 6 (evenMask 217) (s35015,get4 s35015 0) p35015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h56 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4262 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1101,(R Z5384 u20 20),Z1101,Z1101⟩,⟨Z1969,Z6034,Z1969,Z1969⟩,⟨(R Z2970 u60 60),Z6912,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4451,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6244,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3207,Z7183,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5193 u20 20),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1494 93),(R Z5618 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),Z6476,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,(R Z7391 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5279,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5754 u106 106),Z1736,Z1736⟩,⟨(R u124 Z2674 124),Z6704,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3762,Z7671,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z5422,Z1140,Z1140⟩,⟨(R u56 Z2047 56),Z6086,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3030 124),Z6996,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4511,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1352,Z5527,Z1352,Z1352⟩,⟨(R u109 Z2321 109),Z6284,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R Z7249 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z555,Z5212,Z555,Z555⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5654,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2519 113),Z6554,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3531,Z7525,Z3531,Z3531⟩⟩,⟨⟨Z930,(R Z5316 u20 20),Z930,Z930⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5801 u106 106),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2751,Z6765,Z2751,Z2751⟩,⟨Z3847,(R (R Z7747 u64 64) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4363,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z5444,Z1180,Z1180⟩,⟨Z2161,Z6152,Z2161,Z2161⟩,⟨(R u124 Z3081 124),Z7083,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4553,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1400,Z5553,Z1400,Z1400⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6392,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3321,(R Z7291 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5234,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1567 29),Z5679,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),(R Z6624 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3619,(R Z7560 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z980,(R Z5339 u20 20),Z980,Z980⟩,⟨(R u99 Z1852 99),Z5907,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u56 Z2789 56),Z6813,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3879,(R Z7804 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1216 56),Z5468,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u99 Z2235 99),Z6206,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7136 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4651 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),Z5593,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),Z6434,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R Z7342 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5256,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u80 Z1640 80),Z5716,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3716,Z7625,Z3716,Z3716⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5361 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1930,(R Z5998 u104 104),Z1930,Z1930⟩,⟨(R u56 Z2852 56),Z6863,(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z4207,(R Z7839 u64 64),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4274 u20 20),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1111,(R (R Z5398 u20 20) u106 106),Z1111,Z1111⟩,⟨(R Z1974 u104 104),Z6050,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2979,(R Z6951 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z255 14),Z4467,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1299 93),Z5511,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2302 45),Z6256,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3232 u64 64),(R Z7207 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z512,(R Z5197 u20 20),Z512,Z512⟩,⟨(R u93 Z1498 93),Z5624,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),Z6486,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3491,(R Z7493 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z906 u20 20),(R Z5292 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1757,(R Z5769 u106 106),Z1757,Z1757⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3771,(R Z7677 u64 64),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,Z5429,Z1145,Z1145⟩,⟨(R u109 Z2121 109),Z6114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3034 124),(R Z7011 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4518,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1356 u92 92),Z5533,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3296 124),Z7255,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z559 u76 76),Z5217,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z5661,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R Z6566 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3546,(R Z7540 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z934,(R Z5321 u20 20),Z934,Z934⟩,⟨Z1830,Z5809,Z1830,Z1830⟩,⟨Z2770,Z6772,Z2770,Z2770⟩,⟨Z3854,Z7754,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨Z1191,Z5449,Z1191,Z1191⟩,⟨(R Z2211 u35 35),(R Z6168 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u124 Z3089 124),Z7091,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u72 Z382 72),Z4569,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1407 u92 92),(R Z5566 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,Z6402,Z2382,Z2382⟩,⟨Z3331,Z7313,Z3331,Z3331⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5238,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5692 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z6632,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,Z7573,Z3635,Z3635⟩⟩,⟨⟨Z986,(R Z5343 u20 20),Z986,Z986⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨(R u103 Z2829 103),(R Z6840 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3883,(R Z7810 u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4422,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u72 Z1230 72),Z5475,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7151 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z455,(R Z4667 u106 106),Z455,Z455⟩,⟨(R u29 Z1477 29),Z5599,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3386,Z7357,Z3386,Z3386⟩⟩,⟨⟨Z776,(R Z5261 u106 106),Z776,Z776⟩,⟨Z1647,Z5723,Z1647,Z1647⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6672 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3724,Z7645,Z3724,Z3724⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5366 u20 20) u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨(R (R u56 Z2862 56) u64 64),Z6869,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,⟨(R Z4227 u106 106),(R Z7847 u64 64),(R Z4227 u106 106),(R Z4227 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4290 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,(R Z5407 u20 20),Z1122,Z1122⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6064,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2990,Z6964,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z267 14),(R Z4486 u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1315,Z5516,Z1315,Z1315⟩,⟨(R u109 Z2313 109),Z6267,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R Z7219 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z519 12),(R Z5202 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1502 29),(R Z5637 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6538 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩,⟨⟨Z921,Z5298,Z921,Z921⟩,⟨(R (R Z1762 u97 97) u106 106),Z5777,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2731,Z6748,Z2731,Z2731⟩,⟨Z3799,(R Z7681 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4334,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,Z5433,Z1154,Z1154⟩,⟨Z2138,Z6124,Z2138,Z2138⟩,⟨Z3041,(R Z7021 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z328 72),Z4531,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1360,Z5540,Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z6364,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3303 124),(R Z7270 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z563 u76 76),Z5223,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,Z5666,Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R Z6604 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3594,(R (R Z7545 u64 64) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R Z959 u20 20),(R Z5327 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,(R Z5842 u106 106),Z1834,Z1834⟩,⟨Z2780,Z6794,Z2780,Z2780⟩,⟨Z3866,Z7761,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4383,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,Z5455,Z1197,Z1197⟩,⟨Z2219,Z6180,Z2219,Z2219⟩,⟨(R u124 Z3099 124),Z7108,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4595 u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1411 u92 92),Z5575,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),(R Z6418 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,Z7320,Z3339,Z3339⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5245,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5700,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,Z6640,Z2575,Z2575⟩,⟨Z3675,Z7590,Z3675,Z3675⟩⟩,⟨⟨Z1019,(R Z5350 u20 20),Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z5974,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2833 103),Z6844,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨(R Z3911 u20 20),(R Z7822 u64 64),(R Z3911 u20 20),(R Z3911 u20 20)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4435,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1238,(R Z5488 u106 106),Z1238,Z1238⟩,⟨Z2253,Z6220,Z2253,Z2253⟩,⟨(R Z3180 u64 64),Z7165,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4686,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1486 93),Z5606,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6456,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3452,(R Z7371 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5267,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6680,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3738,(R Z7661 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5372 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R u113 Z2927 113),Z6876,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4306 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z5418,Z1133,Z1133⟩,⟨(R (R u103 Z2027 103) u104 104),Z6078,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z3023 u60 60),(R Z6981 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z285 72),Z4495,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1327,Z5522,Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z6274,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,Z7233,Z3258,Z3258⟩⟩,⟨⟨Z531,Z5208,Z531,Z531⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5645,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z7507,Z3505,Z3505⟩⟩,⟨⟨Z925,Z5306,Z925,Z925⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5788,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u56 Z2747 56),Z6757,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3829,(R Z7741 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4349,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,Z5438,Z1165,Z1165⟩,⟨Z2152,(R Z6140 u104 104),Z2152,Z2152⟩,⟨Z3045,(R Z7045 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4546,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u28 Z1370 28),Z5546,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2335 45),Z6380,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R Z7277 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z569 12),(R Z5228 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1557 29),(R Z5673 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),(R Z6612 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,Z7552,Z3614,Z3614⟩⟩,⟨⟨Z968,(R Z5331 u20 20),Z968,Z968⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨(R Z2784 u120 120),(R Z6805 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3875,(R Z7800 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4395 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z5462,Z1201,Z1201⟩,⟨Z2225,Z6188,Z2225,Z2225⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7129 u104 104),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4614,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5587,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6426,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,Z7336,Z3357,Z3357⟩⟩,⟨⟨Z724,Z5249,Z724,Z724⟩,⟨(R u93 Z1595 93),(R Z5710 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),(R Z6652 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,(R Z7607 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z1027,(R Z5354 u20 20),Z1027,Z1027⟩,⟨(R u109 Z1917 109),Z5982,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2844 56),(R Z6857 u104 104),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z4198,(R Z7831 u64 64),Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4446,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1249 u120 120),Z5494,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2273,(R Z6232 u64 64),Z2273,Z2273⟩,⟨Z3195,Z7176,Z3195,Z3195⟩⟩,⟨⟨(R u14 Z477 14),Z4703,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1490 93),Z5611,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2477 80),Z6468,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3458,Z7378,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,Z5742,Z1723,Z1723⟩,⟨(R u124 Z2663 124),Z6690,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3758,(R (R Z7666 u64 64) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5377 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z6024,Z1956,Z1956⟩,⟨Z2942,Z6901,Z2942,Z2942⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4266 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1102,(R Z5385 u20 20),Z1102,Z1102⟩,⟨(R Z1971 u104 104),Z6038,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2972 u60 60),Z6946,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4462,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),Z6246,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,(R Z7187 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5194 u20 20),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5619,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),Z6478,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3467,Z7392,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z5755,Z1737,Z1737⟩,⟨(R Z2677 u120 120),(R Z6708 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3763,(R Z7672 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R Z5424 u106 106),Z1142,Z1142⟩,⟨(R (R Z2052 u8 8) u39 39),Z6090,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3031 124),(R Z7000 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z300,Z4514,Z300,Z300⟩,⟨Z1353,Z5530,Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6288,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3291 124),Z7250,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z556,Z5213,Z556,Z556⟩,⟨(R u93 Z1527 93),(R Z5656 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6556,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3536,Z7526,Z3536,Z3536⟩⟩,⟨⟨Z931,(R Z5317 u20 20),Z931,Z931⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5802,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2754,Z6767,Z2754,Z2754⟩,⟨Z3848,Z7748,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,Z5445,Z1181,Z1181⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,⟨(R u124 Z3083 124),Z7085,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4555,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,Z5554,Z1402,Z1402⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z7307,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z580 12),Z5235,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1568 29),(R Z5687 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R Z7563 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z983,(R Z5340 u20 20),Z983,Z983⟩,⟨(R u99 Z1853 99),Z5935,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u56 Z2796 56),Z6819,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3880,(R Z7806 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4417,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5471,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2238,Z6207,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4654 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z5596,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6436,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,(R Z7354 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z749 u16 16),Z5257,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1641,(R Z5718 u106 106),Z1641,Z1641⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6664,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3718,(R Z7626 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R Z1037 u92 92),(R Z5362 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1931,(R Z6000 u104 104),Z1931,Z1931⟩,⟨(R u56 Z2853 56),Z6864,(R u56 Z2853 56),(R u56 Z2853 56)⟩,⟨Z4211,Z7844,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4277 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5401 u20 20) u106 106),Z1114,Z1114⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R u124 Z2983 124),Z6952,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u14 Z256 14),Z4470,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1307,Z5512,Z1307,Z1307⟩,⟨(R u45 Z2303 45),(R Z6262 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3233 u64 64),Z7208,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z5198 u20 20),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1499 93),(R Z5632 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2504 49),Z6488,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3493,Z7494,Z3493,Z3493⟩⟩,⟨⟨(R Z907 u20 20),(R Z5293 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5772 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2714 113),(R Z6730 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3774,Z7678,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4327,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z5430,Z1146,Z1146⟩,⟨(R u109 Z2122 109),Z6118,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3035 124),(R (R Z7015 u64 64) u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4519,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1357 u92 92),(R Z5535 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2326 109),Z6354,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3297 124),(R Z7256 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z560 u76 76),Z5220,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),Z5662,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),(R Z6567 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3581,(R Z7542 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z936,(R Z5322 u20 20),Z936,Z936⟩,⟨Z1831,Z5810,Z1831,Z1831⟩,⟨Z2777,Z6773,Z2777,Z2777⟩,⟨Z3855,Z7757,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4378,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z5452,Z1193,Z1193⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨(R u124 Z3090 124),(R Z7094 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4582,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1408 u92 92),(R Z5567 u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2383 45),Z6404,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z7314,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5240 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1582 93),Z5693,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z6634,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,Z7576,Z3639,Z3639⟩⟩,⟨⟨Z988,(R (R Z5345 u20 20) u106 106),Z988,Z988⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨(R u103 Z2830 103),Z6841,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3884,(R (R Z7811 u64 64) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z141,Z4426,Z141,Z141⟩,⟨Z1232,Z5476,Z1232,Z1232⟩,⟨(R u12 Z2246 12),Z6214,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3158,Z7152,Z3158,Z3158⟩⟩,⟨⟨Z459,(R Z4669 u106 106),Z459,Z459⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5601 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2457 u16 16),(R Z6446 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3388,Z7358,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5262,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1648 80),Z5724,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3733,Z7646,Z3733,Z3733⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5367 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1941,Z6008,Z1941,Z1941⟩,⟨(R (R u56 Z2864 56) u64 64),Z6872,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,⟨Z4230,(R Z7848 u64 64),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4293 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z5410 u20 20),Z1125,Z1125⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6070 u104 104),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2997 u106 106),(R Z6970 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4487 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1321 28),Z5519,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2314 109),Z6268,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z7228,Z3242,Z3242⟩⟩,⟨⟨(R u12 Z520 12),(R Z5203 u20 20),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5638,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),(R Z6540 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R Z7504 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z922,Z5301,Z922,Z922⟩,⟨(R (R Z1763 u97 97) u106 106),Z5778,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2734,Z6752,Z2734,Z2734⟩,⟨Z3800,Z7682,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4335,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,Z5434,Z1155,Z1155⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨Z3042,Z7029,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z329 72),Z4533,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1363 28),Z5541,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u45 Z2331 45),Z6374,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3306,(R (R Z7271 u64 64) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z564,Z5224,Z564,Z564⟩,⟨(R u29 Z1554 29),Z5667,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),(R Z6606 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,Z7546,Z3595,Z3595⟩⟩,⟨⟨(R Z960 u20 20),(R Z5328 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1835,(R Z5845 u106 106),Z1835,Z1835⟩,⟨(R Z2781 u120 120),(R Z6798 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3868,(R Z7762 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4386,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,(R Z5457 u106 106),Z1198,Z1198⟩,⟨(R u99 Z2220 99),Z6182,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7110 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u72 Z391 72),Z4599,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1412,Z5579,Z1412,Z1412⟩,⟨(R u45 Z2395 45),(R Z6420 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3341,Z7322,Z3341,Z3341⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5246,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z5701,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),Z6644,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,Z7592,Z3677,Z3677⟩⟩,⟨⟨Z1021,(R Z5351 u20 20),Z1021,Z1021⟩,⟨(R u109 Z1906 109),Z5976,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2835 u120 120),Z6846,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨(R Z4190 u20 20),Z7825,(R Z4190 u20 20),(R Z4190 u20 20)⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4442 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1239 72),(R Z5489 u106 106),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u12 Z2255 12),Z6222,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3181 u64 64),(R Z7166 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4687,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1487 93),Z5607,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6462 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3454,(R Z7372 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z830,Z5268,Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,Z6682,Z2628,Z2628⟩,⟨Z3739,(R Z7662 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5373 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6016,Z1947,Z1947⟩,⟨(R u113 Z2933 113),(R Z6877 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4310 u20 20),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1134,Z5419,Z1134,Z1134⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R u124 Z3026 124),(R Z6993 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4506,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1341,Z5523,Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6276,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,Z7234,Z3259,Z3259⟩⟩,⟨⟨Z550,Z5209,Z550,Z550⟩,⟨(R u29 Z1507 29),Z5646,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z6548,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z7508,Z3506,Z3506⟩⟩,⟨⟨Z926,Z5312,Z926,Z926⟩,⟨(R u99 Z1799 99),(R Z5796 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u56 Z2748 56),Z6758,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3830,(R Z7742 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z3051,Z7055,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z334 72),Z4547,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6382,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3318,(R Z7282 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5229,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1564 29),Z5674,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R Z6614 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3615,Z7553,Z3615,Z3615⟩⟩,⟨⟨Z969,(R Z5334 u20 20),Z969,Z969⟩,⟨(R u99 Z1846 99),Z5856,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2785,Z6808,Z2785,Z2785⟩,⟨Z3876,(R Z7801 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4399,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z5463,Z1203,Z1203⟩,⟨(R u99 Z2229 99),Z6194,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7130,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z406,Z4615,Z406,Z406⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5588,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2411 109),Z6428,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,Z7338,Z3359,Z3359⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5251 u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1604,Z5711,Z1604,Z1604⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,(R (R Z7611 u64 64) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z1028,(R (R Z5356 u20 20) u106 106),Z1028,Z1028⟩,⟨Z1924,Z5984,Z1924,Z1924⟩,⟨(R u56 Z2846 56),(R Z6858 u104 104),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z4202,Z7833,Z4202,Z4202⟩⟩⟩,⟨⟨⟨Z194,Z4447,Z194,Z194⟩,⟨Z1254,Z5497,Z1254,Z1254⟩,⟨(R u124 Z2274 124),Z6238,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3199,Z7178,Z3199,Z3199⟩⟩,⟨⟨(R u14 Z478 14),Z4707,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1491 93),Z5612,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2480 80),Z6470,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3460,(R Z7382 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5275,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,Z5745,Z1733,Z1733⟩,⟨Z2664,Z6692,Z2664,Z2664⟩,⟨Z3759,Z7667,Z3759,Z3759⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5380 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1957,(R Z6026 u64 64),Z1957,Z1957⟩,⟨Z2946,Z6907,Z2946,Z2946⟩,(R Z4253 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4270 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,(R Z5388 u20 20),Z1107,Z1107⟩,⟨(R Z1972 u104 104),Z6046,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z2973 124),Z6947,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z244,Z4463,Z244,Z244⟩,⟨(R u93 Z1292 93),Z5509,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),Z6248,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,Z7203,Z3209,Z3209⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5195 u20 20),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1496 93),Z5620,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2497 49),Z6480,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3488,Z7489,Z3488,Z3488⟩⟩,⟨⟨Z883,Z5283,Z883,Z883⟩,⟨Z1750,Z5759,Z1750,Z1750⟩,⟨(R u49 Z2682 49),(R Z6712 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3764,Z7673,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4319,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,Z5425,Z1143,Z1143⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨(R u124 Z3032 124),(R Z7009 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z314,Z4515,Z314,Z314⟩,⟨(R Z1354 u92 92),Z5531,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6292 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3293,Z7251,Z3293,Z3293⟩⟩,⟨⟨Z557,(R Z5215 u106 106),Z557,Z557⟩,⟨(R u93 Z1528 93),Z5657,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z6560,Z2522,Z2522⟩,⟨Z3538,(R Z7530 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z932,(R Z5318 u20 20),Z932,Z932⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨Z2768,Z6769,Z2768,Z2768⟩,⟨Z3849,Z7749,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4367,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,(R Z5447 u106 106),Z1183,Z1183⟩,⟨Z2199,Z6156,Z2199,Z2199⟩,⟨(R u124 Z3084 124),(R Z7087 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4562 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1403,Z5557,Z1403,Z1403⟩,⟨(R u109 Z2358 109),(R Z6398 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,Z7308,Z3326,Z3326⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5236,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1569 29),(R Z5688 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R Z7570 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z984,(R Z5341 u20 20),Z984,Z984⟩,⟨(R u99 Z1854 99),Z5954,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u103 Z2827 103),(R Z6821 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3881,(R (R Z7807 u64 64) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1228,Z5472,Z1228,Z1228⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7146 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4655 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),Z5597,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6438,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3384,Z7355,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z755 80),Z5258,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1642 80),Z5719,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3719,(R Z7629 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1038,(R Z5363 u20 20),Z1038,Z1038⟩,⟨Z1936,Z6002,Z1936,Z1936⟩,⟨(R u56 Z2856 56),Z6867,(R u56 Z2856 56),(R u56 Z2856 56)⟩,⟨Z4215,(R Z7845 u64 64),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4278 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1117,(R Z5403 u20 20),Z1117,Z1117⟩,⟨(R Z1976 u104 104),Z6056,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z2985 124),Z6953,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u14 Z264 14),Z4474,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u28 Z1309 28),(R Z5514 u106 106),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u45 Z2306 45),(R Z6264 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3234 u64 64),Z7210,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z515 12),(R Z5199 u20 20),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1500,(R Z5633 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R Z6490 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z7495,Z3495,Z3495⟩⟩,⟨⟨Z908,(R Z5296 u106 106),Z908,Z908⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z5773 u106 106),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2719 113),Z6738,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3793,Z7679,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,Z5431,Z1147,Z1147⟩,⟨(R u109 Z2128 109),Z6120,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3037,Z7016,Z3037,Z3037⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4526 u106 106),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1358,Z5536,Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z6356,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,(R Z7265 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z561 u76 76),Z5221,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),Z5663,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),(R Z6568 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R Z7543 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z957 u20 20),(R Z5325 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,Z5816,Z1832,Z1832⟩,⟨Z2778,Z6774,Z2778,Z2778⟩,⟨Z3857,(R Z7758 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4381,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1195,Z5453,Z1195,Z1195⟩,⟨(R Z2214 u35 35),Z6172,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u124 Z3092 124),(R Z7099 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u72 Z385 72),Z4583,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1409 u92 92),(R Z5570 u106 106),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2385 45),Z6410,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3335,Z7316,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5241,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),Z5696,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2558 113),Z6636,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,(R Z7577 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z1016,(R Z5346 u20 20),Z1016,Z1016⟩,⟨(R Z1870 u104 104),Z5966,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2831,Z6842,Z2831,Z2831⟩,⟨Z3885,(R (R Z7816 u64 64) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4427,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u72 Z1233 72),Z5479,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u12 Z2249 12),Z6216,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3176,Z7153,Z3176,Z3176⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4671 u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1484 93),Z5602,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3434,(R Z7361 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5263,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1652 80),(R Z5732 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6676,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3735,Z7647,Z3735,Z3735⟩⟩,⟨⟨Z1042,(R Z5368 u20 20),Z1042,Z1042⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R Z6873 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4294 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R Z5411 u20 20),Z1128,Z1128⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6072 u104 104),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2999,(R Z6974 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z276 72),Z4493,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1322 28),Z5520,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2315 109),Z6270,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,(R Z7230 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u12 Z522 12),(R Z5206 u20 20),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1504 29),Z5641,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),Z6542,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,Z7505,Z3501,Z3501⟩⟩,⟨⟨Z923,Z5302,Z923,Z923⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5781,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2742,Z6754,Z2742,Z2742⟩,⟨Z3823,(R Z7684 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4342 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R Z5436 u106 106),Z1158,Z1158⟩,⟨Z2150,Z6132,Z2150,Z2150⟩,⟨Z3043,(R Z7030 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4534,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u28 Z1368 28),Z5542,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2332 45),Z6376,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3309 124),Z7272,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u12 Z567 12),Z5225,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),Z5670,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R Z6608 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,Z7547,Z3596,Z3596⟩⟩,⟨⟨Z962,(R Z5329 u20 20),Z962,Z962⟩,⟨Z1836,(R Z5846 u106 106),Z1836,Z1836⟩,⟨(R Z2782 u120 120),Z6799,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3873,(R Z7797 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4387,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,Z5458,Z1199,Z1199⟩,⟨(R u99 Z2223 99),Z6184,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7111,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4602,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u28 Z1414 28),Z5580,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2398 45),Z6422,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R Z7324 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5247,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5707,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2577 49),Z6648,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3690,(R Z7596 u64 64),Z3690,Z3690⟩⟩,⟨⟨Z1022,(R Z5352 u20 20),Z1022,Z1022⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5978,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2841 56),(R Z6847 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨(R Z4191 u20 20),(R Z7826 u64 64),(R Z4191 u20 20),(R Z4191 u20 20)⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4443 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u72 Z1241 72),(R Z5492 u106 106),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u12 Z2257 12),Z6224,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3182 u64 64),(R Z7169 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4691,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1488 93),Z5608,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2471 80),(R Z6464 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3455,(R (R Z7376 u64 64) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5270 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6683,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3741,(R Z7663 u104 104),Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6020,Z1948,Z1948⟩,⟨(R u113 Z2934 113),(R Z6882 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4311 u20 20),Z35,Z35⟩,⟨Z1136,Z5420,Z1136,Z1136⟩,⟨(R u56 Z2042 56),Z6082,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3028 124),Z6994,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4507,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,(R Z5525 u106 106),Z1350,Z1350⟩,⟨(R u109 Z2319 109),Z6278,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z7235,Z3260,Z3260⟩⟩,⟨⟨Z551,Z5210,Z551,Z551⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5652,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),Z6550,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,(R Z7511 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z927,(R Z5313 u20 20),Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5797 u106 106),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u56 Z2749 56),Z6759,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3842,(R Z7743 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1170,Z5442,Z1170,Z1170⟩,⟨Z2158,Z6148,Z2158,Z2158⟩,⟨(R u124 Z3079 124),Z7056,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4549,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1376,Z5550,Z1376,Z1376⟩,⟨(R u45 Z2337 45),Z6384,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z574 12),Z5230,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),Z5675,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),(R Z6616 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3617,(R Z7556 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z971,(R Z5335 u20 20),Z971,Z971⟩,⟨(R u99 Z1847 99),Z5862,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2786 u120 120),(R Z6810 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3877,(R (R Z7802 u64 64) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4402,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u56 Z1205 56),Z5464,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u99 Z2230 99),Z6196,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3105,Z7131,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z408 1),Z4618,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),Z5589,(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6430,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3372,Z7339,Z3372,Z3372⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5252,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6656,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3710,Z7612,Z3710,Z3710⟩⟩,⟨⟨Z1031,(R Z5357 u20 20),Z1031,Z1031⟩,⟨Z1925,Z5990,Z1925,Z1925⟩,⟨(R u56 Z2847 56),(R Z6861 u104 104),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z4203,Z7835,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4449,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 Z2276 124),Z6240,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3205,(R Z7180 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4730,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),Z5615,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),Z6472,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3462,(R Z7387 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5276,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5746,Z1734,Z1734⟩,⟨(R u124 Z2668 124),Z6696,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3760,Z7668,Z3760,Z3760⟩⟩,⟨⟨Z1091,(R Z5381 u20 20),Z1091,Z1091⟩,⟨Z1967,(R Z6028 u64 64),Z1967,Z1967⟩,⟨Z2965,(R Z6909 u104 104),Z2965,Z2965⟩,(R Z4254 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4271 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,(R (R Z5397 u20 20) u106 106),Z1108,Z1108⟩,⟨(R Z1973 u104 104),Z6048,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z2976 124),Z6949,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z247,Z4466,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5510,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2299 45),Z6254,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z7205,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5196 u20 20),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1497 93),Z5623,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2500 49),Z6484,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3489,Z7491,Z3489,Z3489⟩⟩,⟨⟨(R Z904 u20 20),Z5284,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1751,Z5760,Z1751,Z1751⟩,⟨(R u113 Z2708 113),Z6714,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3765,Z7674,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,Z5426,Z1144,Z1144⟩,⟨(R u45 Z2084 45),Z6108,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),(R Z7010 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4517,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1355 u92 92),Z5532,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3294,Z7253,Z3294,Z3294⟩⟩,⟨⟨Z558,Z5216,Z558,Z558⟩,⟨(R u93 Z1530 93),Z5658,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z7539 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z933,(R (R Z5320 u20 20) u106 106),Z933,Z933⟩,⟨Z1829,Z5806,Z1829,Z1829⟩,⟨Z2769,(R Z6771 u104 104),Z2769,Z2769⟩,⟨Z3850,(R Z7753 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z87,Z4370,Z87,Z87⟩,⟨Z1187,Z5448,Z1187,Z1187⟩,⟨(R Z2210 u35 35),Z6164,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u124 Z3086 124),Z7089,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4563 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1406,Z5558,Z1406,Z1406⟩,⟨(R u109 Z2363 109),(R Z6400 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z7312 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5237,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1580 93),(R Z5691 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6630,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,Z7571,Z3633,Z3633⟩⟩,⟨⟨Z985,(R Z5342 u20 20),Z985,Z985⟩,⟨Z1858,Z5958,Z1858,Z1858⟩,⟨Z2828,Z6822,Z2828,Z2828⟩,⟨Z3882,(R Z7808 u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4419,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1229,(R Z5474 u106 106),Z1229,Z1229⟩,⟨Z2243,Z6210,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7147 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4666 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),Z5598,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),Z6440,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,Z7356,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z756 80),Z5259,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1646 80),Z5720,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2612 113),(R Z6670 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,(R Z7644 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5364 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1937,Z6004,Z1937,Z1937⟩,⟨(R u56 Z2859 56),(R Z6868 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩,⟨Z4219,Z7846,Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4286 u20 20) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R Z5406 u20 20),Z1119,Z1119⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6062,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u124 Z2987 124),(R Z6958 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4478,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u28 Z1311 28),Z5515,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6266,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3235 u64 64),Z7217,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5201 u20 20) u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1501 29),(R Z5636 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z6492 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,(R Z7500 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z920,(R Z5297 u106 106),Z920,Z920⟩,⟨(R Z1761 u97 97),Z5774,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2720 113),Z6741,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3794,Z7680,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4331,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R (R Z2133 u97 97) u106 106),Z6122,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3038,Z7017,Z3038,Z3038⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4527 u106 106),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1359 u92 92),Z5537,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2329,Z6362,Z2329,Z2329⟩,⟨(R u124 Z3302 124),(R Z7266 u104 104),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z562 u76 76),Z5222,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1552 u78 78),(R Z5665 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2527 49),(R Z6602 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R Z7544 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z958 u20 20),(R Z5326 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1833,(R Z5841 u106 106),Z1833,Z1833⟩,⟨Z2779,(R Z6778 u64 64),Z2779,Z2779⟩,⟨Z3861,Z7760,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,Z5454,Z1196,Z1196⟩,⟨(R u99 Z2217 99),Z6178,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u124 Z3095 124),(R Z7106 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4587,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1410 u92 92),(R Z5571 u106 106),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2386 45),Z6412,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5242,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5697,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2574,Z6638,Z2574,Z2574⟩,⟨Z3671,(R Z7589 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z1018,(R Z5347 u20 20),Z1018,Z1018⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5968,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2832 103),Z6843,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3886,Z7818,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4430,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1235 72),Z5480,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u12 Z2251 12),Z6218,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3179 u64 64),(R Z7157 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4675,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1485 93),Z5603,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6454,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3451,(R Z7370 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5266,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1654 u92 92),(R Z5733 u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3737,(R Z7660 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5371 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R u113 Z2921 113),Z6875,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4295 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R Z5417 u20 20),Z1132,Z1132⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6074,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z277 72),Z4494,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1323 28),Z5521,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2316 109),Z6272,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3247,Z7231,Z3247,Z3247⟩⟩,⟨⟨Z524,(R Z5207 u20 20),Z524,Z524⟩,⟨(R u29 Z1505 29),Z5642,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,Z7506,Z3503,Z3503⟩⟩,⟨⟨Z924,Z5305,Z924,Z924⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5782,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2743,(R Z6756 u104 104),Z2743,Z2743⟩,⟨Z3827,(R Z7687 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4345,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z5437,Z1160,Z1160⟩,⟨Z2151,(R Z6138 u104 104),Z2151,Z2151⟩,⟨Z3044,Z7043,Z3044,Z3044⟩⟩,⟨⟨(R u72 Z332 72),Z4535,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 Z1369 28),(R Z5544 u106 106),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6378,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3314 u120 120),Z7273,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5226,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1556 29),Z5671,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R Z6610 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,(R Z7551 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z967,(R Z5330 u20 20),Z967,Z967⟩,⟨Z1837,(R Z5852 u106 106),Z1837,Z1837⟩,⟨(R Z2783 u120 120),Z6801,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3874,(R Z7798 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4394 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z5459,Z1200,Z1200⟩,⟨(R u99 Z2224 99),Z6186,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7117 u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4603,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5586,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2409 109),Z6424,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7328,Z3352,Z3352⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5248,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5708,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),(R Z6651 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3691,(R Z7605 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z1025,(R Z5353 u20 20),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5980,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2843 56),(R Z6856 u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z4194,(R Z7829 u64 64),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4445,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u72 Z1244 72),(R Z5493 u106 106),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u12 Z2260 12),Z6228,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3183,Z7175,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z475 12),Z4702,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),(R Z5610 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2474 80),Z6466,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3456,Z7377,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5271,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨(R u124 Z2662 124),Z6684,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3756,(R Z7665 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5376 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z6022,Z1950,Z1950⟩,⟨(R u113 Z2939 113),Z6887,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4313,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,Z5421,Z1139,Z1139⟩,⟨(R u56 Z2044 56),Z6084,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3029 124),Z6995,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z292,Z4510,Z292,Z292⟩,⟨Z1351,Z5526,Z1351,Z1351⟩,⟨(R u109 Z2320 109),Z6280,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,(R Z7237 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z554,Z5211,Z554,Z554⟩,⟨(R u29 Z1509 29),Z5653,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3528,(R Z7523 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z929,(R Z5314 u20 20),Z929,Z929⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5800 u106 106),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u56 Z2750 56),(R Z6763 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3845,(R Z7746 u104 104),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,Z5443,Z1172,Z1172⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R u124 Z3080 124),Z7064,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4551,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1380,(R Z5552 u106 106),Z1380,Z1380⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6386,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3320,Z7285,Z3320,Z3320⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5233,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1566 29),Z5678,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R Z6620 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3618,Z7559,Z3618,Z3618⟩⟩,⟨⟨Z979,(R Z5338 u20 20),Z979,Z979⟩,⟨(R u99 Z1848 99),Z5868,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2787,Z6811,Z2787,Z2787⟩,⟨Z3878,(R Z7803 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4403,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),Z5467,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u99 Z2233 99),(R Z6202 u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7132,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z4619,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5592,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),Z6432,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,Z7341,Z3373,Z3373⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5253,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5715,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6658,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,(R Z7617 u64 64),Z3715,Z3715⟩⟩,⟨⟨Z1034,(R Z5358 u20 20),Z1034,Z1034⟩,⟨Z1928,Z5992,Z1928,Z1928⟩,⟨(R u56 Z2850 56),(R (R Z6862 u64 64) u104 104),(R u56 Z2850 56),(R u56 Z2850 56)⟩,⟨Z4206,(R Z7836 u64 64),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4450,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5501,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 Z2285 124),Z6242,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3206,Z7181,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4731,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),Z5616,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z6474,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z7390,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5278 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨(R u124 Z2669 124),(R Z6700 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3761,Z7670,Z3761,Z3761⟩⟩,⟨⟨Z1095,(R (R Z5383 u20 20) u106 106),Z1095,Z1095⟩,⟨Z1968,Z6030,Z1968,Z1968⟩,⟨(R Z2969 u60 60),Z6910,(R Z2969 u60 60),(R Z2969 u60 60)⟩,(R Z4258 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35015 ok35015)
