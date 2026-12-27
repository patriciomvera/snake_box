import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 135255500439656) (lf 57349)) (node (lf 10773348927599370608644) (lf 6420223628153316507676) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35737953443865) (lf 1044920335768289302) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 1153029266276384782) (lf 761883) (lf 761883))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 105565330604086) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592311) (lf 1107993270875504708) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1044925280483049504) (lf 1925351) (lf 1925351))) (node (node (lf 44533509529617) (lf 7084234350616960499728) (lf 44533509529617) (lf 44533509529617)) (node (lf 97318524510375) (lf 7527082324569524437036) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874311) (lf 107756703186952) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 8560081973902582349860) (lf 16040943787) (lf 16040943787))) (node (node (lf 819738705199775878) (lf 112159850332176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93091568007182266614972436) (lf 91269867290632) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510223433) (lf 639588115048153100) (lf 6510223433) (lf 6510223433)) (node (lf 16577880247) (lf 134152230699056) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 9297969746852769595420) (lf 30239724199943) (lf 30239724199943)) (node (lf 864792845495992472) (lf 747687708499165220) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 738671705165398036) (lf 1810525) (lf 1810525))) (node (node (lf 86321394720901) (lf 3408215) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 138552156323916) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238511067168) (lf 15838576667) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241477) (lf 11811553312) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 138550008840236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127557309112516) (lf 140748494503944) (lf 127557309112516) (lf 127557309112516)) (node (lf 1135037413930598604) (lf 135250937036836) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 31338296188937) (lf 94568200896536) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759972) (lf 828747552983023628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 140746883858444) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 9076734934150581715000) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 98967321215016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1548459) (lf 891803996086911014) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 127553281785876) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 9297933724652820332584) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336097181701) (lf 639588113840177160) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798663) (lf 1071964470836232224) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657363) (lf 7527028265980833103888) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 7896161325630509187124) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344237589254090412032012) (lf 936849882931986440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880243) (lf 7674728331454972461094) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 6715389545532692463640) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 792718756098211854) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509764628) (lf 8707908114877520871436) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248936159) (lf 127556503011396) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 123156845821996) (lf 31339370061861) (lf 31339370061861)) (node (lf 8389107765) (lf 1107982275759226928) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600452128) (lf 101165136543766) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 44531361898509) (lf 3424633) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707655931444491223180) (lf 7822284270745919422504) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1026937276964839556) (lf 1044913185854963720) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047028777) (lf 16509747232) (lf 7047028777) (lf 7047028777))) (node (node (lf 6641530511650192507012) (lf 9297942718657935556624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1071971067906097160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664461525) (lf 9003074048749571244070) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 53328528777241) (lf 7822338305145354944536) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953558581) (lf 882790749048438804) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 1098956382188863502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 129755660517446) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 17181802604) (lf 1138821)) (node (lf 99517145063557) (lf 7527028272577902870556) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288719541) (lf 140747891458070) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 8707800029585975410702) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143965709) (lf 3490125) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521160357) (lf 1490998) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575599) (lf 1044943975603830854) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 792724797103849504) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 8264825971336519286800) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524477583) (lf 105564659515436) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 127550328406024) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 101166076067876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 963870386017198214) (lf 138548129792016) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134702591025331) (lf 108862053597192) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395921) (lf 78074720927756) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805189939383) (lf 1153049059767681072) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794660253702) (lf 8265006121918684200988) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 516157) (lf 891802896575283236) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 9932374036) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479126669) (lf 3440987) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053937981860438154) (lf 138552827412566) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 141300197744817) (lf 16510050422) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 140749299908640) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161436819) (lf 100065222246416) (lf 14161436819) (lf 14161436819)) (node (lf 35737416622125) (lf 116559910174766) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 11140382728) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 1153049058962374692) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424645268) (lf 10403020812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 96766418878476) (lf 16309199059) (lf 16309199059)) (node (lf 14020088513050675216444) (lf 135252279214136) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652230) (lf 112161460944936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1564827) (lf 1071947981182058534) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 9003074038853966594068) (lf 16980353181) (lf 16980353181))) (node (node (lf 96216999387275) (lf 3211625) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125925) (lf 95668786282536) (lf 130303739125925) (lf 130303739125925)) (node (lf 11953940565911115702276) (lf 792710503452475400) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577798375) (lf 1044943972181000224) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670547) (lf 6420241635954756255760) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524493969) (lf 105565330604086) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912724082829) (lf 140749836845064) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566579) (lf 108862791794726) (lf 8389566579) (lf 8389566579))) (node (node (lf 85837127663781805736280084) (lf 6715425574329711493144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 135802102669463) (lf 936833944174329870) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1153055654421626892) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999085758) (lf 135253084520516) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 79791760605869319544422404) (lf 3506497) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 105564793733166) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559221) (lf 936849887965347896) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474257) (lf 108861718052886) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 26940249612303) (lf 3219847) (lf 26940249612303) (lf 26940249612303)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 127008023060679) (lf 140747017928712) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108541542600) (lf 1071986461069115424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 9297969740255699828752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 15838576648) (lf 7449747527) (lf 7449747527)) (node (lf 1135041812513980628) (lf 7674728336952530599984) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 35736342700049) (lf 138548666662936) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737953558569) (lf 1044920335634071572) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164759) (lf 7231871352502177021966) (lf 135804116164759) (lf 135804116164759)) (node (lf 3482023) (lf 17181491270) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 17181884534) (lf 1204363)) (node (lf 125905692565637) (lf 9297915703657241051164) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115288719513) (lf 101165472088096) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 1153035863346249742) (lf 1810587) (lf 1810587))) (node (node (lf 80999653353768227677749252) (lf 3539279) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957412) (lf 123158187999296) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1564847) (lf 140750777180230) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 11140382752) (lf 7047258149) (lf 7047258149))) (node (node (lf 96766755192972) (lf 6198808649475800924176) (lf 96766755192972) (lf 96766755192972)) (node (lf 96218744414351) (lf 7822338316140471222316) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614661) (lf 17180131336) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016824868412175078228012) (lf 1153029267752779812) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13745439023113) (lf 6715317487938654404632) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 130852286480392) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724066449) (lf 738667307118886924) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986815033) (lf 107764488110136) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 109961632350236) (lf 96218610196615) (lf 96218610196615)) (node (lf 516147) (lf 1071946881670430756) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 9002758786880050085908) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 6641602578033813061672) (lf 26941055082509) (lf 26941055082509)) (node (lf 869299194305118384) (lf 140753058881640) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 12348489760) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465171) (lf 116557896908816) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622097) (lf 7527136372163099492404) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388921925) (lf 140748628738056) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 8560081975002093977638) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165338640532) (lf 1245208) (lf 101165338640532) (lf 101165338640532)) (node (lf 30239992635415) (lf 1098963530625744908) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 101164465455116) (lf 16309182611) (lf 16309182611)) (node (lf 1153060609204256988) (lf 108864805060676) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 855787295240175770) (lf 828759098861748272) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778327) (lf 828744798566613014) (lf 778327) (lf 778327))) (node (node (lf 783705509597364358) (lf 3195245) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130304007577765) (lf 7822230227550390878248) (lf 130304007577765) (lf 130304007577765)) (node (lf 117111478853765) (lf 1044912086343319560) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 1062963868517138464) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525703317) (lf 7527046280379342618640) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 140750642249736) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 9076734924254977064998) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572181645) (lf 7379517368183718068248) (lf 121506572181645) (lf 121506572181645)) (node (lf 135801968320663) (lf 1098963530759962638) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 82472901722126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249050849) (lf 1153055658179723332) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 80396297311661228071944203) (lf 3195205) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57727649128457) (lf 1425454) (lf 57727649128457) (lf 57727649128457)) (node (lf 12685058221) (lf 1107986673805738040) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 135249997512726) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 26939175837705) (lf 3441021) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060967) (lf 9298113868637915480104) (lf 61026184060967) (lf 61026184060967)) (node (lf 117661167575174) (lf 9932275720) (lf 117661167575174) (lf 117661167575174)) (node (lf 128108541313192) (lf 6494001601647080685604) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 47832446984211) (lf 7379562399781945344016) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 107762542403652) (lf 1482805) (lf 1482805)) (node (lf 7449862215) (lf 2097160) (lf 7449862215) (lf 7449862215)) (node (lf 1135041811574325428) (lf 108863462883376) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10625756950164750401552) (lf 100066027552796) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 3825655849) (lf 738675561106538518) (lf 3825655849) (lf 3825655849)) (node (lf 999917328870719638) (lf 96766553096206) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211529) (lf 129756331606096) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682362613892) (lf 94568469331996) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 101716973658265) (lf 1269792) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 134149948997646) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787531) (lf 3424597) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485291) (lf 1638472) (lf 3154485291) (lf 3154485291)) (node (lf 96716463925156082222497824) (lf 1098992668690514000) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564517) (lf 1107976775717404704) (lf 7852564517) (lf 7852564517))) (node (node (lf 114361021636750) (lf 7379400270195359711248) (lf 114361021636750) (lf 114361021636750)) (node (lf 7010555477762724118670) (lf 116559775957036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114362699792580) (lf 11006148616) (lf 114362699792580) (lf 114362699792580)) (node (lf 139104127590605) (lf 127554355527716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301641) (lf 8264843990133075312664) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996881045) (lf 85221546655756) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912656949392) (lf 9395503116) (lf 114912656949392) (lf 114912656949392)) (node (lf 206716105719864) (lf 108863999754296) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 117658213859356) (lf 127004935774343) (lf 127004935774343)) (node (lf 417835) (lf 140748495216676) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 7674728321559367811092) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 7822194198753371848744) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1153027620231119024) (lf 140753461534830) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 936856480001851424) (lf 7047274567) (lf 7047274567))) (node (node (lf 46732801155093) (lf 6346436645261274316816) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416572945) (lf 7527172400960118521908) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388872717) (lf 1044931877552914440) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 7084306412609045069848) (lf 237595) (lf 237595)) (node (lf 93696104730989123407855638) (lf 698140415144149006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 8707800028486463782924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1139544861982818492) (lf 8560226106682844512324) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40133315338245) (lf 3391803) (lf 40133315338245) (lf 40133315338245)) (node (lf 57727649128487) (lf 105564659515436) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575901) (lf 11812429872) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 90170020102166) (lf 1843297) (lf 1843297))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8264961092519480180776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1026937276964864197) (lf 792711602964119560) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15503777959) (lf 15570108448) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626117) (lf 7084333429808762830864) (lf 99516339626117) (lf 99516339626117)) (node (lf 864788446912544912) (lf 138551351017536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886822541) (lf 140750776483848) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 17181229094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990895282651873420) (lf 8265006119719660945432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9076626847213796245654) (lf 738675560972320788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 936826793187606542) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 8781587036667273412678) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (node (lf 16980091053) (lf 13154607172) (lf 16980091053) (lf 16980091053)) (node (lf 1594336947366314084) (lf 792723697592205344) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 44533509398541) (lf 3383707) (lf 44533509398541) (lf 44533509398541)) (node (lf 34637770711055) (lf 7084333445201925619756) (lf 34637770711055) (lf 34637770711055)) (node (lf 1646665) (lf 90162369658888) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707610890496253411364) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 105562780467216) (lf 118207768879239) (lf 118207768879239)) (node (lf 64324987297813) (lf 85222083428360) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1099008059235991560) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 9002947953457562779696) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773132750418941878276) (lf 123155772080156) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4362543157) (lf 882790749182656534) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 7674674275065304383502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490059) (lf 17181573200) (lf 3490059) (lf 3490059)))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 17181769832) (lf 90119)) (node (lf 99517413531813) (lf 6641584557038233780252) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362543145) (lf 1071941933532561430) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 108861181181966) (lf 778323) (lf 778323))) (node (node (lf 24740957888523) (lf 3391821) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521160359) (lf 112162400469046) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592303) (lf 140750642962500) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1062939679260966944) (lf 1990887) (lf 1990887))) (node (node (lf 82209907429036952849072140) (lf 7379382255796850196496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 97318524510351) (lf 98967589650476) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535120453641) (lf 108856349032456) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 8707655926492527198244) (lf 15772246187) (lf 15772246187))) (node (node (lf 963853893275631750) (lf 116557896908816) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593222676) (lf 96767425511432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 6493893502061884063756) (lf 5436416017) (lf 5436416017)) (node (lf 16577781975) (lf 135251742343216) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 833265998702641304) (lf 792723704772952100) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321749) (lf 792714901499150356) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 1736788) (lf 11745452171) (lf 11745452171)) (node (lf 11806208974138999439392) (lf 15838961772) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241445) (lf 1044931877552914464) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161191059) (lf 94567664025616) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 98967723868206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 792724797103849480) (lf 630859) (lf 630859)) (node (lf 1135037413930598572) (lf 17181212708) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10330428900450345598996) (lf 95667712540696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857885867424759956) (lf 882790748511567884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 90169349013516) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 127555697705016) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531660455) (lf 100066832859176) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1548443) (lf 936839992360697894) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 129752305074196) (lf 14832803997) (lf 14832803997))) (node (node (lf 3154255887) (lf 3309923) (lf 3154255887) (lf 3154255887)) (node (lf 97318390292621) (lf 6641611585233067819048) (lf 97318390292621) (lf 97318390292621)) (node (lf 11953868503918762827780) (lf 76967961526280) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986798631) (lf 140750642249760) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190675) (lf 7822176171160722800656) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 12348489736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143888187405) (lf 7527046284777389129752) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505339063) (lf 828747553117241358) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 9003056020057410568204) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248936127) (lf 129755526299716) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 79790579942186610048679940) (lf 3408193) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 1409068) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094009373) (lf 140749300785200) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457250336) (lf 9002839852772854530070) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 18143082831881) (lf 3449251) (lf 18143082831881) (lf 18143082831881)) (node (lf 8707709976289488486540) (lf 7896071247040891846696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1630279) (lf 1062927584632881160) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 2097184) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822122132367603810436) (lf 7084360451406527102992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 116561923440716) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1098992666072973320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664461493) (lf 1153051258119880742) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 35736342732817) (lf 112160387203096) (lf 35736342732817) (lf 35736342732817)) (node (lf 31339772813353) (lf 891797948303196180) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248573974) (lf 140747018076174) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293443) (lf 130855172161606) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 17181818990) (lf 1204357)) (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 101717107974313) (lf 90170355646496) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 8781587005880947834894) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521225897) (lf 138550679928886) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581247) (lf 1071965573368102982) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 828753594659684384) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 83572547584016) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403519221927) (lf 7527172396562072010796) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 129749620097032) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 8560118002699601379364) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963870385950048390) (lf 85772107743256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99517816152213) (lf 114359611817992) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 8707502790911056789516) (lf 53331750363153) (lf 53331750363153)) (node (lf 1112522164304265398) (lf 8781713125362212110384) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764806) (lf 105563585773596) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 499763) (lf 11007123492) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 1044916484389994516) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552868493) (lf 3473755) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 1835104) (lf 1417261) (lf 1417261)) (node (lf 106115557171377) (lf 1071984265065775208) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 882806686598234144) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365777) (lf 117659421818926) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772246155) (lf 1044926379994693640) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 9003074047650059616292) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640532) (lf 112160387203096) (lf 101165338640532) (lf 101165338640532)) (node (lf 1499191) (lf 1044920335097200652) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8707655913298387664908) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050138345532) (lf 17181376568) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 1466539) (lf 1098969578946330662) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9076897043945958047764) (lf 1826911) (lf 1826911))) (node (node (lf 96216999387271) (lf 3309929) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125901) (lf 9297942731852075089960) (lf 130303739125901) (lf 130303739125901)) (node (lf 117111747322053) (lf 828739301008310280) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 140750776483872) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283283) (lf 6641602564839673528336) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783057) (lf 116560447045686) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871749) (lf 936856480001851400) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679253) (lf 1153030367398641702) (lf 7852679253) (lf 7852679253))) (node (node (lf 85837127663781805736280076) (lf 7084360455804573614104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 135801968418983) (lf 10403037198) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 675618011578810382) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753998954686) (lf 17181474884) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 79791760605869320014209030) (lf 3522881) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 112161863598126) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559213) (lf 12349300792) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 9076734915458884042774) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44532435656719) (lf 3375485) (lf 44532435656719) (lf 44532435656719)) (node (lf 26941189349415) (lf 112161460944936) (lf 26941189349415) (lf 26941189349415)) (node (lf 118210990497927) (lf 882786895388639240) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542568) (lf 1099008059235991584) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7822230220957885309060) (lf 7084369458605781860368) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16308953267) (lf 85221681618958) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 15972810760) (lf 5436399631) (lf 5436399631)) (node (lf 1135041812513980596) (lf 107763951239216) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 53328528744465) (lf 92369446043676) (lf 53328528744465) (lf 53328528744465)) (node (lf 35737953558553) (lf 1071941933398343700) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 91268994875406) (lf 135804653068487) (lf 135804653068487)) (node (lf 3514795) (lf 1153051260267364422) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 80273610948740) (lf 3391773) (lf 9076897090125446414440) (lf 80273610948740)) (node (lf 810742502202318980) (lf 6641602571436743295004) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 101717107875993) (lf 107762541953056) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827027) (lf 127552879132686) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279962468516) (lf 1572928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1581121) (lf 13959913552) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1044926379994693664) (lf 7315693637) (lf 7315693637))) (node (node (lf 114358941237388) (lf 6346382602065745772560) (lf 114358941237388) (lf 114358941237388)) (node (lf 131403384971431) (lf 7896125292435443646508) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 747687700647411720) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 108862657576996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759301653) (lf 7084252369413516525592) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973625493) (lf 698136016963354636) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 792710503452639244) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852597305) (lf 8707746009480191049784) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 112160655638556) (lf 127005338443943) (lf 127005338443943)) (node (lf 516139) (lf 1098968479434702884) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 96766955749396) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416805) (lf 7084324435803647606824) (lf 59926672416805) (lf 59926672416805)) (node (lf 9445602264933595545776) (lf 1099008059235991579) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1044936275599491104) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 123154966773776) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605737) (lf 7822284277342989189172) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551710789) (lf 828759092217905160) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877742) (lf 8707655927592038826022) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12349284502) (lf 138548666662936) (lf 12349284502) (lf 12349284502)) (node (lf 65424633159703) (lf 1107970729880502284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089988771796639890) (lf 107761535320076) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153060609204256956) (lf 9002902928456405270596) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 95669054717996) (lf 57727112241189) (lf 57727112241189)) (node (lf 1548349) (lf 882802294390292528) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 936831191234117654) (lf 15101321431) (lf 15101321431))) (node (node (lf 95667176464522) (lf 3244397) (lf 95667176464522) (lf 95667176464522)) (node (lf 130304007577741) (lf 8264952085320225423400) (lf 130304007577741) (lf 130304007577741)) (node (lf 125908377247941) (lf 1062926485121237000) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1071971067906097184) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 7822194185559232315408) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751733905) (lf 116561118134336) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301325) (lf 936857579513495560) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389566517) (lf 127554489745446) (lf 8389566517) (lf 8389566517))) (node (node (lf 846763051944411276) (lf 100065759117336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7010591510958326464662) (lf 1107970730014720014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 792711602964267022) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249050817) (lf 114362497499206) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 100067638165556) (lf 57728185999369) (lf 57728185999369)) (node (lf 12685058205) (lf 140749837656120) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 17181098006) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 44531361882121) (lf 3473789) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060943) (lf 117659019165736) (lf 61026184060943) (lf 61026184060943)) (node (lf 126457260597382) (lf 1098959680723648520) (lf 126457260597382) (lf 126457260597382)) (node (lf 128108407095464) (lf 6789149506826970382372) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 100615582834835) (lf 7527136352371890192400) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638464533) (lf 130852286586990) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 1062977062656868360) (lf 7449665551) (lf 7449665551)) (node (lf 2023543) (lf 114361021104176) (lf 2023543) (lf 2023543))) (node (node (lf 10625756967207516176400) (lf 105563585773596) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 3825655833) (lf 747682760361295894) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951382) (lf 8560081961807954444302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 130855843250256) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 2483101701) (lf 3522845) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049348) (lf 95667980976156) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115288604825) (lf 127553751547936) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 135249460641806) (lf 1728667) (lf 1728667))) (node (node (lf 95118293049483) (lf 3490133) (lf 95118293049483) (lf 95118293049483)) (node (lf 7181033515) (lf 116561923440716) (lf 7181033515) (lf 7181033515)) (node (lf 11806208975238779568176) (lf 1107999867945271376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 140748628738080) (lf 6778560549) (lf 6778560549))) (node (node (lf 114361021636748) (lf 7822122127965194256400) (lf 114361021636748) (lf 114361021636748)) (node (lf 8781505959783715651750) (lf 9298113870836938735660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747652) (lf 1044925280483049480) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 129753378816036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619751945) (lf 85772107743256) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702859460757) (lf 738675560435449868) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329734800) (lf 1062926485121400844) (lf 123159329734800) (lf 123159329734800)) (node (lf 206715971502136) (lf 1153030368606601272) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 94905178124558540946620442) (lf 792724804284579878) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 9002893894868871446548) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046286980976582794) (lf 3490145) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307651620) (lf 7895981175048344272936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1153027620096901296) (lf 1108019659154571380) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 13153894432) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465157) (lf 6420223621556246741008) (lf 29139004465157) (lf 29139004465157)) (node (lf 91880723694654925561987088) (lf 7822320306140008218676) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 59928820162573) (lf 1062946276330831880) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 8560118003799113007142) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286299) (lf 7822176175558769311768) (lf 1286299) (lf 1286299)) (node (lf 101717107957927) (lf 85221680873486) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200348022960848916) (lf 127552744914956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249001711) (lf 8707800059272789360708) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 22541666230281) (lf 3440955) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 112161729380396) (lf 31338833174537) (lf 31338833174537)) (node (lf 8389140541) (lf 1044931880975925296) (lf 8389140541) (lf 8389140541)) (node (lf 53332555735073) (lf 91269531746326) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304812884109) (lf 100066832859176) (lf 130304812884109) (lf 130304812884109)) (node (lf 954875284611965060) (lf 828740400519954440) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9076870068535266164902) (lf 15838576672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670533) (lf 7379481334988652527632) (lf 117108525670533) (lf 117108525670533)) (node (lf 864788446912512144) (lf 112163608428616) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8707854109071898132676) (lf 13959299080) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576213) (lf 8707908129171172032550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9076653869361651826838) (lf 747682760227078164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 9529720846) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 9002947965552190685254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 101716168335525) (lf 117659824472116) (lf 101716168335525) (lf 101716168335525)) (node (lf 16980091037) (lf 1044942876092203076) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 828752495148040224) (lf 1892581) (lf 1892581))) (node (node (lf 26940249612297) (lf 5756068777307456864272) (lf 26940249612297) (lf 26940249612297)) (node (lf 61026049777679) (lf 7527055302971760164908) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120453701) (lf 91262015504392) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 9002758795676143108132) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 9298023783451228373008) (lf 118209782161559) (lf 118209782161559)) (node (lf 93089501971846011145191444) (lf 85222217662472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 140753326931976) (lf 5436448841) (lf 5436448841)) (node (lf 7986667575) (lf 127555160834096) (lf 7986667575) (lf 7986667575))) (node (node (lf 10773348927599370633253) (lf 1277980) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 31339638497305) (lf 891797948437413910) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 101164599672846) (lf 778333) (lf 778333)) (node (lf 3522827) (lf 9003074071839315427408) (lf 3522827) (lf 3522827)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490065) (lf 134156257230956) (lf 1161938600137375748)) (node (lf 95119098552453) (lf 7084306414808068325404) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362543129) (lf 1098963531296833558) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 1153030365788028942) (lf 778315) (lf 778315))) (node (node (lf 42333143932939) (lf 3440973) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716705222821) (lf 116560447045686) (lf 101716705222821) (lf 101716705222821)) (node (lf 4228309039) (lf 936857584546742342) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1071946878649925664) (lf 1990891) (lf 1990891))) (node (node (lf 82209907429036952849072136) (lf 7526956208386795044880) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403519221931) (lf 7527091331768779194412) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 114354578259976) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458493610) (lf 9002803831672416895012) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 963870386017198226) (lf 9298113855443775946768) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101716973740197) (lf 101165472088072) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 6789041407241773760524) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 17181311024) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012546469894) (lf 7379562406379015110684) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 864792845495894168) (lf 828752501791981604) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321741) (lf 891794094777696276) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772016811) (lf 138552693194836) (lf 15772016811) (lf 15772016811)) (node (lf 106115691389105) (lf 15973179502) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 1062946276330831904) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 105564793733166) (lf 1450033) (lf 1450033)) (node (lf 614411) (lf 828753594659684360) (lf 614411) (lf 614411)) (node (lf 1067481769849749676) (lf 8707908128071660404772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330428900450345598984) (lf 98966247473176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002839869819446395028) (lf 891797947766325260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12470512451469814947858) (lf 6789194529629104635916) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 14020088513050675347548) (lf 129754720993336) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583082487942) (lf 105564391079976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1564851) (lf 11141341222) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 134150351650836) (lf 16980353229) (lf 16980353229))) (node (node (lf 3154239495) (lf 3342691) (lf 3154239495) (lf 3154239495)) (node (lf 130304007577771) (lf 7084333443002902364200) (lf 130304007577771) (lf 130304007577771)) (node (lf 11953940561512800755716) (lf 738667307118723080) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6912794663) (lf 936857579513495584) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235091) (lf 92368640737296) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524526737) (lf 138550545711156) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 1044936275599491080) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019665060905138) (lf 8707745999584586399782) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 85835946946058649289785356) (lf 94568200896536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 101717107859607) (lf 882790748645785614) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 9003074034455920082956) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847519) (lf 130855037943876) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 138550008840236) (lf 57727649128485) (lf 57727649128485)) (node (lf 8389107757) (lf 882806692436803640) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323032608) (lf 9076626829067826954262) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 26939175854089) (lf 3539321) (lf 26939175854089) (lf 26939175854089)) (node (lf 8707709974640019669132) (lf 105564391079976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839069255) (lf 1098956382188716040) (lf 5839069255) (lf 5839069255)) (node (lf 128108608430249) (lf 1071984262045827104) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7822230220957885309074) (lf 7822230214356251344912) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1107999865461932040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664330421) (lf 8560118009296671146032) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 53328528777233) (lf 116558433779736) (lf 53328528777233) (lf 53328528777233)) (node (lf 31339772813337) (lf 936833944576983060) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 7231862345302922264590) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 134153707094086) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 135256305746036) (lf 1138823)) (node (lf 99517413499013) (lf 8264898035527627112476) (lf 99517413499013) (lf 99517413499013)) (node (lf 101717107974297) (lf 91269867290656) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 9002947934765865107470) (lf 1810643) (lf 1810643))) (node (node (lf 42333143932933) (lf 3408207) (lf 42333143932933) (lf 42333143932933)) (node (lf 828759099802173604) (lf 112163071557696) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12819292335) (lf 1098987171132375110) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 882796790993436704) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559503) (lf 9297843639466133225488) (lf 114910844559503) (lf 114910844559503)) (node (lf 131404458762415) (lf 7822320301741961707564) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729796874249) (lf 130849265942536) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 8707691955289546227748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1253401) (lf 6198808653873847435288) (lf 1253401) (lf 1253401)) (node (lf 134702322573461) (lf 1269768) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 666609712812425228) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986913385) (lf 9003074054247129382960) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 7527172387765978988572) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 499739) (lf 1044925283906158628) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 140747420729364) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049477) (lf 3490139) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 2064508) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197728441) (lf 1099005862830047336) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 891813885987192864) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 138550143057966) (lf 35737416622121) (lf 35737416622121)) (node (lf 128656552321162) (lf 1062940778772611080) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449927727) (lf 6789194543922755797030) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268885140) (lf 116558433779736) (lf 10268885140) (lf 10268885140)) (node (lf 31339772698647) (lf 1062934733606715404) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 9002803818478277361676) (lf 16309215443) (lf 16309215443)) (node (lf 114852565098911132447113276) (lf 8707908139066776682552) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (node (lf 1466523) (lf 1107976778201088038) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1153055654958497812) (lf 6510338135) (lf 6510338135))) (node (node (lf 783705509597364358) (lf 3342697) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915728511141) (lf 6715425583125804515368) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840344261) (lf 936825693675814920) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 13959299104) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321931657349) (lf 7084324422609508073488) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766697) (lf 138550679928886) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886871693) (lf 13153894408) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679221) (lf 114360350015526) (lf 7852679221) (lf 7852679221))) (node (node (lf 85837127663780156267462668) (lf 7379508360984463310872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 135801968418967) (lf 1044920335231418382) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364932) (lf 7231799294908138962958) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753462083774) (lf 9003074065242245660740) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 116559910174766) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559197) (lf 1044936279022436408) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 129752439291926) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44533509398543) (lf 3391869) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637904994343) (lf 8265096200508301541416) (lf 34637904994343) (lf 34637904994343)) (node (lf 127008023044231) (lf 891794094777597960) (lf 127008023044231) (lf 127008023044231)) (node (lf 1049465172316979368) (lf 140753326932000) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 7527091316375616405520) (lf 1237015) (lf 1237015)) (node (lf 16308920467) (lf 91269867986982) (lf 16308920467) (lf 16308920467)) (node (lf 7449747471) (lf 16375513096) (lf 7449747471) (lf 7449747471)) (node (lf 1135041812513849524) (lf 9002893910262034235440) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 53330676293657) (lf 94568469331996) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362543159) (lf 1098963531162615828) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 6789194530728616263694) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 1153055658313941062) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1153055660864077932) (lf 1089541)) (node (lf 1026919682631073957) (lf 7379472334386467536924) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 106115288703145) (lf 108862053597216) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 129751902421006) (lf 1827019) (lf 1827019))) (node (node (lf 86321394720907) (lf 3342675) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936280432255142) (lf 138551351017536) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 35738221944865) (lf 1044949473161969744) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693605) (lf 1071947978161569824) (lf 7315693605) (lf 7315693605))) (node (node (lf 936845489248256140) (lf 6641530507245635469328) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384971407) (lf 112161729380396) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 792723697592205320) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 1153030367264423972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768329) (lf 7379400274593406222360) (lf 18143619768329) (lf 18143619768329)) (node (lf 134702591025317) (lf 698139315498287116) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085524113) (lf 882782497342226444) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693418338862825528) (lf 1153029269094957112) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 516123) (lf 1107975678689460260) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 101165002326036) (lf 8389369885) (lf 8389369885))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416781) (lf 7379472340983537303592) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620231151800) (lf 1099009161364930670) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 140749836845088) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 1179664) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055115281) (lf 105565196386356) (lf 26941055115281) (lf 26941055115281)) (node (lf 42336231399437) (lf 936845484885409800) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 9002803832771928522790) (lf 1990771) (lf 1990771))) (node (node (lf 12349284500) (lf 6641584554839210524696) (lf 12349284500) (lf 12349284500)) (node (lf 93694038668630720082395158) (lf 140747891376140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 7674737324360576057356) (lf 1744981) (lf 1744981)) (node (lf 1153060609204125884) (lf 1153030369411907652) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061863) (lf 98967589650476) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362575925) (lf 891809493645049904) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 10066591766) (lf 1843423) (lf 1843423))) (node (node (lf 95667176464518) (lf 3309933) (lf 95667176464518) (lf 95667176464518)) (node (lf 103915460010125) (lf 9297969753449839362088) (lf 103915460010125) (lf 103915460010125)) (node (lf 117111747289221) (lf 1098955282677071880) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1098992666072973344) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108257235077) (lf 94567664025616) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544936) (lf 9298113881832055013440) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306155323533) (lf 13288128520) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 130853024677926) (lf 7852564533) (lf 7852564533))) (node (node (lf 990878240020267148) (lf 7379562404179991855128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9076653869361651925158) (lf 698140415546802196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 828740400520101902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 8560226107782356140102) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 89464347826474012186542088) (lf 105565196386356) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16980091061) (lf 891820488761327684) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652176) (lf 9003056025554968707094) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 26940249612301) (lf 3506557) (lf 26940249612301) (lf 26940249612301)) (node (lf 25841409253391) (lf 123156577386536) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035945575462789254) (lf 10066509832) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925227) (lf 91270471270436) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879251) (lf 7822284257551779889168) (lf 118207768879251) (lf 118207768879251)) (node (lf 64325255864357) (lf 85221546491912) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 1099005860212703240) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7986896983) (lf 8560226095687728234544) (lf 7986896983) (lf 7986896983))) (node (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 35737953542185) (lf 792718756635082774) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 8707655914397899292686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 134154378182736) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 4630585349) (lf 3244321) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 7379508363183486566428) (lf 1368103) (lf 1368103)) (node (lf 7084382990303170461848) (lf 130852286480416) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1663131) (lf 9003056021156922195982) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093899) (lf 3539285) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 117661435084876) (lf 11745468587) (lf 11745468587)) (node (lf 11806208975238779568160) (lf 140751448268880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 828759092217905184) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570207763) (lf 8264843985735028801552) (lf 5570207763) (lf 5570207763)) (node (lf 8781442908838841073806) (lf 117659287601196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 127556839325892) (lf 1062939679260966920) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307497500845) (lf 130852890460196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31338296188949) (lf 9297861658262689251352) (lf 31338296188949) (lf 31338296188949)) (node (lf 134702322458773) (lf 747682759690207244) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329702032) (lf 1071933684510359564) (lf 123159329702032) (lf 123159329702032)) (node (lf 1024123) (lf 114361557975096) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 94569274638376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564861) (lf 828753601303609382) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 7674737328758622568468) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980775231620) (lf 3514795) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 8264916056523206393896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613893) (lf 140753864188020) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1044942872669356064) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 7084306408210998558736) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 112162266251316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 59928551661581) (lf 1098975073886666760) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 8707691956389057855526) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 101717107957911) (lf 738675560569667598) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 129751768203276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001695) (lf 9002947964452679057476) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 40133852274697) (lf 3506491) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 116559775957036) (lf 57728185999399) (lf 57728185999399)) (node (lf 4094074925) (lf 1071953478740197424) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 96767089967126) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 18143082831885) (lf 3277175) (lf 18143082831885) (lf 18143082831885)) (node (lf 6936768500368374268044) (lf 7379562412976084877352) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1026932878649892996) (lf 936826793187459080) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 15972810784) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 7527055287578597376016) (lf 117110136348821) (lf 117110136348821)) (node (lf 864788446778294416) (lf 116561655005256) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8117504253868195217548) (lf 1044949469739221000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576181) (lf 9003056034351061729318) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143888220177) (lf 7822320290746845429784) (lf 18143888220177) (lf 18143888220177)) (node (lf 9076653868811560468630) (lf 792718756500865044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1062927584633028622) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 9076734941847163109446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624500363) (lf 3293511) (lf 13624500363) (lf 13624500363)) (node (lf 128104447402149) (lf 1474612) (lf 128104447402149) (lf 128104447402149)) (node (lf 9298023808193998979228) (lf 1071964473856475204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925349) (lf 882795691481792544) (lf 1925349) (lf 1925349))) (node (node (lf 44532435656713) (lf 83572547584016) (lf 44532435656713) (lf 44532435656713)) (node (lf 91276186993368266130636814) (lf 95669054717996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 96760244731912) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1153012775078117412) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145171) (lf 7527172381168909221904) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 10402136072) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 140753461166088) (lf 6510223437) (lf 6510223437)) (node (lf 13798700558169410289718) (lf 129754184122416) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10773348923201055662084) (lf 138548935098396) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 3825639465) (lf 936833944711200790) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 107761669537806) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 129757942218856) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 1106053) (lf 3522833) (lf 135255768875116) (lf 1106053)) (node (lf 125905692598437) (lf 7379454319987958022172) (lf 125905692598437) (lf 125905692598437)) (node (lf 3825541145) (lf 1107970730551590934) (lf 3825541145) (lf 3825541145)) (node (lf 680011) (lf 114358739402766) (lf 680011) (lf 680011))) (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289445) (lf 117659958689846) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575607) (lf 13288824902) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 140748494503968) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 82209907429036952849055752) (lf 7822104113566684741648) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015240155303) (lf 100067101294636) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 262152) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1153018272636338212) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 117657408552976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 107762541953032) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 7674485122781442850828) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 9003056039848619868208) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109426215) (lf 7822284264148849655836) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 864792845361676440) (lf 882795697320525860) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389402717) (lf 936830091722489876) (lf 8389402717) (lf 8389402717))) (node (node (lf 95118293082253) (lf 3391835) (lf 95118293082253) (lf 95118293082253)) (node (lf 15771984011) (lf 1753174) (lf 15771984011) (lf 15771984011)) (node (lf 141300197744825) (lf 16375832692) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 1098975073886666784) (lf 15906676933) (lf 15906676933))) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 112161863598126) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772262603) (lf 936839987327189000) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930401964) (lf 9003056033251550101540) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330428900450345582600) (lf 100065759117336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9002857884217955877012) (lf 936833944040112140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 7674638245168773726220) (lf 14430150867) (lf 14430150867)) (node (lf 14020088513050675347516) (lf 134152767569976) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764917767) (lf 3309873) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981128999046) (lf 109962437656616) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1564843) (lf 1044926383417786406) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 17181081620) (lf 14832738461) (lf 14832738461))) (node (node (lf 9961448974183116652550) (lf 3178857) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 7822203205952626606120) (lf 95119232770189) (lf 95119232770189)) (node (lf 11953940565910847266820) (lf 747674506507681800) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16040927463) (lf 13288128544) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626131) (lf 9297915697060171284496) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 7379562420672666271798) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323595) (lf 1062950674377408520) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 7674737338654227218470) (lf 2007157) (lf 2007157))) (node (node (lf 85837127537679366701088780) (lf 6715398552731947221016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 135802102669479) (lf 891797947900542990) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 1153051256375050252) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999085790) (lf 134153572876356) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 100067235512366) (lf 31338833158153) (lf 31338833158153)) (node (lf 8389107741) (lf 891813891691561016) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 107762206408726) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898505) (lf 3187075) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707709976289488437388) (lf 7527172394363048755240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027736550504451858438) (lf 1107963581577674760) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108474212521) (lf 140753058463776) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7822230218758660702340) (lf 98965710602256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308936883) (lf 138552693194836) (lf 16308936883) (lf 16308936883)) (node (lf 6376005703) (lf 15570108424) (lf 6376005703) (lf 6376005703)) (node (lf 134705544077493) (lf 1153022671488221232) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 53330676293661) (lf 117657945423896) (lf 53330676293661) (lf 53330676293661)) (node (lf 3825655861) (lf 10403086356) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 90169483231246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 135253218738246) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 17181868148) (lf 1204359)) (node (lf 125906229502117) (lf 92369446043676) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288719529) (lf 96767425511456) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 9076734911060837531662) (lf 1810635) (lf 1810635))) (node (node (lf 42334217805837) (lf 3457359) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009301034123428) (lf 116561118134336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1564855) (lf 1107994370387132486) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 936839987327189024) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559501) (lf 85771570872336) (lf 114910844559501) (lf 114910844559501)) (node (lf 131403519221903) (lf 109962706092076) (lf 131403519221903) (lf 131403519221903)) (node (lf 12101424440460528091144) (lf 134148203479048) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13429720636300764741676) (lf 107763145932836) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 18143619768341) (lf 6346382606463792283672) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447589) (lf 127553751547912) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 82472767504396) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913337) (lf 7674728341350577111096) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 7822320292945868685340) (lf 100617059377319) (lf 100617059377319)) (node (lf 1007677) (lf 1062939682415673380) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 9002749779680795328532) (lf 6241820701) (lf 6241820701))) (node (node (lf 112710479093893) (lf 3539291) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403964965) (lf 6420241649148895789096) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197695665) (lf 1108013062084804712) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 936849882931986464) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944596496403) (lf 112159850332176) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941189333009) (lf 7084369478396991160372) (lf 26941189333009) (lf 26941189333009)) (node (lf 1679437) (lf 1098969576328445960) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 96768163708966) (lf 16040943791) (lf 16040943791))) (node (node (lf 101165338640532) (lf 123155503644696) (lf 101165338640532) (lf 101165338640532)) (node (lf 65424767508519) (lf 1071941932861472780) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 7674674273965792755724) (lf 14430134419) (lf 14430134419)) (node (lf 141304224719085) (lf 7674737355146901635140) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 1376296) (lf 31338833174565) (lf 31338833174565)) (node (lf 1400987) (lf 140748629696550) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 792716001010778134) (lf 794719) (lf 794719))) (node (node (lf 79174434898054) (lf 3178861) (lf 79174434898054) (lf 79174434898054)) (node (lf 97318390243469) (lf 7084360464600666636328) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713432342661) (lf 9395339272) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 1044949469739221024) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339658901) (lf 7379472327789397770256) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 109964048269376) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323589) (lf 1098986069003108360) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566565) (lf 9002947947960004640806) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386137229) (lf 7084369463003828371480) (lf 103914386137229) (lf 103914386137229)) (node (lf 135802505322663) (lf 1071941932995690510) (lf 135802505322663) (lf 135802505322663)) (node (lf 990909030104334484) (lf 7674521152677973508110) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135255903944894) (lf 1153051260133146692) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1006739467) (lf 3178821) (lf 1006739467) (lf 1006739467)) (node (lf 57728186064937) (lf 117659421818926) (lf 57728186064937) (lf 57728186064937)) (node (lf 16980123837) (lf 1071957876786708536) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 134150485868566) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 18143082815497) (lf 3416479) (lf 18143082815497) (lf 18143082815497)) (node (lf 26941189316623) (lf 116559507521576) (lf 26941189316623) (lf 26941189316623)) (node (lf 126458200129735) (lf 936830091722391560) (lf 126458200129735) (lf 126458200129735)) (node (lf 1049465172316979368) (lf 140753863868448) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47832447000599) (lf 100065222246416) (lf 47832447000599) (lf 47832447000599)) (node (lf 1089971177462849682) (lf 96767426125872) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449698375) (lf 16509747208) (lf 7449698375) (lf 7449698375)) (node (lf 1103514964915290292) (lf 7674737344151785357360) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 53330676293649) (lf 98966515908636) (lf 53330676293649) (lf 53330676293649)) (node (lf 31339772715033) (lf 85222217744406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951430) (lf 7674638246268285353998) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178761) (lf 127557308317776) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 872488965) (lf 3473693) (lf 872488965) (lf 872488965)) (node (lf 1026915284316102788) (lf 7527046286976412385308) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115288703129) (lf 114359611818016) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 130851414065166) (lf 1826971) (lf 1826971))) (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936280432255140) (lf 112163608428616) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 35737953509409) (lf 1071971070926241872) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564549) (lf 1098969576328445984) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256140) (lf 7084252365015470014480) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384938639) (lf 9298077842039919706156) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 828752495148040200) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 114360215797796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31338296188951) (lf 7526974227183351070744) (lf 31338296188951) (lf 31338296188951)) (node (lf 134702591025301) (lf 698140415009931276) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 936825693675978764) (lf 123159329734856) (lf 123159329734856)) (node (lf 206716105818168) (lf 7674737348549831868472) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 882795696851353733) (lf 3522857) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1007679) (lf 140748495478820) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 7305793440084505690132) (lf 15101305045) (lf 15101305045))) (node (node (lf 7526974222789667537028) (lf 3440993) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 7527046293573482151976) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620231151792) (lf 1108016360619688046) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 891820483057057824) (lf 7986815079) (lf 7986815079))) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605713) (lf 9298023803242437673012) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 11811553288) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 7674674288259443916838) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 6715371531134182948888) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 698139315632504846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 108861046964236) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060608667254972) (lf 114362363281476) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 891803995751956615) (lf 3359035) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 26940786663433) (lf 100067101294636) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362575917) (lf 936845489918836784) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 140747554947094) (lf 1827031) (lf 1827031))) (node (node (lf 95667109314694) (lf 3285391) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304812884133) (lf 7084369471799921393704) (lf 130304812884133) (lf 130304812884133)) (node (lf 125908377182341) (lf 78067473170440) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 140751447654432) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136316053) (lf 6715398548333900709904) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 117660629778496) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306960629957) (lf 1098987168514752520) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 134151559610406) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873428) (lf 7822284261949826400280) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9076653869361651925142) (lf 85222083526676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 882783596853854222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304224555201) (lf 8707800060372300988486) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 89464347826477860678565896) (lf 112162266251316) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12684992669) (lf 936856485035114564) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 747687700647411744) (lf 843877) (lf 843877))) (node (node (lf 44532435656717) (lf 3539325) (lf 44532435656717) (lf 44532435656717)) (node (lf 61026049810471) (lf 138549740404776) (lf 61026049810471) (lf 61026049810471)) (node (lf 126458200121478) (lf 140747554865160) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449976939) (lf 8560036937906308562980) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 8265006115321614434320) (lf 100615582834823) (lf 100615582834823)) (node (lf 64325255864341) (lf 85221680726024) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 140753058463752) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986896951) (lf 8707800048277673082928) (lf 7986896951) (lf 7986896951))) (node (node (lf 29140078370853) (lf 116558702215196) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953542169) (lf 828747553654112278) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 9002803819577788989454) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326217) (lf 135253889826896) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 98966515908636) (lf 30239724216359) (lf 30239724216359)) (node (lf 864792845495992488) (lf 17181138976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 999920077649821850) (lf 82473304375316) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234443) (lf 1671244) (lf 11611234443) (lf 11611234443)) (node (lf 11806208975238779502624) (lf 15570526312) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443580645) (lf 936845484885409824) (lf 16443580645) (lf 16443580645))) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 9298167914032467279916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 127557309112518) (lf 1098968476816801800) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127393965) (lf 134151425392676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759285257) (lf 92369177608216) (lf 31337759285257) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 792718755963994124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229187940496) (lf 1098955282677235724) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007731) (lf 9002947957855609290808) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 95668786282536) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548467) (lf 882796796832153638) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 108861583835156) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980976582788) (lf 3539297) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238057828838834188) (lf 94569274638376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 46734412161093) (lf 140753998405750) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1062957271447273504) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840614172431630340) (lf 7379454313390888255504) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908654132681310224) (lf 9298077846437966217268) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100344827939109294114947140) (lf 140749299908616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880275) (lf 9076626837863919976486) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 9297915701458217795608) (lf 1269899) (lf 1269899)) (node (lf 135802102669491) (lf 747682759824424974) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726246480931749908) (lf 134149814779916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001663) (lf 9076734940747651481668) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 40134926016521) (lf 3350935) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 4094074909) (lf 1098975076504469552) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348640) (lf 7674674279463350894614) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 26939175854093) (lf 3408249) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488486564) (lf 7527136365566029725736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1026937276696404100) (lf 9529573384) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274569) (lf 16375513120) (lf 7047274569) (lf 7047274569))) (node (node (lf 117110136283269) (lf 95667175669776) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1062963868517138440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134706483601589) (lf 1153049059096592422) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 35736342732825) (lf 109961363914776) (lf 35736342732825) (lf 35736342732825)) (node (lf 1515577) (lf 828747553519894548) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1071934784021987342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 127556637229126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7453250302387237781643) (lf 3539273) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222823) (lf 138550545711156) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564735) (lf 1098986071620747332) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 11006148640) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398537) (lf 6641512492847125954576) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122169894) (lf 7084360466799689891884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 101158828113928) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 96768029491236) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145159) (lf 109960827043856) (lf 118209782145159) (lf 118209782145159)) (node (lf 93091568025198314593337364) (lf 90170355646472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448785) (lf 140753863868424) (lf 5436448785) (lf 5436448785)) (node (lf 16577880279) (lf 130853695766576) (lf 16577880279) (lf 16577880279))) (node (node (lf 10773348927599102173188) (lf 6346436651858344083484) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 3825639449) (lf 10403102742) (lf 3825639449) (lf 3825639449)) (node (lf 1007709) (lf 8707745986390446866446) (lf 1007709) (lf 1007709)) (node (lf 3244301) (lf 134155988795496) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p36078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac55551a18dae09228cfc9fb03ba26c28cec7d50ce54476244911ca33718dc31c84e0a33311ac33ac48b096d19ce33a860b0ce521564718854a32f190c2505195a32a465c0f789a8a32f26bc8cac1eb03d22a420ecc1bb03b126664cc81ef03d607944c9519380e602da8c8c1bf037602da8c7c5a90e89463603980cea3170e1c0b05189853e004a8c3c7bb0e8946161d7822aa3071224258518185d21cca8bfd00d0f263ea28bec04909cd45ee1b184509f471e3c7d151798886113c16e51778066058a8bac6d30d0d45ce0ca83b300c645c6115916fa0621fba8afc50322bd26164c289690ea225924c2c7530eae26128b6c067104320848b5c8e90fe1211646d8844a2d31b8c1149031118d21064738840a2bf457c8b4806690f321e48b4c8e70fdd459e0078011019d459614e8318a2c723c444cc8e311314586343873f0c3d457e414887904561dec273515d868a0d044905147a28e276e4ed89faa2b72aac4ecc9d91269456636386ea968f0fcc2028b468403427410051578906126a8aac8b50cbd454e3708ae491c323c43cb87e78fce23828a8c6270f49453e4738878a29b45348a78e93049a3a028a7c26504b239da8a6ce791d46094c744514b8c2218742ae514991921b8a4edc1e303ba276a3d3c79d0f4d451e485914592f2077c48f514381de03f407d8da6a2830c6439947a58f3a1e925eac2310e652dee5ea8b7b031e2de25eac19b032a2f5289fc79d08c21e9a89ec6c70dd144ee3478507098944e63ff8822a26f1ccc14e8450a26b1cec30f513386e61a4401281fea2631d943da40bf823e058a05dc0bb001202fa892d1250cbd44be31f84cb0ab944b632b87870f9543ee24190faa2571d843ad8686a253119438687aaa24f116c313864d03de1984892c49f224722ec45e8868a243122c32a87d50f961b3c237863b223f1edc37c816aa233195488c511d853a0d0c18f511b8c46197288cc7d51453122c3e649d983d607944c54999945226640f189d8945307740f48a28897719143db416b8f6a1edc39c86a50d0d05960b2800b02d512e625d843d09711f8601984da8fbf00143f087dea22f1bfc296511580ee152405c511180a64442889c34320f52036471880ca22317b485e510f89221f3a886c6a109b1442e1e28283048d442634881fc81ab03c407780d9007e00ec01c8ea11d22442406a8ddaa2130c246ed510784fe44161e28246a207123c3e445c78b86171c30f51018d3e1baa87fc36b08a143f61b183d4a1f7116c24f50f9806a004a87bc5a70c3d43d628990e2a1e71a9c2ab84e0a1e32f3c30f50efa1d62322876c6af006a137243ac8b110e943ae4748820a1d31ce43c550e787c226d2872c51521c71b2c2794827824211423f2c7e5104d20263f2880880ff06fc03f4307860e0c0422850e180f6033a86fc6d121bb1b6418d50dba12a2f0286cc2050025435e008818aa1ab1aa439250d384921b4c868c6d70f9d433e36c84f2a19b1b5c12350cb824a0602864c11f0301431e2c7866ca03718f480d50c588ee075a861c15b0292004a860c14502aa004a0ebc64303ad42fe31f85cea17b1b5427b50bb883611ac1a684b0a1731b6427b50a58376429285bc6d9049142d623684b6a167169c2ea50b190e61ffe46d87fea14706ec851488b91f2222a469c8db11a5213e39c87688fdb1fb442750af91d221c2856c6d9048d42ae00086930e1e42a626288d311b621ca44fc8f9113d223e40988b48fd31fa444750a791da22d2849c1bb2125429632390a388da0762850c3470965427e0ff909d90ea22c4412509b88d641c280ec6472039426642588e31029424e3249092a12f21c447488c8a12b06fc067509388f60762848c75308c21ea2847c6f90e4541e61a39078a11b212c47188f0a1170a7418d50898d921ba2843c29d0e3a081c16f50858d3e1dac34186e88de73b643c98eb08de31bc433d86f2a107206447a508181021c1c838507f82be13542eb507d91da418a83dc46b0961418e22f9062a0f3106c2585077882e408283ac3dd20e7112c1915071853a0b8a837c82911ce21ba836c78f1d6141ae294861ea0d311e438f87b8a07b1e7481e5067835a0e1c0d950658096033a831c79d0c6a1d4c3d45061a086127282fc863102723bc4094805a086126a3f5c7eb10094176238829d0682080c82d855505bd416e101847105b941663a885bca0af218c424c8ef109141562d185bca0a7168c2f0505181620834172504f825a1d1c2e8504d86c6412e14e847108a141260dc86350391411e1e487cea08b1e741fc875309361e9c821c8ed10c52466239814f0941240e48181df03d22462481c90303c62652820c1d903aa11cc0b3503f882606ca81ec6350f5140ee0ab81b4a0731b1c81bc69f0dd140d635584dea067207c818c8e7105140be76e87bb1dc1034e069800d01a923062c78a9890d71fb443547dd8fba230433c502d882640ae0bb81b2907f23e441f5029823e004a813c5a70ba123b647788eca04b02041715023882a408623484b0a03f11c416f501d837602cc80dc47703b14066241845903720ca424f808710d2072c40cc7eb1031200e081881311de200a251c64f0cc1075e0dd815103ad12860dd81d68853128c21484a08ccb06e4314845903ce0722331c5270ab517ee33285fb0cc5405e382844f0c3d) (ReplayFast.packedGroup 6 0x1b4427b529f8c6e173a8f8c6f923e14a760a5812aa5371a5c26352998d1e238a94bc43d07b94a5635084dc8ddf1b1c377529388da1282948c64703a94a3e2e786190ab949e630a866c9127224c43952658b9640d2923c52900fd48fe614861ea0eb123483a51fd88960f728e5c5390989462e34e86ec90df00144375173a4d61a3c01388c9215e131a8b8c04305de1aec114487d90fa481a8afc69d0dd144a635384dca243025400950918faa12e2843c63d08e6076283fc63d03a940661858fa38da6091219fc6c5067d13d636584f491f31b0c8af48ef8c52197a2fbc6cf0bed23a601e917291cf096c8b848e38d7649e246ec46523951bce3798ede91b7078c80c48d98076499246bc03f248d231602491fc9187012491f48bd8242462a45dc78d1f4506260d0818891631e7489448afa2424462456c63f20fd07260dc81c88f5b1e743d641cb8372072a0e6c1b9039907160dc81c4838f06e40e348ab8682421a436c79d21211ea63ce87a88f571e743d5407190da01c241bc86d106d206e436881a901f21b4407480790da201a42dc8bd10b51f6e45e87da913722f445d4889917a226a42fc8bd11111fde42f87f68fc722c43f1488791b2221a41ac8d91069212e471884a90b323bc42c47f991de1fe2441c8ef1105217647c885c90a323e442848a791ae2372449c8db1125207646d881c8ffb23a43fe400591ce001233cc8c50cf1229646186788c1322bc30448959156182242ec8a50c11216e456860890b3229c30445a5912a169221dc85d08751fee42d843a8ff3216421d40718ff601c23edc7f900e100163ed80048fc71f8c00251f78f5e1a948fb523d837648f2946c6d109dd481e0249206a35f1a548d7513384d244ca889c4892225441e0289106a03706ec80d412b837a04aa0e9c1bb03a507560dd81d483b706ec0ed503d88ce40f2866c0512199494e36a9252a2170144885512d891e44b285bc055216d41a63229068a517154426e52898896111c1ea5287862e443a942c5a70bdd0b9e1c6845085c30b8422082e6a4f3096493c52838da213ca940c6f90e4148b6353922ca4ff0d6c825835ca09b1234826483390be20ca93ec60d0bdd49ee1dd8450a4f30bc48b450cd87a2433293bc3c724eb1b5c12147298c8e1ca2939c8b5112f23bc44b5271a0be1262937c0552171470e091861e8b9317248e1526d85f608a2935c68f0dc549a606d8066a41f01441e891a091531a9490748a38bbe182445188e31151499e1e290aca4cb1aec9235263809e13da930c68f0d6a1b8a90fc7390d56487a90ac6d72429497e37d861ea4bb1be43d78720a36746cc3fb525ba2de018a915c5eb24551fd63fa833d1162211a92cc8330cf2217c46252578d9613e427952558d961ba2929c0530bda13d2928c63f0ba1234647488d09003239c400470f856a1a4c29e870e905320a419e524f81ae0ba419e524d89f21ba2338c6550ce1492e36686e890af23e442b843aa42f1b2c90b52498d021baa923c2572409491618180d2a43b1b2490e52438d3a01b2920c6850e6548fe1d692068baf122c81145d38ba618342eb523d8c86075291dc67d0e6548e630c86150bdd48de2258318a43b48743c548418d92440219fc229067e20a64208828a46b110418c5233875a08aa916c02f24590e1e1c8838708a11c3e37b870ea4630ef422851fd87661b04903887da3fa21f2917c69d005e144c916c55909b9485e3509216a457179430f52298d9a1baa1e7c73d08a10f2e1e583cf08a1489e36586eaa44b1a74911c24b0dd5488636486eaa43f172c1cb876ea43b19fc375521b802202f290cc03f230b1b0c8c2406d8df21c92035c49108a10006035800100d9485e28986e8a42b0f1c12352138df21cca908c2830dd547d68fa8720a41f1ce43d78768a2d70a942284871a2d621c2906c1cf02d1482e36183b30455482636682810dd5481e362822aa2171b34885517183320eb48b8806aa40b0bbc114520385d2035a900c02b017d23363fb885f119a1b8a8ffc78b0d9e44628fec8b1106147ee30a855aa3f30bc411451f78e4647d634287688bef1cbc34345f58bea184c2fb50cf80aa433a8f9c5a70be547c639c86ab0d0d47961d991e48d831b042ee84e6a3df01a41edc8b10fe90f661ec844507b547b634f86eea3d71da41b3876ca3d3002c0038180a3cf001c0c151e58d76011411551e3809e13ca1d4c20902be0e961d4843f0749478631b91df8ca619b2856c055215947760a886430ba1476e2c78770a3b3145c35086e8a3af3ac40c4c19f1c5106160c4800f030947568ea91d71d02099c75951d784d609cc73d51d59a1233fc1348cf8a3a700b410951d187f60f8c1fa89cea39f101c20189ca832738a475881931ca9410608f81608ee318dc336476d8ee219fc3b647298022027482047278e5219f439351cd8b1e18e42b251cb8f3a18c404591290e1a0af48e4c8f31077236441d51c78ea61d5c5aa51c58d5e086a8e1c5c50c3d470603980b4a37f1ce43b551bd8e721aac3b543c3a33646e21dfc3c3077e11428dbd1b7136146ee31e91b98caa19b28dbc1e9152546d624683d2a363047c0c14db1a36236c28d9c85f1199423e353908ea36336fc3c98dbaa35f008415b81fca35b047c0b351ab82ba0e8a8d4c0730199469e03980b8a34b1d041b751a39362)) (q (ReplayFast.packedGroup 6 0x4ec63a383a2a75f087c1db53ad8bbe19ca9d5c5230aed4ea693c8560a74f055c1d153a5809a004a9d1c46b160d4e8647a889b0cb94e7e05582e2a73b18b4436539b872e1db29ccd1c905754e5e2379392a6e31b5427745df8bbe4d9e2358351160d4d7609a81c8a6ab1a043745353a11a0dfa920c8ed10d947fe03e87030a59371e1d38dc188960b7a5b0c5a70b992d762588b0f888e0b7a583c48b0faa12da2efc7d50bbd288e31687510f51278e3a8903c8bbf4dc42348dc12726177c88c86372716122c32a87cb114747fc36792408ceb057425045df8b2a164c9b885df0c7a18ec33a84691142105c20a86f126ea2a8c3938ffd1146278c720813713d21c344e249e38fc20e5c7e08fff097e4d9a451ca1911031c3451d467588d2164c2ca8b6516c628cc4508417082a1bc49aa89e30ea23ffc09b83971c81177e9b884690b2616542ef867506a62204450c48b096922065758b5b082e1bc49aa935d13c519d623486748bbf4e2c2c985790b2a37049b88469115e1c9c45085df03b2128408784b9082a0e5c1c98b5d0de24d4a2efc5790b2a37042c9937108d222bc9c588a10c621e7439388810bbe043c33a4881960e2c3c58e8b191432148c328877b09ca168c0dc88a28bbf18c43868dc7011e148c5188a23147228d425f86510ef613942d1853f0bbe227c44048a196c22d345908b6716d2148c25f862b0ca21dec27285a30bbe228444185410102023c8518a3aa72b168442c5371915e4dc29c9c34b2723122425b538f89120c7a9c6c63d25250ee60b783b8a717194c337538988ba18ac0479385827a07329b8c59326e22a7a9c1c41b06a612e29b8d38514c637042bc852326e211749c18b4d144618c43868753011e150c9bf87aca6e3148c50f8b450c664dc29c1c52314c616542bc938315594e1e27f8fdea70b1f54245863d08da076408784b6a7071c34318845d06c219543ea83e70ea61eb447888f31096221c1bf85430a7e04b4040808f20fe28c425f8a35270318dc3375375949e4d5e3708a989b8337049ab85930b2a1f549ba537f90be23d29bec6ad04294dee47887e70f354d4e7bd8ffd1ace3c641598263157d2d769a98b5d26f31c349bbc75120094dd624384b7097211ac237840f155a1c9c54f8a4f1532298c370870d1ff94dce296861ea6e31c34458808f26df23cc4438542a6db029c0ec536b85ba4da61508720a6cf1d445b04b5d96ba1b8457753658ba217349b1c03322514d86352876b0d0a1c82810c487081240829afc03104254d760308d66a6af37042ca935721214d6e531808f13f54d661178318a6af103c3784dc18b2616541a8810f06a62a6452786f114c6428c4fd8a9f011e4d5c3708a9f14c6334403089b1269211bc3938dc115594d5e54f8a630fae1c9c55686e11b814d565ad86e115d54d4e55f86e1161d4d462ca86f0a69f1a8c10a50a38c7a428a6e0c70d1b814d3631e81d8a697014c2785349890e104425a53478d364bb2814c03b01ca018a448c19f25d6208400047db805605a40dd81d10c3d196e351913c8c13012c81445258d8a08a224ad2ed01e245b221dc12106dd07ce02692c480e3149403887db1122182421d85770cb612540f95345803603c48b69330a6870c5c06b40d580d2035400053418d761a4437152b7a56e1fc299fc6550f954a6e02792829f47046c4a048958b6e4a6a3f4c7e9112920e60268fa285f300ac890816885eb1a4400d86bb00761fc43f790eb206244240ff88d90aca08ac1b0845d05ea0be442b883905794cf63419240a67700b410b437386e607e299cc515261d4c8e3579322a62b00c498a53378d46456239ec73d06dd4836015920ca20b0144882533580621ab41ce8218a66700bc26d53318d224bb2997c6af006a1382996c077222d4cae35c850500364ca63489320a64f1c0415453258d0a19f43b751498d221ad48a492eca4d3005c01d9268a4cf09ec9335323806a137a990c8cd00cd4c7e288928aa63b1a3c98c531b8d42145c945526580664992945c02f25154c6626384c50c56168c2a1888711294c5e366827d260d47e635f91f8a62b0a24351931387260862988c6bf11ad4c261ba9308a61f014c871530d8a5e4c2e34d84c4a5f31b2c97c52fd8d7e005c06d92fca6131a640ff51cb8d36472a983c6a30dd54c162938704a6070d8c1eb53018d96144c8f652ff8d7e00fc07392fd85f64bee033916f04514be628a91e2a5ef144c26e52f58db20912979c2c108a121e643c8064a5e3140437152ef875a26da976c021056207f2975c02706e607fa919c04524654ba63568218a5cf182c2f952e58cf6085a971c47120e14b86055855ea5bf055c81352dd82ea04aa96dc6a3042d4b66309866ca5af012436291f8a5ab1a6c0fe909d098d4b4e8a49108a5a31abc10c52cf888e0b8a966c6af042d45268759148a59700a40ff52c9a1d607fa963c14f08e6191c25045658d76097c114455f8abe183c2b252c5862e1b4c1244fa3862e3e8a961c5b10e8204aa960c8c9215e15fc89d52bf882212c2165c2cb0dfa4aba95ec52f0e414aee1b1839ea5730dac8c752b7a15e131295ac2a50d0d4ace2e584e0a5631a0439052af80ea0aa2858c69300de008c15a809321621312956c69d22b14aae34e86eaa553123c22852a7895e0d72952c63b0f614a8e22081d8a543) (q (ReplayFast.packedGroup 6 0x634a6790ab0302499c1e28be3033e319a933c03d2156499ca69819f17cd42ae37b8b9721562fe2a69c6f717423194855c2b50a7a42aaa67c03d00822fac6458c03033e499c63754cd808213e4a6894cf299a322aa68c4f9299a2e92a67c2b5067a210c468870f18ea533636c91e28d67005430e86170c22186c5d68b9b186203c4359833d1086211c46883db0e1e309c0198bd915f6035403184f90082533257dc1bd031a067c0c88c2517e20f140c048d591aa2bec61554cda3c648fa359c6b30db21b346148c2d00821a2c2829320a9972dfc12594bf04e209143668c2c95f7235457d824b297e098c13282450d9a2e3a57dcba90886113c17194b911aa2bec5d681bf235e208c42291b32996035c5bb54cb9752110c22782e32972235457d8bad235e208c469884523661c3c0df94cb01ae2f12a65c0f1175a52e401981bf01ae110c22782e303762edc088891303862eeaa5bd4c5022146ce17980df06792bee5d68c31172246cc5d7861d0376184413189ff15f62fac019856318fa14f455b4afb95f62eba8d9cbaf002a092c8d7882507b646cc0198b9117d6092c30e86170c22186c0df94b72052532606b90f0a96f066c60e51b3975e1874308856318fa434629e8a5a938704dc4e148d5a972110c22782e30c3a06f40dd8611037e43e4018856311aa31f45d78beb0a7a0ad450b8afb8386307246ac6110c3a06fc0de90f90ac652e4221844f05c623545d481bf056a46cc29e8afb21a2035ca6350d18c2e11248688244a3670ad45c391b3187e09143668c7b04e22afa8d9c2f104ae2aba46ac031002a08245d488d5037e06f487c8c7891ab0ad40dd853d0d261c3c57d8a17160223541788875098a132409e8bdb16f209f42858be8985f019c8d9926a975b30bca5b8bac985f0ac415a8c2ea98f531c17982ef1891531e30e86170c22186c5df82f121e153160df80d6a5f706fc06b909505d2036497d54c3a2de019aa60d4c10a7614dc5d154c1974e14f463b54bfa97e09341318b80a97f308412b8b7ea97b52f41328259184152f6616824d188d52ee2898290a97306f40df8012a96f0acc5cd54b581b24252898c64108ea44c27eac1ef1fa952ce1ca8214a96308c411984f6a95f023c0e554ad845e104c14a41b1883206c2a55c6a70d4a173242ac85510c952a6314935ca94f424c0159468a94b079c0f688faa947169c2e75481873a5202a50c2a3063d527e312940ea93b1d743b18686a9371a0c33d876ea933148428c86cb09ed525e31481e52915525631481e52916223c32f54938b0a193ca48c62903ca522c4478660820717ec0818807900e22faa47c0af03b5523630c86150be5522e2318087039552264958fd583ca27ca7dccfb91aba13fc7ea548786920462a42c47b0f69506e318936f283550663249418a8d31924a345483829e0e92a3dc457065251ea792cd1d1e4a097c77c54818d5a086aa36c64928d951fe118828ca8fb104c11a828c8643195c3e5431d8642111c18e544382a248f29d0c473288522c631293a1116151ee14c82bca89f1e1ca2754798caa51de31e866ea8eb05442e7547382f206caa38c4910f9951be31e8918a8db053ca34546b8152424aa34c47b0941519e23d90930aaa12eaa32c0a903a9518e18f827f0645518624587d528a94eb63ea93aca87b18eca1e545f8c4e21b2a2ec46f09161f4c25b545b85320cac46e412b8b5e04aa83cc48920f1516623787b6a8af18f4a26c7d52899515623484170969514e0268240a8a31d442d19409a81223c2a27c17b07ad513632a866ea897122c3e984b4a8931f4c3da544788ba07dc1fe8382a88b12241a584b0a887053c0e954418d52085a9d8c12d27615076244941ca87f118c9c48759103623dca0d543d8fae1edaa1dc2310476108aa1cc741087550de23484b4a86b238481e46718faa19c2a19c051048150c63548214a11b42341be542f8c6e4e2a8cbc46d232d50b62a186050cb950ae21c837ca853110421e843f045e0c6c3dd83d4a84f0d841f3837c907b20f440c81cca84b0854a11c6ad0d521ee2a10c0a92149507e1a384b6a83b0d2c83b541b8e1a18c43d6541988f61edaa0bc6311161505623d81d6855b10e4156837ca827126ca08c43106fd503e2918542a81b10640da540b83ea0a42a04c8990b79229611d91b48fc71f8c452540787ea455a95fc487257d501647b89e2a807103c258540186c20f9c9e053ff891612c29ecc63b08f219543e8848f0f6e1f2c3e6871527b14ff62c986390cd94fe605193f8a7f7080c1cf53f9812e004a9fbc363074514c629885b889bf1a9c26f53f5900a1ea29f9c7ed11394fc61b093ef8eb24f029f6c7f100c94fae24d90430f554fa631d93e88a7f148c29f53e58c7a4f929f4c6550fa219ba9f3c16d03594f9680d84a10056026c0a08012a7c70d849e0c46127814f8635584dca7bf1b4c12153dd8c7a12829edc04d063d4f2623b93c8a7b31b3c0b553d78fa219ca9eac5ab02554f4e1288f30a7a308ec0658318a79f22743f68382a79b206c44e53cb90d623929e4c63d26d94f1e05381d305c60b740a693c2a78b0b749e1c6a904314f061bf884b11e21ea29dfc41b03654ef6245846b0fa612dc9ddd0930c920b4c3db53b988ce18d438387aaa76f080c1d0539188d60d0c9c853b58b4e17c29d9c0a72125) (ReplayFast.packedGroup 6 0x1a1c3dd85cf17da1d12858c033208132fe2a7806c997b000406a80ff174d32ee65d86d30d9e313265dccb70dae312265cc04109cd31ce3dd8c72915322a465a8cbb0f7632f2454c6a5115232dc92e8cbe91531a9439c88a91972313c855c6f922e92c5e3538b1690f31b040c88878a0731a0439250178d1e1a44629803518452fb63d7844f088647dc3b68bdf841a0b7258bc54f09b92c062278449037e1b1c366831b01ad284e4108062800b31640028ca2938709f49144913807a064403148d5888606ec2268a1716222adc09e88d5160210641cf48d59386285a002c0051719233603780df012500160028ba886ef01040df80d7062e2e74130c257010b1b1497d400584c252e400a8443089e0b8c078808506ee235402080050d662f34a6282e9062e311c12b86c504524bec41584ff21d631ec8d7803518591ace020868b04e2141435c9320800b010407882b5002a01bc46686b318f600d40198c2d17d2098c8d7881f1046209400287ff07b6024409780628d6703c427f86b2919b1a2c13885050d72233493448d5802a235407882b5191209c448987f11056210c19e82e9142600cc5f194c5178e45c48148c410322067c369824917f60f146334a138c3a18442b190d118e9244e345861d037a185c308861b037e42bc87591af247e43e463a853d0a16131246ac2b50c3a18440df86d109e613e428885631226284c06b831721a231ec61f827111a9284e15a90d11789244e07886b318f10dde04280f1056a52e400a8443089e0b8c30e86110ac20ddc29d94c1192a00d41388f172662207c4118825108a0f6c19e82e9298a04545e4803b122640a21bbc61d0c22158407882b50886113c171837691ab00fc35d92fa8e1f13e4286929b19110dde08d8950810b03c415a826129720054221844f05c618740dd8611089a0ddc0fa869504c64bb440f882507b61c3c58b856111aa010424a806309fe140c63b8c9900660e9c5f2837914262c04042812f0009235630e86110ac2098c34a92ed104a0f6c41187ff103e03c415a80150886113c1718bdf09f223540318913022a4a6c6434913802a06ec4a889130a7653040428033000a04bc5f248d5800600ec049853b11a92f7e131869525da20941ed88230ffe03c415a849524d2000c049853b29822f24642851325352c5e1bb82630d2a4bb441283db04c252e400a81bf21ca2c5c24a9269008200fc5e3934318812c5e3638c8709fe476463c470f84c61a5497688230ffe03c415a80150e1e024c001849509f240e2589cc870a06324a387c0150e1e14ec4688c9291ab2f2494d8c8491a31b1c8ec470f8a7a1a7c34a86c729821ba413184f90a2a12540208c7486ef098407882b529720054221844f05c618740de86110c3606fc38788d10496235487c80310d460824144856306ee2c4c29e8c65187e2f840cf803f00c61fbc818918519021ce42e7876e9627092c3638b01206e13e45898bdb17c22f7c01f869307fe4adc0314b138376285c308861b027a173c58843778c2218742b184430376186c3dc85d506ee2c0450b8b1716221d6409e8bec86ef14f46328c7f17c20ddc58148d5856a0054221844f05c61844610803f16261ee461988d50d8e18743089017215647642b150ab962e47643a98751006e2c040af8b10a02f187430890169627092c07882b50886113c171861d0c221a7c46a8b13202f158458a4b138d8e47643748c2709f21a4c2628b0590e2019a46ac6c70a7a14ec61391d91e2d234638782b50886113c17188d1297e2afa468d33704c11c3e130870f04fa30aa467c1bf26851c3e363930718551ace29e90b084c3110c22782e30c3a185c2248611089a186c80b88d506361acc125826104c609c413688d10e1e30c465588cf18dd2346226861b17362eac5d088cf8d461b3490a8b128e1f184430e94b90c2e186c80b844f0892235418d86b304960984131827104da23442b1831f002a110c17182b50e1e233c582853d29824be463a50a98be642e2582c2b514b5233e0dd8c2d18f600c429e8be9142e070c60d470f919e31ec349870f0a7a13fc85448cf8d7a0ad437b86cd160a309463286a30d261c3c34388cf0e6a1f72582c6cd089a186c8859215160a1a8c589c68729661d12582c61709c6186c2fc8c2717e230d429e85dd16252346226861b006a30b461286cd0d424854343874523da4c0428b8c290ad23c5a130c6b30496113c22488d50636184430b861d0c36405ca5c844d1722234425e8b0504ca09845c78b850d9a1a8490a86870e8a47b49808517171215a45c548d196ea0ad4221844f05c61874308856321a22e1a359c44f0892235418f82e9297206fc35990ab172223445ba5267a1d6210a468c2b5067a210c46890eb0e1e46bc582cb87006a2dfa359c44f0892235418d831f05d252e400a8b05175a1acc34a81fd1046211419e844f089252d418f4b05889e112446a831b063e52e422182e30c3a06f430881bf21f2158c58290ab81b2033a582c031037e06f487c82e9002a42ac5829267299a0ad419e8843108e23441ed870f00c62f840c68191033e2fe463294cf878a47a2a66cba309fe5342933d26700cd2c165d78c7d056a14f455b8209045e09ec5808b0507ce31ba855c1bf037a43e4a6690ab0002499e3f98845067a0ad45d450ab807a01040df81bd21f2)))) (q (q (ReplayFast.packedGroup 6 0x18440df90dd0aba4cac998c6f90e4a0b74009820525594cae00b8c45007e019c3f7903123f2329292ac01724aa310c61f8c21268e4bb684e91caa4ab005c01f80670fe21fbc875903123f230c49a38c7ca1bb43d4416c4e30aee04c462c844f037a110c0df8bab171e3254623801701e2095c01f882d1956437463d90f905ba30b414882b11272045438784950cee4bea86ec03f04ae03c400b85390a12019c3f887ef215e40c4262867711ae08a4a5a8bcc905b00fc12b80f1002e06f40df82f123f220b4418884507b60cf403382b10a1230b487c8c7a9907044449d4ac3a42a1f3a4e1c26d18d91bb6a678c008aef04c464f8b8d0aee112430b86ed12b71b243e746eda1ba31644e192ed089e15dc224831f037e06f4221895b05ba43e45b680050d3a06ec308861b0dda320c12294c70026083401885cf24aa095c01f8a011586019c56387ef027a40c45f59311176d49566248c41249b15cc5df46ed837a06fc28a8013040a1bb286ec4f90de2320e221844f12b60b740de81bf21b12dde18d94c496db005c00e8ba29387110c227895b05ba001434e8577037e113c22480d713860c6a4adcc59171a4cac2bb8005171a2db45bb869d089e11244ad924b063530de60984ff1829256e2bb800521ba2e345b68b770d3a316464194b7298a110c2248c3712b64954a604c83a98a3164088895e96ef316422784490b222ddc18f92ed1906257e4af897924230ca44aa4c8398b24bb42278449063e110c4af8c37a98e1b34122828309612db6002869d0aee316422784490e4a1a045b686eb05060c6ca6294c714e12db661b8b8d18b2320c1258b6d26a9320e0028c37037e06f434e87250026005434090dd171a15dc62c844f0892320c4e1803106361ba427c8515298a4bb4a6887f1215e49349088c78a49b323465a857317a1484644a8be69907001461b81bf037a004c00a90dd171a316492684f918564cac28a94cd29a21fc4875930918fe4d1c5d84c37837e06f4002869d0e4a004c00a86810e4e43745c6857718b2113c22487af249a145499894c50636270c9089355019e13e406c94d1190630daa68c0670082321a641cbb50fe243aca408c82a99b4d545d08c6718ca3094020869b09294d56131826d18494cc60888617000a1c9c3d786110cde166a926c00522731a749aa8724a1bb1a742a787250d02476281bd13901252dde2c8909496db110c226934f297200c41d1457798b2001437c8b6d197e4cc434e806d0e4614bc81b90dd22b2092c2bb8b7516fe2e1c15893470042208c3ff88cd119e2dda2bbc0050df21a74391806d206e43743639181249a15daa60cc8709fe31e28c0c01b002e2e6a2bbc1bf000a1a7403686f90e4640dc8ac91810b22033c12590dd0a5e32fc62c8577008253046138ba301e20ac40338bc50fe21ff446654c18aee010400286f90d3a1c8c036903721ba14bc62c81bf049646042c880cf25da019c3f890af098a1a6c6155181800a44f634e913ca1bb1b1c13e9180a06f1b1c86e86e88aef001434e806d0a5e1be439190e50d8e32fc62c8c75174a15dc43b84c50d2e1a6c6468c29230209f486e90368aef03c43fb87e5290230a48c0824b0aee49a4a628bc6a903098c9a353318262327a980c031290146062218611089a186c10a949d0d0e461c3da4b6d82622db464f51498f7632c25b6cb8d02620014221844f05ba1aa45b682ab21ca001435486f918b21b1c5d48c87002e03c4020922300ce1fcc4229181067943762278449037e164439980cf06312db60df81bd21f213e49418535227a2e3a29ac4f90a6a13fc89e8c888a6b13e489e8c7a8263001422781bd088606fc29a813116da437487c82dd197d437627c928317db2fb465cc50b18f12fb65c484fd170d2db65c68b230a692d6e5ad850b0a1a31da5adcb8b0a0e2e1a591c50d192504c629a84f918b204c45c685051752321c652888d04e230ac5e582b12662499c8d941318a6a2e340df81bd21f213e462c82710a1614145d18c75002604c4446c44f089206fc06b90dd23c504c60188be101e2005c63e844f0376112418f8bc500de00ec1798ac9143608245918131026a1f7c3f880628a6b14d45c68c5922922ea400b81bf037a43e4138801300622f9c9808859994a498463c47e980762f2a2bbc01724d2019c5e3803f062e310229ac005229214d42bb81bf037a43e436e8c8717da4a0a2bbc6f90d52185c2248c870da21a1c27b877f0f9514d68a481bf037a43e463c8b8d18b22d6c8a48ba901e209c400b86b90082019c3f7914f1972194440090310fe242bc00286f90e561aa42bc868f098e131431585a30a5e14d439088590aee01bc46c87e90da61ccc17480c68fd3313c3dd87af189a1e346254577836e15dc5b587e890b31cac0db81bf0182035c97d8577062e22345b68858997f1a9c65f514998b22e348a48ba896b72d6c5d454b585d253125adc61d0c2206fc0de94b521f2157436e8c9318f2148429c8b5aa96b31645c69149a29230aa9a1cc752642309a8a4c271268a452401f803b194a31144678bcaa66f03fc0788ba6a65703ec0788b98a6430104995530191960f6c06a819b18314bb607280f117254ade08d9094a4bb012447151af83862812868c265266142e6267801297db001435486f9037a1844226861b037e147400986d10062) (ReplayFast.packedGroup 6 0x20b437686cd000a113c224827d048a4adc18f4085808206f40df824b04c609b478b8c6921f24c54885921518ee2f945fe8c9b09fe21e2002c57701222e2c0028c59026220b4376869d010a092c12b92291885021609980050df231640988577105a1bb4363873301222e2c6428041142a113c22481f90632021462141f9800a31640988577105a1bb4227844304c207e416e42618d3a4bb20fcc27d255904ce2bb882d18b204c4376800509f244f2048c951142a04cc62c81310aee20b437680050af602440fc8539174a0ddc46a41f998ea01042b4856b18fa2f1437c86c70e660c5c1308c3e812304cc4a88a150af631642bb93370a5e04c441686ed000a187422781bd0886185c308861b037e43e416e924311aa1fd491f8c8b04c60ac44378843108e1ff487583db03f2019c65e80030122004c09a803317c51fd630e86170c22186c0df80410ad215ac61890f104c60ac406b806705d21fd246ac8d5174928560de81bf230243e45b64951826614bc62c81310aee20b43768005089e06f422181bf16ea2e2429c8b8721f20b749218569172104ce0998b8c929f106414641338aee20b4589813290df06fc8d9833d24062f1a099cc590aee4cdc0028131105a1bb434e8133174a21bc125825724522e7246ac569175d21be62c81bd037e21bc5cd90f916da15a45d783778ad60ddc5c9486f8082001434e844f088607d400d82dd00ce1fc4857930b174615a45d79223248504ce62c81310aee20b437680050c3a113c2218611002e21bc0fa90f505ba04cc2ae8c75248623362b48c7c826715dc0998c5910de098c221844f03ea0b744669337105a06ec4a78a1712a252e458581150066134458888d5145a2f8a4a7c1bd037e004c221844f03ea0b7462c8263002e15dc99b882d037600cc26784d5129e28545868115145a2f8c09b813d000220840fc4a2d84c6005c0df80410ad2125403386770fe243ac0fc80d725f604f45ed8beb045e4b12466c1bd037e2adc55a90b9229521be62c8577026220b437680050c3a113c22186170c22186c43782dd247e1a742b4932a90df04cc00b8c590aee4cdc0028131105a1bb434e861d037a18440df90f90aba21bc516824b04fa310401f80670fe21fbc3fe9031119a47e45804a2d837e06f487c8a2d0a322b9a516c25724523102437c0410c3a15dc30881bf037a43e42ae8133002e316499b8131105a1bb4002886f04da019c2b487f10ffa23345168b0184fa06f40df8b3921b2490a516c61d0aee18442ae800518b204c441686ed0d3a250408a8b010dd521be00b886f145a15a42b592ad1673187422786170892184430d81bf06365322516c69d245121be020824b04fa0a2461e856b0d8a4bec5e14133802e31642bb8005026220b4376869d0c3a06f430881bf05560ac443787f10fde42bc8a78b391f4643e42ae9243145a092c1448c67008204ca516c1bf037a43e4a5c8031145a15a46338c7517c652cc44a8c8c945b31f45168c6f112a52cc65a4fa38c3a185c308861b247e30940208fa30506442c90a8bf10d8230d27d1c041297e493a59cc86f0fde40c43f88c5905620aac00b8577000a04c441686ed0d3a09b459c8fa30ad204cc995cc3125db490c911914aa49f30842b586c525f62ef2911c6c7037a06fc00984cf0dd104ce2b490af0556005c30e81bd0376185c308861b037e43e42ae924318fa131433b8697196a15ac98090f117d64bec624827d02653e8e85782b1055618740de81bb0c2206fc61490f90aba31d492184c519161a5c8fc8c8d18824c0413e8be3026728240418132967331641368577266e04c441686ed0c3a06f430881bf008200fc6208c2921f209f42ae8fa290df31641588577266e04c441686ed10de010401f803d188230a45fd94b9221600c46338be304da067c000486f98b20ac400b8577266e04c441686ed00ce019412b826d10de31046148c6722164c545fd819117c521be62c826d04ae0ac40de81bf0ad215ac43790f9184230c4a658317177921be62c82b1055604c42bb882d0dda001430e86110aba490c63e886f145b30c4637931517d521be00b81bb1466020c09b812f10de130a376c61d037a06ec30881bf17562e3c64a8c89002e4cdc281804124462ce41588c2d21f2157428d8c7b145a020c009803117d204cc3f8806700ca095c136818d0322311c3768c6c826742bc3ef813309852ce65d58b8f192a322499b92230082140c00b861d037a06ec30881bf249e30b487c855d0a3631ec5168b0b002600c41068be9167204d409e806510e2130a927d2230082140c00b81bf04c615a4033849519561fc433b87fd119a2f3497d80d7062e311a911c0410a06005c0de81bf0a7231ec87c8c2d04c60ac403387f3108a15ac9278bcc905b04c44168c9ea1eb14249769480a1bb0a0c9564b1598f21424649482d975215dc64985770c3a184487a855d105a1b6463c80050d3a316422784430a72488c575827d05ba30ac1588b14905b2e3462c882d04ae3112416cc590aee4cdc41680050d3a187422781bd088618440df932b173a00fca5b90dd0aba2db403387ef206247e49988baea99b019c8b791f8a96f4cac2bb8ba70a1243745d1532b905a495c99554b580662f929aacbe5033e31a292dc03f24b647e2995cc590aee4cdc41680050d3a187422781bd0886)) (q (ReplayFast.packedGroup 6 0x1948c080670fde200413e8bbd173601bc063427d905a019499042619912315413e9109185108e60028261052208e44168065092a2c8c99083769647484c6514495800a0a4411c8051105a00e403291811946021456180670fde453c3f890eb18b630b45d58bcd18024d1c24a85730d8231ec34c8cab195e47c46564ac3990e2aee2828c9e86ef2ef42b98c3084c30194416811112890216416800500ca0154027826105222b0c002805504c20a44224804f089e0c6401c800700ca328c4218535010a311c6108c3b173a0ddc61f45358a222c5a042c0050072021462e8cab18622ebc63e83778a164d12042d18122f2001401c882d157620c41ed80670a6a0bec5578b23010a142c1bb4b2398b6142c6294abb8d7e47e411482fb178109862248005009e113c02a831900a600e44168065194609844218b23157631746298c3b1782316c5cf850b25f92aee0328abb17a22f3c5e68bbf25322f125e8cc510fde0f6c81888cb174e23649888caa974f311c6249261187d2c8e28889c29577328c27c89c30feb32e464f4535979a142c5e24261800a015429a82950892013c2278319105a045455d82611646327a130c04f00aa00e403287f517562f3413090b88feb015402787f5298e24925c3cbc9174e310c628806f05de2e1a3facca30df21aa43688687009e014c02a803900ca1fd45df8bb917261aec00b80670fde0f6c81888cb23ca1b8c5e9868d0e722f423fac05300aa019430b861118a21fbc818917117e630340ca88fd0cda106c3fa4c51800249a46364abb800a013c02a805300ca30ec5e08c5b173e2fd462b80170a1a4bfc9348c5d0fde40c48f28c610f76318a29ac005009e20b40328abb18b614d4561c115124114d65cf8005009e2f0402a8c3b007201946518ac325fa14d462e4ac389f2142c4e18c5295770014224804f089e015418c882d00ca14d4a638c829387153c876453588920014027844f00aa0c644218ca280cb328c1258ac3244a2e3443c8c51258a001402a824b244a2e3462886a9258a001400382170556270c10c8395072621e40268051007220b4032827117d22eac6008bcd003206440378c890d52110c308844d0c3615cc2b58cab192a1be48ba87450f761ed4390852f0a9e024c29a87fd27d901969128b8d10f2092c62892c5000a01343548007042e0aac4e18219072a0e4c0288039105a110c308844d0c362aec62a8bc117ba2e7c5fa806f0ae600640c88c5d00ca1be48ba87f10e8a1eec3fe87b5257a024a628cc5118b609ac6114c5184e2098c61649c3938609cc1388c509387270c62d5225a44a1b345c68c4504ae3162962c02d25894856227844924ee4f6c90a4c3da97e30ec611825117052b0e6518c3d15854cc66058251181946ce02985ee987b092c34e92210c2e11249984ac395862e3464f825f18892b0e6519337049630f48d9800715854cde5c68c9f04d630aa61ecb8d193e09cc6354c25987a2e3c5c0825d17092dfe6128b7f1702093c5c25331a55a1f3a995c69d255a493e91087cea4931a74924924ea62b035c0894ac3a032185c2248ac2a5eb4cac98a8b8e98db2e640ca8b96987b4bd46364c25984a099c12d8c20984b30f41288c24a6574cac623825118594cae12f826b184131b6636825f18794c565c0825316fd4bd6139825b188d4bb60bd81aea58b1aa416c8216a56f15548c852678c2e1f3a927c69d0e49488e3768a98a407110c30887270e4a1a943da51ed8d9e1cca8d9c2d12881462e0869094a1eb0ba48188228a17349a40378b87970e1fba474c6c311d13e8e12b82ef03320eb4814916f044932f681981fc996b00bc2a891909933113c22181bb037e02dc05d802d05bd31a60de81bf00aa004a617c51915312e8e34d802922da07f25c8c30f01a52e2e30e81bb0c2206fc05d80b5005e156a5c4c051078a09025c3c801018d2dde128850d0d764ca24aec2ef12b92dd602794c48e1f140c3874b5b800e035a588cbad056e308a449c89309892c3602680d6919b2d6c6178c768feb06ec46681bb0fe92c2e62b8c9723f2310a580c63508ce1eaa573cc570ad2315255dcc5b0a0a3152558c8d50ada28b62b58c8a942f015497a4a158c6a1eaa433c83b10cd25462b68bae9283112430b87cc91ab187430b86110c362f248788569178d233648781e7126521e643c8c3b04e2311a43cc25704be316a437d0d1067b499c19e48478f7605aa414c2f1105247e2421c6d1242520b64168843173e03bc5c1484381f603d45ba482d981e2e640788b7c8feb52244bb46ed98f2327c27e8c868aef233463a437797560ac46164085810a2e8a1b9c6cd231509f630e86170c22186c5d282b1247d09865e682ef188d07e661082ef177904ce2b58bc4826324444a0808f12710246227844916ed02161588c26800b113c22481bf0aee20b40488c85000a325c042831b01ae15cc5e440858aee02445c5882d190a010450a8c59266e2e9c09886ed089e06f422181bf010a04cc16e8f17056209841418c6904fa004c02081f9006613fc63b427d98d22f949aa8a1306e5098678b82b1190a021436681bd0c2e186c0df801304c2442c90a85f917fa326c2ee8aba84c33c5c1588c850082110c2268c6903f213e48f68c9907420dd455841f98562019c24a87f10d3643ac63b8373296904ce62c85770262) (q (ReplayFast.packedGroup 6 0x2ec06c879f0fe2019c0008041007e00f40c68c7517c630a46208bfb0d1e2244a678c668f3f019465190eb0f3e2f84613869103fe1c941bc86a518fd1e7e8578ca30d1a2f8c44a8c8d0d4a1c92346c68f00ca06dc02086b900ce1fbc1ed914f1196139c55d879f0f421f722b7c065194606ec0df8c55008215bc34680670fe242bc875870f100202f4017802b202e314c5ee84c7112a16d462f91f72405200629785550ab2315c89d8c528e1f019465182ab05b24424611468d837606fc387456f8082328c0dd81bf01b215bc00a801d016e1564629456f81b2019465181bb037e15bc05b92b7016a14bc2ac8c5705560b64629913b184621dc2b8c7e5221115be06c86b916de020403281b7037600bc016901718a6308c2b780bb0556442440f8825229e21d427384c50a4619442bf931c8adf00bc62986b900ca328c2aa8c57258249aa063c0851946031c06c868d18aa31740208571002a15ba2b8cc5d256e2b9a2b7c6b916de02040328ca3036e06ec017802d18a6308c2b48c570aaa02ec1559109103e20948a7887509ce15c42b7931c8d1b0364651861d0c2e184430d80e501fe1a3440090f1192e4adc423c0072129200635c8065194606ec40088a9232202ec00a802f005a0aac613869125a5200635c8041010201940db801d24c21a3c46488c7215e453c26284e70a5e15c42b79191263a001c8c68b6a8d1b019465181bb191632142aa92b7196a02ec00a802d18ea0aac614926121de4422063c08500ca06f40dd80c7108e200464586b50d1a498434788c9119642bc1ed84c700ce00042da8039007a06345fd8181078a319c0cf920117c51a360328ca3037a06fc63a802f00261a3401c9328900302040328ca3036e06ec0df80410d72019c3f887ef07b642bc875914f1196139c47c8b7316462aec63e88010ab2442415580bc9577194435c868f25e22aec2624b2396e6194435c808100ca06dc017802d18fa30c4347930b25e22aee291931891f3019465185730ad2498499088f9005e00b49a148f9915206ec0df87fd016e02f408588d785b23c5a454c5550ab231da423cca3037a06fc00a801d003620043468573274a1ff2346c61d0376185c308861b037e48fc3468c74900306ec0df8c7d0d1a30c23fec1bb037e2f143468bbc8e1f0054387426182164252063c085089e112418d80c718aa31742b9826117811c3e00e801b18a6308c346c5590aef0b6405e426195ce042c06940c7818e00fc042808100ca06dc1308b730aee001c00a802d00ce30c417a8b388aef09845b9803f0102019465181b7037606fc2bb8555256e02f408582d9179e30c400d82f500cd15de1308c8b00ca328c0dd81bf264230c416c80bd092b2a642ac851a84c300fc0328ca3037606fc8fc88e3105220c434782ab07b6019c00a80bd0aaa15642bb8c76818f02140328ca3037606fc6208c492642308416c802d017a15542b48c42810b0014063804d188a019400280c7009a12540428ac30e1e012c01c882d0d761ff45b6801700322e7c5d28b9704c22ebc5ca925d11ce1a345d0921f17611ff60028039105a019403387ef2062159465282f118b11c3e0028039105a316c5d58c471956005ca664495810a2b0c0638ca30df20014025804d010a00e441680650e1e12545d28c4117f6005c03387ef206215948f282e923da323a24ac065105a001401c8085018e01340258ca30df2125438787fd04c21eec5da47fd99461be403286170892005c03387ef2062453c3fe8bf517e64d142b28bf105d2034c8f68c070f961e348c28a99180a2fdc2c887af072a4d823fecca30df21b043c9856505d247b46544793989a1eec627470f99122eac6238c01002e1b144628067195e1fbc87a91ec892b328c37c8005018e012c026808500ca1c3c3c984951912311c60088c523da32ba24ac085018e1c3c0028039105a019424a883107b62004033449580ca0214063870f0f26328c37c8005009601348f6849518822fec8f28c8e892b0014063804b009a00e441684948f270014065882d0a3e25fa387c70f192a1414642449580ca098400b84951576311c60088c5195d125628280670fde453c24a8bf317fa23e460344958d8232a2130cbab172e2e745d985051189031e04280c7190d08e642386170892113430d87450f5e1f2a063c0c7000a00e4416806504c2141424a8ba9002e019c3f887ef215e1ff48a78bcb000a014465186a9000e20b4226861b00de15ac2b9823918061be436991750e6608c410c82170556024c2978721181252748c342398072087465186a9088618443608cbb0f2622a46528c7919521be42a782389153325c64d87bb19391e4e10e8cbb19461aa4003844d0c361a3c26284c70a5e16d43c988d704f608641ca88a90e8a42ac65b48a98886184490a87bb0df205ac390479399461e4c45448d798de31cc6384495892a200600b8ba8892b2f2c2828005007220b403280670fde40c462c806522e2311213ec68f098909860028039105a019462d8bab179a005c55d80670fde40c41308c0100a2311c36288d684c32f345d58005157615cc655882d0072019400b80670fde453c3609149195d08e64238720818f02140028039105a0194227844922f2460456180670fe243ac130823905d20c6411880c718b630b45d582b11479031e41680050072) (ReplayFast.packedGroup 6 0x1b40328ca3043a00fca60868d0122531c03487ef206247e411486c5191501a6003800500560054033806901ca231c35b468d800e001434e85358df21b1c34384958a6a08e637c84430c2208e2130c03f043a039403387ef206247e45168b0a810b001c002806d1946021413086cb005e31e40178b15007e00b400a8065194612543f887ef215e40c48fc8c9301fe1a342628c2b194a14bc5d182ab24851a360168ca30d361a346184495892a019a346c69d0886184437c8687047214d639080b10e450216036800721ca021424ac0ff192502160368007000a00b40428c45005e019429a849518f230ac635869b112115c634d92ea8adf15bc47f8137122915be09e813911f5125630d80071946185c24a4535800e00140158be6892b0a0c88590dd242a42a217ac8770fee0002130c6cb0d3a07e628a86e8810b001c92b806d9946021403684f9245a1fd2063c02d002501b664f8085194606ec0df80c70ade01b400a801d0036006463488a9092a02f429a88d680db15bc0638085194601b40fc82f504c231a40178c7885eb0214063856f00da07e403282f518d200bc015802d18a61b8c06c80e5212a2f1217ac085018e15bc03681f900ca328c0de81bf05ea43e429a8f17192e315c62186910d690bd661f868d007e314c5e280e505ea019a29ac6a7263d0bd662994c70d7107e665188a9010201940db81bb037e001c01c8055009e02f48c8868f05b2036429a8c2700ce2dc461f82f5178901b62b780c7010a0194651844f037611240df84bd00da15c40038039009e0c64347855510864adc05e80d905560b640338ba3184607e435c468f98ae1c3c621457180da15bc0638085194615c4130c261188600fc3474261889e1124421826106311a3e35d868e8e1f2f2407294c311b11a3e0328ca3089e112442192fb063115c6036868f097a15bc042806518b21a34a63857100761ae407280668d731fbc1ed9031119615945d34571977e15c435ac03f11c51a3606090950ae2036408586b5188600fc466406d8ade031c042805518d200ac03680d90d7203943469095176d1ae606c8055212a2f040718c0e8d1b1ae406c8c69005a0154347806501ca15c434686b51192232c8b990eb07b61c3c03490950fd11ae602a88cf0d711e7e0728bc88d732f2c0728c588d6f2f740728bb680db02140638c6900562f9c03280c718d20214015802d0d1e1e7c2b78ca30d6e1fc485790eb1576225435c8065194630ac65391090d4a0aac03646b9897a216235bcc69005600b4347879f00aa019c01d87e9119e1a3693085718c3a185c308861b21e2098464b456f810a01942b8856f000e00bc015802d0d1a1ae435b88cf0dc61a3c42c879f800e232446590af21d60f6c263800117ce1c3e3fe8afa8dc7309c5f0869118fa1ad437188c9119643ac1ed91330002244c632818d299e2fe235bc007005e1ae4016802b00ca328c3cf8c2717c22f14348803b00ce1fc41ed90eb119607fc37183790d6e1ad463f8c810e1e31f23cfc0070d7200b4015857900ca328c0dd8801227614bc08c80bb055623e43f883db21d6232c884926124d62f6435b88950f3d23e6033800100762edc463c19b1775200643b90af0fee2324033800124d600ec01e818d0d6e2ee45e983d123d11ff609c81fe8f3f30c461a8c330e1f1be439c86a522e91ae606c80ff01ce46345e0468d8ade001c34680d901fe039c86d468d8ae201943468067007e3112346c0850ade00b4015802f0ae2031c03283db11961a3435c803f16ed1ae61ed88cb0fe242bc0328ca3187e2e9c5ed86f90da222549358c4b0d6e1a9462687390d0d1a366138c210d1e1aec371456f8ae2031c0428065194606f40df8c690ade14bc2ac870f0d721a3403387f10fde42bc8188801227630fc46c8013009e1ff235cc0850ae215bc38780c718d2019435c879e8e1f328c0dd81bf01b203fc05a870f213a20023cfc68d00cd1ae665185590a5e01943f883db215e232c89d9341187d1a360de81bf0d1915be0638571010a01940de81bb037e02f48c882ab01b215bc884882507b6019c346c039002515be8c880d9194606fc0dd80bd05b231a40328c23184200fc35d80670fde0f6c81888cb11b21594935856e8ae3031c0428ca3037606fc00a801d0036006463484950ab21a322b7c7fd05d22dd224acc2717c21aa496282d904360e4c14a40c7810a328c06386f90ade15c400a801d00361ae42bc8495037606fc05e82d90f3e309a35ccca3037606fc454868d817a0b64615457180ca328c0dd81bf0d1a1ae446380d9016e4adc05a8abb05560b6443b85711e2d231e35c868d00ca328c463804100ce1fc485788f9157714bc13e88a891f3019402080670fe243ac65181bb037e02f415582d9221230aa463c065194606ec0df8c850aaa4adc08580bd178e0aac16c803b1852019c41091088d731ae42bc8ca30f3f147c91646b98af2146c54c468d99461be40328007005e00ac016868d0f3e14bc05286b9215e09f463a88a9184e03fc990468d805a00ac01780070102019430e86170c22186c15580a30d7242bc8759109247e309c34680fb18151ae646381bd0fe221ec033806901ca03ec0c68c150d72139c2ec909503062edc0c88bb8918f06fc020803f007631045e387a1862e03323cfc02d005600bc04080650376))))) (q (q (q (ReplayFast.packedGroup 6 0x237447b843310d6127a33ac4730ce92dae30c855a967311c40ae80b303b52c8e31a948a962f0a7480f4b15880210a2589c44b05c92c2e1c582e4960b20ec15e4afb88e61282446c25724b506de0db888c95cf188c2de42ad88ba0ab255dc26526811ca60048728956319348294a2d866248424b6c48f289d25762d3947492a3032ca4349158afa527a489c1e1295123fe0f794a491f3006448948ef88f24eea473c45f26b9035600b80d491c711c49db48d98042472a46bc02925a92356021920490030d0440047fd88c61ff2273c46709cd233e014930a86e70a041b9452580921492466c6ad2965232e237944a919311dc9b646758c8619d2463c45b20891e468bf878d0f223e9a454c46d03ad1256354849485db0e3417642618d56098244ac03525992246237943c90b31924a424843806a4712400c4910e6208cc84542b9a8560ae23fec633295d1fd63199271295d1fce319849d20be52ba3f4c62908be078432f888f29511f7e876922d05b908d611a82908f3f056c0ed479388ce18d440988ed03924ec481e473d8c5a04dc23381c88e1f11d40ab876507451b8e11791b4898718cc26146c188ee4f9235cc0a727411ade05494428d6b1934477468f880a10a233bc447087a0d3c16f457787d210a22b8c47303ad15ae1a884b68acf12349ac4565889610fc10182de8aaf0c6c18f80732749152e2388dc1074114d622d8a2289cf18d40e544e38c8e0762263c71f0975130e04481ca892b00b416c821a8763152c2ab861e86ef00ac0e7921b24190bb6090873c85d700fc2b2426180664aca0fcc0290d36131a063c1bd037e031a0dbc04f2315067e35291f482e309241a482468267001c2794085850a0e8a038c04b01ad01b6145922080cb01945c6406980521a6c0fe4065994601a4032807100da53040428b128123013c84a407180ca13e4651806d0d96457a032cca300da1a7403280710d9607e2032c06500e301c4643406580d206fc0de8013012201b4651922f00d231a462c8065089e06ec22481bf0072014c02786b7063205c4a638133258a0b6414480bd0a5e06dc00e80670fe21fbc8579031098613140cf85b50cee47dc1148c4e836f2fe461f8c7d18ca1afc473419f803a131433b86970452312a0b8c6cb242504ce35b8171026631dc585801d298505c60dd81bf186231f400d8ba300ce0aac3f880bd215e4c32099c1bb037e04cc15580bd0a5e05c48fc883107b6019c2b6801d178905c66108c3f00362c149854133905230845d18c3e812301c462c8069194601b434e8065000a20b40b88091026631a402792f7033e45e4921925512a22e4a099c06500d231640388005105a05c40488039194601b434e8ba5002e019c3f79031036e013462091f919161be43638132836f15c4558419f80ca01a462c8071000a20b40b880910072328c036869d089e11246348053009e4bdc18c811516da0bac0cf8b9d172e2e4c7d18ba0833f067c61f8539125d067e130819f17f206dc5dc42eb905a0194144892084c331945e181b78a7225720cfc449089a0f7c1d68fa307a62f1429c896c82e300e46428c6900a6013c5c34091a29601b40b89217000a00e4416807118b201b40328ca3174a44f400b80670fde40c40484171a296001401c882d00e2316403680651946144c5d2801700ce1fbc81880910ae201340258c4117f632443dd920b191d024601c8c8b23f231040268ab080e301c400b8ba900e2006c0488c2a82671c8411c86868123328c036806900e2024427181bb037e0b6405e8559185d024600d801d037606fc0428b6d184e15542bb4071808201a40368065194606ec0df8535026601c40428555256e042c05e80d905560b641bb8ba30d7101c6099853509c63164034806500e2024446a8ab10ae6325a048c1bd037e4e92038c0810082113c0db84490636125413080c10122034c02580d900ce1fc43f787f32062453c40e819f1616139c2b4856716e631246018525240e06542ed82ed05d60ec40b880710fbd098627188d51562098462141338a6a3164651806d0d3a019437c86c70d1e1c84391855505560b642b58ca30ab2155436386f90082019439982e90d6a0c5c35b8ba3026631da35bc0ff0f3d1ad665185590aaa14bc02080650d6a03fc62188a90a4a41bc98546b58082019c5d187ef187e40c4292456b80823c5c07f80670fde40c42b58733177a0ba418b852518411a3e651806d0d3a1be436386870d8e08e229ac005194601b429a85710096013436386f90082019441680670fde453c818873305d214945f986c10f2515c636386f9089e11248a092ad0d8e1be45ea80048a6b019462c8535194a15cc5e54535808220b403387ef206200140268ca523f2311224ac6bd0d8a31220cfcc1d23f23032042c517162d01a662c8007000a00b4015802f002a01b4032844f0892021403486cd092a14d4347831f048a0a0c35a80410ae21adc35c819f06ed1ae663e857317891ade003800500562fac2b98bb68ae331bc2b98bc2833f15c40cf91ef10491ad663a8be318522f1c633869b01ca2242347c007000a00bc0428535231a042c617468d83ce262a29ac007000a00bca60449580da01a43668007000a328c34e86f9092a45d2034c069010a001c0028ca300da1a7429a800718823124048924c80d302140038005005e) (ReplayFast.packedGroup 6 0x4b5638382e0a397117c09a91cb11cd4b4e3c391f2a5a302c416e52cd8e8616bc1b752c186d60f5295ec36106f94ade1a0822f091a422a2d8c5b10e894ace2ce8ed6a5330db422852898022002c05b5269802202da930c7590c5a04e49e0525d890e500a600c4591801496e90090832739426609e9098a36b18d48da5257826a0712626c489283d1d562478c4c8e9b1d343aa8678a4ab04f43ab837e8ff7212c3fd46e38ace112c3714f019e022052927c6c30451493683e8863247f0fe424e4c8b86d21b8a18ac315191548be01591c0a44b08ec18c521f86d2114290dc29d20e20b7c01692178d46086290ac3012511484634f86eb0d061daa903c6a305c148168788619225d480e40d88f720c546d68da9062a403117c317813d039147de31a813d27dd47d6240849ca103119c31a881311da42028f8c67b0ed5420627390810f5547be93a93df0f9d479601a92d0a3972054425837aa3931a7c3b551c589120d0c2595099a1320dfa176c2ed08a146d647a881911cd46ae31a93c0a3530b8c16f9191805a4ba2655ccab1d65462e30a855ca30f00b4015839e99b311d466c84b485d7006c5d482eaa303039c67e517f882e232a6f6cdaf1a82036c6fc4da58d4e1472042c085074d32a66d28ca91bd92e563978b94a2f3115c15e5175a31a013c28d5173800e058a5f1c47517c61ee28b8c3a300620e828afc5a90c3d453e18f831b009a46328a4c00d000e02e28a0c4750eca19043dc513d89aa057c85f513b8c7e158c30c85d4a26711cc0a78ef1274143e634186ea8f4f13a428f42af855e1e9a87bc6850d021e2a87ac5a721e3132c85f50e58dae1e2a86ed1c90f4d436e32b87cea1730e7c74c8216a15f169c31f84cb0b9942a684e80510631061e2d38186a13b0c7c18c905f8da6091a829c3591d41314e1ac8c52a09318fc87b4cf99a1233ec1298cf899b3336442c4c8b80f24c9a644cc891916036c0738da690cf219c7d150459026522a1dcc77b0771405e2d7861e9f47115c24f4f01901a068a778ce9926760e7a74cc39f0d5a0e8a74bc465057a47243d64be387421aa45f142a988ca288a111c2a908a1088611182210fc537be02581809bab101c02d81a69b831b341244d83a08640f2467c537119d31f609b8c7c9847308c5914d139a4a344c1348d2a99b703cc66d4c7798ee33fc745825f1d6534560b681a292b71b1c4ad4cd9872e51a2631c3630ec652743c28c629977417c24e4cb9853a0d0416f4cad8c5e32b265bc64928d20e5c3dc4ca5994a3c049e98d38994b329412f826b1de132d6324909305a61ee2657c62f08b232b609b81c89957094c745423f847e0c8a452c177114932a606d8d32994f42ac18c4ca59a2a094c6914c9d826e4152630c471041a318264dc4710ec61c6c3d94c9788ce130a64ac26d04e2095c79d4c9388ce4122648cd7704ca3482647c4fd1aa532361b183d297ab119c31a8bd498e30204638415988e2056405681d28f7b1e2c3de93b4991733646c180f31bdd322666c8cc901c234d2642d159249d320e22582dc98af315c6984c818d3a1a7c5894b398c862ce263fc6d7009a091263ec4672092206ca024c7b98f6099c12d8e7698f733ec1278cf898ef31dc12e825b1a1131de749827319f531a610f8c6898eb0e2c2284c7384d239da638c81909cd31be238820d02b20e7a636c0512031152e107854a98d74f7c93a87c898d30fc47454c67891231961a6902298c708dc1ea4bd989222f62630c0ad05b9317e02e81a69737190c5cd4c5da4ea42dc12080510be9315e69082531aed315624083eb0939314e3ec8ea898a3112c1d34c4f88b61ea2626c7870f9d312e30e87049893055c1d24c47881a4bb2622c731221d2f66398872f17b1219e433947a980330042614c438e2a1c6c3434447888e0b92620c02f0b9d30fe02581ac98770a8c2284c35a19e17d2619c17909d617d2618c60d0c32158a617c40308512f563d5908309cd1fae1508450820b1fac082443981662f5213bc5a723b9017e02f86e104ed0bde21c82f7076d30ae0de8365209530a631a8467184607225c3d41726fe2e1a613c3f31ba9308e841903c984346a400391a6981301441224c078ed20e8a602c14702b2004a601c44b0635300682f849e97fb11cc8d54b878c621c345c34bfb8df20b7a5fcc67b24752fd60b781a297e740c41134bf1889611041d04beb8fb23b8a5f3c3670e892f8e1d083a30062085a5eec36500252f6682583670d0d2dae31f84cb16d617325eac64703b52e4e3a383a68f0b1e145c947eb8fd621a25e9c31b178e0c7a154c5270a520aa25e8c2a306452e2e308861d171615825e7c02f0a412f162508bc503b12f3695a8450979300b496d4bc7809a091a5e2c02b01712f0e0ec84a10056469a5e0d05f0851237619b88dc977f3a4c74c878d1d2d2ef62708520977303cc6c9438588a20e1416e4bb786ce11425dac67f0cf61e2a589cb13074d2ece22882a10d0d2e862388ba09763083c17040d1809603425d7c471070a4bca5d5c02f09c12ea681981fe974f166c76b45558aaa166a5d2c43905fd2e8616f8b9d870a11425cdc15d03b52e5e1c982e0972b1cc43434b938f021a1a5c3c08b0afe503a5bbc2a126092dd6240906096e721ac24e4b71825a1d1c2e94b6f88ee02cc1714b6d8e5e4c1246ec45b282e)) (q (ReplayFast.packedGroup 6 0x4c12a6fc7190ec21ee291fc455247d53763e9912ca8134e743ac9408a9b7117c0e44cb588f232d20dbd29b036d1ca60dd87289917104c6454b6d854a2db2489c45f122516c61b685b0a9b3113c032870708860b8aa6bc01b1e2d0ae622e82b8a78f11dc9e354d5809646c23fac4630fe908e63418238a98706ec1c752dd88b24b7294cc1bd25313496a618d248a971a7c2a54f7f9a9a141c6b34e17934e07844f842f385e637ac70b82f11be10bce1798f7f1e5d534e23287a8a9a3118c0e55385801a001c05e52dd9976072a798c1431e61339e35584e081d703f40758ce69c1f35940718e0ea107420ca0b502580a246c26c0c79309ce112c81240ed86ce1d7c3a240df9912039406f80ed1999335e07f80f9198102d600680070169330e9c28cc319ae03c46c04baba5ba3dca2acc5591755529686685ee9ba7374ca528cd701fe3762a67c2a70e0925664ac92dd01fe337a01ac03509b54b764ac8e06a4d749ac6a692dd1acd533630c860f0ba1532e23a87b8a993111421e83a0a98f17ec8918428a90f004400580b8a9030d9c8c754758a7a365a94ec6490f71460e23491829d47002c1b2814b21712e6e2398b9a8b5716ac94e4e898b56062a67eccfd1d46097c74453a586ce5202691c50b1f6d1fce23187f2980b30142504c95992a348a9c3c459039549ae93593871f814b7627e8d54a4d714142858fb0a28752544f94af9a8ea2be419c948695f32be44905097a4d6425c13e4f318b5e4b726dcc2b3056236e2796d0ed09b21f8435583a49a8b1a7c35183a0996f11d465b4b558c4e188c5aa4035806a3cc2695c475293a1ee2664c92103d6267a5dccbb9274a450c07b810119912ee67968bb89a4b3bfc79782511a6d325664a8d2b04b209bc6924d2b992a34ac12a8d44a98b11cc5ee8c050745530ea618d29049a3462a61c26304ae3bd2a60c08913d952fe1048036a96f106481d54b594be2aa43868a9ca967029400954af86c6123c1e9529d86ca4a7296ec36525b952a693b92c108492b161c98ac4a94b374c07280ed1a09527e3b383a0a913055c0d6548792460ccca3a54818ebe463a655ccab1cf5513e44a85cf073a17325d9c471176528de31386290c4628daa1bcfd31fde14146ad52c1891e1f3a6e3c4711b8d1a3634689a903c227ca346c1ed0d194aa635384d897571a9c5d55181888a10f41d34f65a89e100c1f68a429e7750dca404f0b891e1e049604ef782a600da661c0e501be330a6e9cdd323023a7a4fac08b010e27d25cec7850f9d0e3e1c78b9c9de70d8c9544d1b8c9a197a68bc1ad072606ca689cd1b1de6345c129826b1a253bce68d827304ba344a68bcd1704be3bca68dcd1b1dee093c1338d129def3cec1288d449a373c2c77b825b1a3524064808f6504a609ac6944f659a32097c77a49019e32359c1288f5291ff196447f8999122e07844804f3188e200bc0198b12929b294c4a64f2d9e5a365c0788d049e5b03e407f8cc29a67112c22083a697733a7c5dc8cfc9a4734cc7968f3104e6348a699cf651a7209746994f6584be096c7b24fd58d0616ca646c04b009a32327aacfd51256079c4874af9866e28f249ec6270c4a2a8249dc93b12792b1687683950ba52abe5ee845092b303940768d5a929b2964534832b125524f64ac894d127a2aca4accaf9158a0cd44ac42f385e60bbc7aa493b955e24ea7bfc2fb1efd520e341867b0ed147ae8f59482a90b1b843cd44e38152138a74bc7510e1a3a5aa40ca4514d20c9c52c547b8a6a116c8304a53a8f6294c1988922a8f70ca419b89249b5336a415b8efea8eb291452c83351255513e52283f11501512e1f68a56a87b120c87d8fa314c94ebe24293ae927b0c9c195893ca32b19648ca88fd03da24aaa1bd437147e0ca451e5437865a0ccc529541f9caa341c0c88e28a81f0e8c39c8c079d32301a4a4c89b0bf524eea078949066624ea557c33706620ce45574105820a10a2a0dc70d08ca506aa07c329065a24e24a6c32f064e2532a02c6431191500e007800702d115ae245846b0ad54f0e171803127854b5602885f0942b119c40988ed09ce285404092d4a5f71d5c97d51ab8ea646aa9f7d1d326be074a1ddc45107760c629f6d43908a105ae324816aa7cb1ab43b5495d8c8625729edc64303b14f4e207841506dd4eee0258182819b03346f753b7815a05340e953b187921082092c3cd02494e968a18ccd01ea34d26d7cdaf01ee03f46654daf9b5e03bc6a053859b2633f406d8dd2a6ff002400380cea6db0864007867f06dd0336008800f019948ee363923aa6bb195ca384125824a46929acc41926ab0824146534788be18bc9c24ba5843e0fc45d293aea68b090402881aaa4b3191c0a69258991705cc64553439522078c4fc5157a086455a9a0c415286d10e623b84388f3f190c23b80ad0f3d4cd60ed933505b94cee9af913aa66f4df4a1887b2a65311541bf5259815e0752113d259044d4c9e1698358a64304e482a531f853211743fc47ad88c21eb298ec41b09714c66004801102cd4c46a3494a702cd4c36243840f0969131e23c84c6a5a30814968530b88f21142926c45f249941f683e886325ff0fe421452f18c7e158c9788560a5fb0b7437c86a90e414bee22f909924014bde834871f0f761e0c5bb912aa5e71dec3cb52f189961672975c75720a9) (q (ReplayFast.packedGroup 6 0x2172ae3c489068e408aae2d11f0f95570e32695b4ab831e0c3bf8686ab7f448c32f548f88f619240ad948ea1570a7485555bd853a567c1a290ab863241c485582dc9e03101478055bb8caa1f5424587caa163174485885cca09f204c4768c93209e1ea2adcc6550c761f2c88f87ccaaab1d4c1fc85b8997b18bc09e9554802f142400b422b8036094401f8cbd04550b2616482d708a156de01d80e30342018a3d0c25723f1131602687a085eb1a4c28482f5098944ee039802b0c110e961d288952275522e19b8bc12915447e367911e9c1f0a74845843d05bd03ae0758e0eab6b188c32f552183c25482942c653250956ce08591a6ab6300bc2ac84e10d561ee2ad7c6fb00ee14b2467c509119d289601e819900c5275627986810a59240e48189d512e2077451255a98b4650263169408967b1db48de85ce91b32d14581870d167921c6550846514b5005e46c8871002d2986ad48a60a1df193c3f450d1a192102c8204abba1a243bc55d55ad8eae07fa912c01b11d1128e2c284a2a1b30b8c16f807321b13236246829d06c6413461581bf29b2461c0098c8d244956ae24590daaa2f112c220839e90df0994158886ea9670264a595121814244828f3d1e713720fe44da51e787fe10145674a03aa2e280a855c6a92155031e06380049e17002c8f34cfd9e162e521dec1b5077a06b267dccfd19f6342412b8e9299f709c412c8cfaab5327b40f089a0ab4f0fd41998428ab4b0ce421455a390d6568622c94fe910b2264442559f853a0d1418f559d88aa0fdc24e559b8caa1f1a8ebd1d71a0d566624787ccab2f195c9da55958cae17baac2c4872b09564e20490fcab2312241a1908aab1f11ac83c558d814e0b72ac5c409119556263e98a28ab0f118c656558588124c0a7afcc5704a209ac7af4cff99fe3a1a822d0451169560e20d88caab03122c3e4557f88da4afaabec2b705623dda850c489214155ee31685a302725022abcc411222555de0f0953b122555d629c85371b3555ce3bd8ab0aae30d4c20d9568aadf120c24f556d8fa6131aa3aceb928ea3b42ab5c463056a072a8b2c34322c955a623684b0aacf166c7fc55658a0a352a2bac4e50ae9558e202845502721d5ca08849caac3448c24e555f8afa1982aaec72b0ae9556e32e9241a48222d2aacc63f0ba9480e9018912896b102425a55578c5e4baaaaad201279a16f2aa9c3f90ea6116c43693c111ee10c45b9555181522e6a3fdc7fb06f5175e1a985d69e7f1dec79f554f8fa644c2aa6c6470152076aaa5d3cb0f355526053905aaa8f11ec0ed55458922422aaa0c4692a8151963239464aa8713fc6844f059e0a3bec12b8d1ea7eb116c9fa480588c220149ce45658aca238aaa0c36308120e8a62ac45b18a954fe1b18409090e0f4aa9ec57d116154ee44785fa99ff34441288e9a98f731ec67f550b99a6366a6c5c6170cdd34ee245950a99a7334c07780fb1b55334e69d80f519a5037606e80e319a5338e67180ef1b15426e1a1909aa3ef0d848fb4f5384ca09347a955398ca617c2a9bc6570be154d620b9182a2cb12248b255118d2a5442a99c2b300d154c635f9232aa5f0ac46de552d9fca13fc7e3552b9ed613fc7b855298cae187a100c0290401549e75d8ec709fe341aa92cd4d1aaa13ec6ad55238cd2187a819d0332611548609b8e28991f142c6474c5188e2080c628905aa7f70d8c23893faa107420c3fe551f86964082a8ec7512955546e0968c928a7714ec75f55198e8e04b46144bd581022f5293dc5b709910f061e0927a8df31be437e831ea07319ec81c5517827204d45054a0395a2280c09b89b4aa2b359c68c82651a6d544e73f8ea104c6341aa76d4ed2a26341c0728ddaaa2703ec0748cdea9db37c469b80e31d414d0e3b293a6a627077c4cf52199db23b342808ec6a0c31b845274b5f8b9e4f842e84b479db23a841378eb0952319542ce49f995ea1b845af49d18c7653b24ccc4e90bdd25de2339061160120a601f825710511aee12f803f0d7524760189312848b09141ea490984b6486247fc99911fe24244bb81df123926be12c8043105121f65a389d107da2752079c87d0fb9005e00b80f300cd24ce7aa93431265224e34689af1522077c4fc458d8a6e1a4c449858ca9db11bca765511856607f2a77c63729dd368e1598da2aa1f445c30f550d8d5653aaa85c16328aa05a2a84c9890e1a2602a83c46d03a5541636386d3052145a61c5843a8d771aec8b44e7799f209ac12f8e769e0304dc7808cacaa07078c2615501891a2e72a7fc3ed23e953f609b81e11926223c35a42018d3608028c8c395232117ae2f59370a2fb02a42af4bc9850e0b3c5e447dd8d8a45f235ec6bd0fb953ee867831899ff39ec745825119fd53e631b85cca9ef11b49ed54f58c32183c2e64b6396321c345b14d1da9ea34746a3824f1a5953d6a7a826704b63be2a7acf0d04a23cf2a79c63f0b99080610084c8a2e7003c8b954f195d226f402e8944a9df1734309866e8f6711bc3d954ed8fae1ed2a75c637204d2c4e2388203162552ae31a865d214e40f292fd4ab24be1c82a74c46f0fae12da9d3c363081a4e9a2dcc8e1189d14ce3a886310f3a168c326911b116622d444b88ed0b721ea43d2842d0a662172a73c49d224617eaa72c3e10935538e36584eea9c318a448f53058e26) (ReplayFast.packedGroup 6 0x52cc26a928eacfb59dc34355a3ab4622fab3dc7d31dc559e635584d8a257190489587b0a31f0dac5ca47b58c821ed43d8843f0e321c4c3c29103231e2e52a24c46f289159de2d68be6aceb11dc05381daa40b16449025057a0ae0f82b39c5a7099643c428c8155028a13ac00994b30a5244bab38c45529fd59be364966dacce1baa057c09d015e004ab35d121212559a63dd911eaccf1a7c34e929caccb1d4c5ba5663829e3cc49d091212cc305e40d650278c86409ab2fc71f20e154f6327953ca2af505c1949156acbb195c9ed565b82e605dc89056598822232a6c9c6271b2621b22e5c71f20d2172c97055e78c82579ab2bd0c32479595623d86492b6238f4019826109c21a9c94e56538c6e5132442c351204116ee2a088850b75594631d87d70cdd593e4ad86e8ac9b18e4460866ca08723b44098c93208640f2b25c65323e55926860801309aa173ab23c76520d1591694d85f4ac8713bc278867b000e1372b20c4dd16c158fe3a983f90c624fd2b1ec491206d4ea60ef93a8ac770a2c29056398eae32f2a7ac42b07715046a08849898530c5c1ee4bd586c610344b64b6b899630a43a38b6b29ea1c1c5ea912eac6f0fb4a3d563588f640da90fc345243d58ce0ae94eaac6318f4336562f880a51ea863c639218d58b63c385f4ac5718f42ca866cac53123c81b562788d245eab12c0c314e13d4e3dd83229c3f3d4c70f42c7858e0e3ab11c64f273d33b616380b899770fe46764c71890a087c19782fc838b32ec0e24c298c7e30a481e812d11ea31c494752a3a73a502447a8603113656d26dcc3ed07e60f9c4e54b7588b62dd46274da7a2424a8c03f4d959b72369a29dc53b1b2958860a09120ac3f0d042b3454f8a9e4aa20fcc02903f154eea9d873cab131f6476b53db891611bc3229588a4170a8c03f4f09a416350c1288f08a417093c12d8d18a0e7004c0b0816701364f6a59dc031242d28be14e8322943b111483949dd89220d1484549cda76651ac81c9418932b273450e8995027a277250ec135027228ba4e6ca1d139a04dc59d509f85de010c11241f983f21a6c84f49c7808a482a1e7c3cf0f6927064e789c10652271ab0ec6270c9e1604aad561b8b22046ab0cc63d23bd585e3618ee09e4b3c94b0b8f5b04a235cab0bc26b04a634b2b0ac2511d21584e23984e2abbf02a4aef4d95aaea3652037c06f004114eea3a95750a75584677382531d354e667ac8f2304a235c27afc465282e1c349cc4c579ebe315c77e825f1e51583e31384a2ac1b11c47795413861e44629a9c8f111ee212c4359412918f0fe422d88c7227e10c49a9560b87f24fd2b04c2071971581e0cc8d06ac0b18442285603912a580601885d2abff430486454a5a15a5292afec6450f7157ee1068bdcabf3433c14a55f78f5e067a095c369025557d628891e2867b5444159833c8b7b18bc09e85bcabe701dc2a4911691c3189c3a988e110d94a7623d929cabe306f49fc94d8a62727ac9898a44a43f123414e8319047611e4af893f9037a487aaf8c479091a0a74a6c95bda1fe56f2af7c459224955f61fc939ea5a7195c9694da7aafa369a433c32910cd4f1e35c93c6aaaf078435a527b827a555a013c02724f5323e2838c8ea5a705ec96947a1807e1e82588c0811621471623591c4995f077c6575593890e564a5b0c63716c14d0e23a9342a9bf1914a6f550388b2540a0dbc04f036d56be2a695ae96ef1c5c5bb43bb891a0eea5d2c48517494bde97b84c6a66b11dc99a48678906219a01ad2a9006930162398c0487730fcc1dc4bf587e62fd217bc48505ed152e34e854aabdb195c88782a52b8157ae32b95c10f9557a632b95e788de122cac4c7d32b8a5622adcc3f9298d56363ec912caac3189c57b539faac2197a81bc7d12b712dce23c871f273d21be1ef8b7281f303e443741fd88ee5632010c021206e07f260ec63325b90f861f0836126510bee6068bbb05f63072261c45f098557961cb8420abc716cc9b955e188b218cc0e450438e8e410a6c5c6111b1532262058c88abbf164c67755dd874254641cf55db88e20b92930c62d0ea216e26c9d0a71a35364632a877085630ac46cd82b7856e36441598d9299db33b42189260aa8f0d8493053cb86f223626c1cd8309394ea622c8cbb195d45e6313865ea08704b4a754f058fa2216273bc797279610a271ec6492a8d38d62ca8770833b3c140ce8f3504a234f270fcef504b23c620cec263049a34ba0c4c1891a86067467841898312066c71a418f831e06540cd8e1e831f33c40c78cf49c7306840ca8e609c6f23cc47b883b10d645e4219849a99f31c3480a4cef8c724ea2671ce7719f23a4c1288e8081bb03746714ceda73a410cace4ceb99d633b471e85091c6d33b627f85031c7133ae6768ceb09f633ba752cee10bba395273cd5bf08510ac615b8e8305623a9215bc2b7056a39e2aecc4410e09440e3c29102abaf026c0568012a5bf08141464d878eca4b7a66bc6cb24c525fe2c0897e991308bc87e40df9912037c66b8cdd01e2361a7d2cfa50f1e4012a84d50912a92c4603287071621329e2c2890a863f329c18f55d58afa24baae9c00d000e02daae8c15729d5573e1b1840d07454c160f1863301124b72303c5410c0e16ea152c2a5260957362c585faab974e74853911a909f1a7c42755c98a62)))) (q (q (ReplayFast.packedGroup 6 0x47a405f52ed82b225c432c859b2baa3b3275bc59d1ff12ec636a86c90a3d00d626c86ab0069130e3dd84c294db1d9cb604a678b4e17bc02991f292e325c42518a672c8e14bc2d385b509460dc40ac82ab0cb21f6475b90af09963b0c10090f1073a3a1a533c9710946299cb63876522821c5438d86572b82443cb3b8b9494cf056432c80d30b0a166cb67497194ce056425189710b0a17ec45a88ed12522ec24b8c15912e211642518a6d116a22fc409886b2a06199454d813729fe26ac5ea8a8294db2a7c2c485fa94cf05644b896d308b2128c976956f093e29b42408bc114ce2f544d152ed82b221a444d96a697632a8c4ccc5351559260638b8bb092e35b344fd4929a0d21d8c3ae96f88cc7191469544c396ee5702251c4a312f2128c0ac92ed0986569433188b5117e204c43589132ce224a496988fc8cc725c425196cd29c24bb4ad2864f0b4e0564aaf86610af25bd44c484790c82260485784cb29be1c7c3ad86630cae4bdc4cc56f582b2193caaf96e9125d569625196cd123d4bb60ac96cd0946130c48792ed116a204c9008982a5db193c0ac95b51305130e4b384a392e25b340ac92ed2b4a5bd44f98629094622d440984c329b604b487a8a8cadeb4bb4b66815913e618a425188b510265bd265ec6232402204c45a865f0eae180c65e55a5a5da2cd2ab7c3312add4bb64b896cd02b227ec31496fb25da128c45a88bf102621aca818665122659c409690f513564b4c54152ed8c52128c45a88bf102621ac3329201122659c409689ad150a0fe4ad292ed0826292ab7dc62908b2128c45a88bf102621aca8186652b4229dc0968a7321ea29e465689a525da0f7c20995a514815be65ca95ecadef25244f1499993321a1ab74d0af2a3243d24b8c1590cb25bc4b7b89710b025ba2b7bd6f112fe5b34b7894e102b2243c22c96f70c9e19841fc9577116a4e7c47e88130902480449492d312615bde49396f18b0a0564b7856f5951e29d490089f2ade718a43118a34ade31964b7456ef8c52188c51356ed81622592ac4c5f30bde05e49415543a6460b82719ce330b6e3daa764c6a30dd13ade2c286590b3a5622681ceb71a0613f4aa14d039d92142c6814eb79d6e3af42828d00a02f06f480b56eb806606b27dcc03302d125967dc809f0025246eb758dda8adf15bc48d8907026a2592b75c0db1b315ba62ce8eccadcf147c28c96e58d421382b71c6590b3a25fc766406b853a01aab70d0ed0d42344ab6fc67b09c15b36b668934a26f19ec33f867d06de44dab6ec47709415b36b668159212602ccb6dc6592db3166c65ac5851d990e3638a93252539051ea348147294e424c0dd829d0922412c1c6929d196a1c6cb6bcbd90aad5b3eb128dd88dff1bfcb65c07b0a5936e689696cf139f5b2c6dc89ceadab0a4c997851cada70cc453856cb9b725b2ab68c17f02fa004ab67d12d08423ad2b66d01d2d8f056432c85852d8d5b2e20283f913915b263279682939f273c1ff8b2ea38f471c59b875116655b1e3ec8ba6ad8b100c1968428a5cf183497356c38e0a1a1a813d4a3237a409ab5fc931125614d449b55658cf61b24270851c9617112c58552e986c60f7238bc71d0e2e1a1a7dcd6bf00253ebe90b91e50a39323e7dc8c8f2aca3eba951c1392545201e8f292e90b99041e2fd8807020d5b0626994f2ad7f4624923508ba19e4a6c84547458b5a1d129b9c0110b5e4dca630c29d18c115de19c857698c30d0482d947f18c25afaa3fc4190682080ca3f56b782f25ada985c36926155afe04d8012ac471204b1156bd8c46189454d53af87e24eba0acc159126949d69ef92752b555aeea2e89fc82b307940ac89faa6574cac90d56b98ea21d4c53c56b782ea004ab5ac4eb0a3105660ac8934aa8f05d40a081ae82b3551cb5a96b702b2053c20b8f312742026c009817903555ad6b5a96b78cb2468ab5ad547277a2ab480e8a9f2a8e22a45518a7d273a5ace47a889b2d5d5ac68c48450a8e751cc00956af8c9e15f488d5547926a07bc549536985ba0b8434e9368a813180ca0447e587ca551a33cc7e50cf15ab65ca914ea66b151c2cd51c58c9251243e98489037611bc1a1829d238a4c2c1e781210c9206ec98593d326692f062028bc1195d5aae3ab879aa5f710c497d56a9825a0f82b53c5850bf55a9622b912495cf1d5c09c8ae68e7f1cfc09385b2a123106c84850e586c20f9c97d47418c9e572a1e5c3cb0e824392b51c88f2a055a861a1829d08d6426c16e86a9123a47942e9569faba646329b0d36123512d063a9875116814ede23b93b6ad3b106c1a69568aa6b0d0ca9a5241a482128ab4dc6270cc2429ca0b4d8190263602a3acc7b28ea31dab4cc4652d0551d63518c84a2d305340569506900702244014b6f89220a745b78341087202cc23b81bb22d20b9433f8bb7006208628b4c1bb08ee02cc21c845122d20b92918c48908d60a7491891128a7714eca3a48039006139ab4bc5170b995a5699987e120fd5a4e0f483372d0d5a463b68edead1f16244585197825a465ab05c7532c154096ac290252b2550063ac862d28015a36243840f2ad15a2e20293a8abbb11c410183632bb95a262358ef308121e141078bf09293252447a5687880a531ab42c405273d5a0e51190a72b695a060698de2ac07084c9be9602acff133ca4c528f8c7e) (q (ReplayFast.packedGroup 6 0x122caf5417f85422fea0acc48721fd03ce02281591955027e0d480372d6d02468f68320808b0c340bf8045012203cc1a1829d08d6027cac8804d231a1aa426195aa813f05fc1868045012203cc18b953509120a7423586570f764dfc1b593c5013e5adc2f9861b125210441ec436b861a05fcac7804481e7459488e8489068611ac0798411047625b41b583692dda42aa079c46b0686122488e9165045a1b4c14e836d0e2e16b484e90ad02f203ca116c29d25a208b21b6c343223a4594a9a8489053a11ac84d82df0162027cb5b822d213a42b410c800f01e6186c89b422d853a22ac1188b9525322592048c17f01220c34abc804481230c340bf834314020114a9a8489053a11ac0ac8659125241e4048937f278a464c04d914f231a5adc02780f38cae1eec2fc40918686166c6e94045861a05fc2448343053a11ac0ac86570fa60114048911320424074207932b01e6186c30881bd00ca303c4168c1b0e0e02c45be82df2352058407f827123ca175497640f3861a05fc1a18091008a195c3aa87870e624084244846b2226103c995901d07561f4c14e81590bb201ac87f855307760f045ca871709f24dfc26686a9235222f48ba918d215e15e42758cfb0bf622d44768bbf137e03cc5018e248123011432b830d02fe12241a1829d02b208b40df861b037a303c416914f01621eec0098b7d01ca2eec048804b0bf108b623583430912444c14e822d17420e3c5db871d2d5a0b72116c46b00d60d0c24491130cae0a74494842311564b4426195ab172a0db41168b770be508b68b2943b12c90116186865702fe12241a1829d08d6056432c859b0b0a280402287550f0e589c87f8b950d52444c563855324623b8420783c1231a013c27c8e5326563a3c7628cfb11890116186846b02fe0d0c500806b0b0a19642cd829d05d205642ec9113158e459c5bb8e53184e3b84ad583171d1e01141d986c3045a20bc453877d0e6a1cdc1b783891da9309e244877f0f761e0c9e98bd296ef012c8654ac78686374a500c065105a1ef63838c988aa7444c1a1829d08d60efc91883bb078217d494d95908703154c4d98a7f154a0ffc09c87570701154e436915109531d4453c417f861a05fc06996f1196a3ce40ac86590b3653b4b16901d0fa615e42578553259a12a22a9d0f502aa0514a39800d12c912a62fd88b511da376c0618a0084ab3a4475082551d6105fe06984a90aa632d432c859b2de2056432b87550f0e4cf4b63817f0162330a2a9c30d196a19642cd901d09525bc479c846b02b2195c24587d324ea12c42118a4f184e31b45bb95ab2b821dfc3c1871d041e453456382e10a2a154c05890170f7a213c0b18dc698db1eec99e96c6984f195c2cd901d198633ec2aa895b0dd6083c34f90af25ee371a254ccb51e720c340ac8659184e034c2cd84a9095e31b432b87870eaa5c1c80c80072e115c1e32b947498db12a4257865724ea51d2613ccb50cb2166c80e830d0af23ce40ac80d3095e267c2fd86570fa622d447697071482309c3c387552e2631b4ac24c27947e290c0618c26ae271e1cac9562d942e3174565c17b2c592b1e2cd93350a920b82500ca011596278c56349bf931a26fc4f189baa40f1a7490351fb8c1647eab88c60d0c1617c2b87c6570ea95c3628f85190d424562b85c6a124415c2650b8c5d02fe17d2a79cc3129e55c1ea2f957714215c1631489ea84df09bc1398d34ae070fcc1ff8accae03545c82d56ff853e01fab7ed12924ca1ee2b7dd20f0be15b3686796ccadeb13ac02b56e385c61aa439056d98a32147c01796cf8dce1382095c17d02555b3676486cb05293b2614a8ec90519196e32d828ca5ab03946eb5269852254141244ea79bc23a9c0728d0ea1a721b45524e33a3d2574c7194f3981a60c341a694ec996b056465a4f098cae434c85b92d49c3f387c6524e9388a224a48d285f29c6749a40c04de39c663e026c3c1b504c21472655d6251bc531ce6398d8704ce096c77a4c739e123ce2127ccab049e0974639424f9d02093c7495521a61e17ba9e2c343053a11ac9e2909aa6d72ab458089faa5db283c4de8aef2a762bda966ceb11a0e096c74852b18cf64ac2959c61b125116de7148edf0b6e3aea37cc489053a11ac84d86a90df21c82413c1bd104d42369b582e097e3080c5f8905a9b0f3c246944d1585ba2474354c2e30d520b7267fd0ff0e2d24a696684508f5b42343d6487b8fda22fa251c80d1a290c3618681591dc50c36186897910f6128c0ac86590fb224a4b6c488fab6a223c39e487b861a21ec4bc4a698c82361a4b8c0d3099e376243dc30d02b2034c2678dda8fbb166c76644cf818629a2186d521099e4d740ac8971099e54842518c1f25da4acc5ec829d08e20aac344820f0e3a0b7c82882e5013e3a1c27c8c1f06e21764186830b155e3a6c2758ecb0fba21ec8758cff03f541462389050aa43133c25186590fb224a497647158cae1c5438d8bd92b82443a0bfc17f02fa2592959c65912fe4aca77bc15721e9133ea90815925da25c42518ee31e62056432c87d920d21d8c26180d32dc630cc4b2820d0162133c77b552182b23b8c97696cd12e2128c0ac86590fb21c7c834914111fa10147588397123e54844c156c7a5ce52342fa85f3202e13ac27489650e2e02c42678c30ab4b12042418956a5ef) (ReplayFast.packedGroup 6 0x1f643988479243e032caf8806b21fe0da41084f0988ae27b23f2c84305210fee8f383fb239d1be65448a7d155a1f9455142a185422ccc04682a10df2298ca9e8aac92ab29f455692a315451be69d9846d03760d2c14e80a706da01ac0fe8f090df2541c0908205019641ca1b6c0a707090a864aa808d06965aec0f082a1155a1ecc40986572bce22d496842a19e6a078455686570fa6579c150836c9e6b53745564f0388121a5a4aac08d0cb23c0c4aa856b116a204c476941713da4d6c2734f03a3460d2c8cc829d08d612242b588b511da4204a2f8a1f070a30ac05193f90aae032c3dd916500a201542fa4a618c9e197a4aad53d14c102360468a9e82ff4dec436408d811a3c0c88b817f011a3c0c4ec8b33008a43940bf808d1e06276459981eb13120234781804503d654f44aa4f0394e23c0c4d84f338ea6506a781c17f011a078478195e90c9227ea781caad02fe02348d18f031ebe122c4da92750cea2a245518a4f07e61d4410f8f350e4e298c38683271e7a3d8c2578f329e6b2a24236848b06a2029cab490232a0e0e5c93a8a4f0726087c9b48f351eba099477d4f5f8c4a2a2453e83f30fca0d843a98aa3232e4f02781c7872e1e3c0c810835325313c0e53e92f70e4e298c14c870d1e060c941a98f5f03ee293a781ca6314fa11b4b468a4f27de07dc1938f02a5ef29f4312886d11ea226ca0292d1ad5e2a8a8d1c1e113f5445e49281eb134543964f4890b28b6271264dc6591453468c49a485f8c4a226c42f942c86db2a8c53e90e515110a8632b848b0f961e0c3bf95e90c2228a41a88c9b18860a841b65045843e2a22784c46d014e07f49e19506972f141476c4b338c9257a2048d0450bf5023654f857d01222e5c784808d01162cb44a4c625166502367848b97011a02444a489609e132e5c046804515f92e5e048808d172e3c24045832b0186040a784c04514c52e5e5cb898912932524a0b4b97808a25523efc08b29810236538809102fe02341a885fb096722d447682f1955a505c531408d82fe0234259809109160bc455695690bf622d44768625282e1e965518a6328be1d440538a7d0f4a541c3838b9685e3122c0dd85a70c8653dc7849529012a445c178408d896602440bf85d90fbe262c04689b28fbf4bb424586572046293c93a87de896705fc243970f0bf64bdc459968d111655a439592d109654bde0bf902113624bb653e957713f54b46750896505de3a42367c6cf0a594a6624584092e264c0c918c6d3181126ee45a88130f650bc67508e9105e23b724dac353204526364c689bb027a26d2108d3f918860b8c17082a1231208443434be7adf617ba3d9ca630ffa27ea381d49d17cd1b3e38184508ad7193c8ab43898fa615aa048c17f0cae1f4c24587cb0efe57a43088a290d9e579c2378091242619f438087b30ede11441c488caa3af1624485488f83c2223a4b9c58512e517e623b85f8a38b00ccb7e51a9a38a38f25e0c1df178145d60f0953aa2af1894aaf496592ca3172259c57d096506260c491d692ff16144bf51518b0a575263ac4072e050e661cc8c74961711c4585514d83da5a1a855c4872c4d065e0cb9606a02f01145534f39853a587a644c48d19111a5e1a19182804f1a5c0134a0181b228021c2d113053a12241a194d908d60e1271bc4571c6d360e22c8d829803078c6004f2987e64bca783c1e32915280e0c68a02991b11c4646416b88f605aa729c6232d4938962418a6a9957120c5384b51ab42262a0bfca9f0afa05fa4afc07f002524162c28904901318a422c939e885b15f45a8417f953e29c45498cab02fe10b23aac80914c910b621689b0885f22fc4358220885b120c4048aac82ff257c5498cab02fe26c417ec2fd14c505fe5498657195611e421687550f0e123c32784830c4a198445f886b13621694ace8a4f02fe29f2216c64f1362120c3128661117e21acace85a511665a1c1928a89149e148c3f195a1085e10b44fd885d037619242d095291b02552453e4d81853e0a842964d15841e407a64dc7bb1936570211bc9f311ce29d20bfc34f0816080c87e823702fd32d6876960096675a6ca0b870d0c0a4dba58ac4590fc5202622d87e3880a539a396c3250e6916961968b1485ff116451d42fd86525a1a110c48306523e8a09fc45729fd031611082fd05fe031439687e2823b04dc599408d8f3a06e4291864f0c4a5bdcaaf88b3116a217440988ed09ce324c436903d011a047409f874910121692655ca9303da26c264cc45b22ad31b6b598534945b4fe482d49738afa25ca4b8c52b299d257e02286590b360d648ca897112be575474f49718cb2166c1ac858512e23a7c516833715f9309e10d8031005a38f25fdc0190d652efe9b6909c925324a4a9447bd80ca1ef4a6c430d916a23b4186473591da1cd25ddc92728be24da5bbc6cb0bdd2b1e3c88ffe808b011449a44b5890e12d24b2ca1724ee0f142fa48c584d63c1a45ecea11d22095c68347df9d223a8467d824d12b64c1c73f4735a7723602186c96710da26220bfc17f0e6503ce87687df05bd01161868045272203ca38ec27104c63ca22fcc439016634522a9d0ad0d9a146a1e7d4190c920f3a261cdf101ce34da1e7c3cf188512ce32793aa81e7034c07943bba3120b721c7c6a5074d0db62358ba109650dae2f495288643))) (q (ReplayFast.packedGroup 6 0x119c232898ea0b3168c82c517b841a004a873c3330806126a81bc0bd0225272623a90368aeb1944291857b0ae91b4e3e986d287eb0fd41f490e687eb26dc1fa89c8a23b18dc2e850d5a7f20b82827c467209d2fc6101905b17e25464a8b4e7985b20a425e2c44105462f1270fd11d229e4dfc9e24ca186c60e9a2b3c3490acd2eee7708ed90f1a3b7a3dcc4790e361a7c3dc4b15a3c60462581c427054210924ebc29d091a4c2a4c9c99313ae04f44e54a398da2433c18e49cd8a421b2c28c438fa11a112c1c749bb837611dc0354987abae406a4aac4811011244e3bd88e091cf090c54f4885880a39e2164d1410eca1bf41d082c921a9216e320876517c51e9615180128eab00ec5d146d3891633641b645db8a4621722eac16f15010cc61988988861b298c1998a4e85fb08845314243848607b43128949154e193432f88b3117e214443587a51512090c0f6862512920c342ea8aa70c9a197c45f886b11661b4c2028429064a22dc406888b0afa0bf45388a6308ae0cccb428a4f086a10dc291822f10ba168c55185db066e24d22edc52328d204b483981a3063a176caae46d38baa090c0f6830d0afa19649d987dc8bab090c0f684930a7f19645f5430d861a1b4c12189491472189432681ed1376197a186c2430da60c344a485d50c9a555c45a81ed102657840968caf0c4a239c3fe888308b206e458c8b032d0a148c2be9131228210dc9ca853e8bab07b458e87550ff90c36369824303da18944a485d50c9a197c45a881311da0c343fe8a628bab07b4554864f0afa5a6c52f453f8c821c1c3d785d50a7d1e9624094f529fd1cce2cd8c168da7252412186d3154e18940f6864d0cbe22fc43588b51026124c32c857d14e24bb44fd8ee32a06307c4aa89348da7120c2be81ed162a27ea298d1ed0e661b4cac943bf88124aea121c24303d603642c486590fb9090e1df8243152625242458aa71226468c3d286750c9a18943938a63110a0bc45568aa311e223d43ce870d0b461d4444c8ca10a62216a489c6592346244c3e9836d2baa559a489c949154e298c2be864d110b22c455647a58fa633622eac4bd0ba90efe549824318c659ec1df46f9880e3ac2259cb6316cd0efe312864d0966197a1b6c46d091606ec3e9941928d2424c9cb88cb139a484c165958108a20efca1c430d93da505c4fe4243910a2a4c4a4848b061a1be48d193bd126a11ac1a8836d014e2eec4da9507072642349b4867b0486387c52746f98f4a326c9de94050df11e960f0891f03c218941a8945d147219343d2857d0cb91e9645a88ed1026244ca2f8a1e861b0c34810835112690c36312894923464ef43d289870c9a15f4186865c8f4b4ef42458949280a189455387a511e2226453e917b15451e96a028bbb06a20aac55686250f49466632f816f1166227cab94885910a46628d6c16f1ca946666318a8902de25240c28e5498c725245534913968a244c51d4955a09a3c0c1a295f10196487c3ec4885910a2a4a471c363091e102c63188e2910b25542478409110a2eec49a4c6f891e11c41b181bb08a20a7c3f5840918de5a24a62958500a243f2442c9550812466444288cb08e21024312864d0cbe22d41b189890f26247a8ccc955129222144c351978e62453a3aac8130ea945969fc95f106d201aa5ddc3512ad12d061ff8a7c92ab459454989550c4a25245a0864d0cbe22d447693bd1775255605393b329ee25525a0c987014e4ecca7b876d1dbe2d045b4517b8eae4c828b2c57d25d9445e15182a0a1cb112c22083a2929705bc4a550a1847a56422f0c16f0ef61782761d4a7235a51a23f1c1ed0fc5252e02d83ef034925260468a9e8f67115c22a894a8eab22d42b5408d811a26c21c0c4152141023604683810bef07ac49a4381811a0e042fb87548f3f298c3868aac8eab16240228a632d262a4a2fbc381011a01142c48a630bf6022c45a894910262ab459987b28703023449a42a1891a45ea11bc90f011e248a046d0e503da02342b541fd88ee029c1a290710eaa1c82046c8bf10d643940f681fd046e0a84046838127662a241f591f508ae298a1c0c4910cae07b42be9687064a19643ec935d0f961dfc2fb83810eab11dc14e80a70d510e062be8381090207b420291f508ae1d521c0ca572a7a2a2a0fed0e503da15ac87281ed117e21ac45a88ed109222cc11b81bb0c4a02340fe86490702115c2028429093a193c2918325066610d421b885d149e195cb8785a10c3e1cbc37f852d00fa159a1c0d3b314c507f631282f1091a06ec23b829d014e0d140fe90711d8607d416487070192032c826835f06d2004c3cf8380a1cb0a84549507382b60524811c0c91ec7032c0094f5f819608c418e4f35845e47f42b34ec3891a06ec23b829d014e56f260fca930e2b56845444237846e0a84346856b0d1a26ea11bc2a10d1a1964312808d1e6a307c3ec8715139e15ac45a88bf102621ac11b8ec313de59c44f84ec388b2239c8fa8a729b7310947b28eb48e2b11e42488345053a30ac38a861100ca536438380a3203e1ee42ab820f0eba2e5238ac491068a0a7438a92e3203e028c10796d6983f124432b8345053a0aac06c8c1f1d5236e4a38847118562f64354820f27f20b7c74380390d3a1a9c6888ee71d86098c2858ba29e6b02341508659091a0d1414e912d2e1e) (q (ReplayFast.packedGroup 6 0x1c2437a8a89090a0312784d65d129128a68d189b0896f011451484b714c627644a489b1126a2ab44fd8c7d292e2a8c40996e9116a573454c4b33a92627f225bc045096d28a632c8a29008a298c5998675155a3a762328e3d8c9e360eb418aa297cf42dc5f3486f88ce5a0a404c47108b622d445f886f0e691cb640483df0e59311e0ab8c4699db189c31489fc996f218c43488ed11365a9cb5f4c538b0252aa46dc4652d91127e8928fad1e110bfe241849f21f60bfa0d8c6270c462a92081c10303622a9c54981e713f611cc2719663129106c65538a71020606c432c88db0fb22a4c24189fb155a44b454483ed2b42360ca3d886310d21d1c55188131136169c649812d24a22f062b58a9e91b729c408181b111b629a45498aa313f6188c22c84830c9e4e7c1f68bd51511236e4a488db2c8e2a4c24189b115465a2c4fd48db9292234c549842f10d2226c46d93b90bf627762c08a9891b726c45e08aa283632a9c4ee81b111a61ae433a8a93090626c4551962f155906c60d886b911b506c632c87d918a6053c9d080a1012a3aa4b5b81b106a9314e33a8a93085e21a444d864f2b6a45e45b349dda8da236eb09894891a72a4c1948a62885f120c7d18429080a2682081ca710cb22a9c4ee81031eaa51b4469410394e227745538045129a19640818c5314d2011449a8a9314c62a8c4fd862311b5040e5388aa7020610ba469c7d911a510be8a88045085e2a4a081ca7113ba2a9c0818c638b0a24d2081c473029e191c0ed8081008a25346318103085f10bc5314c63925610bc4914103899e040a4eecaa7008a25341ac8659232a318c629865713ba32dc6078659228241249dc933512fe3a7a65bcaa7008a253455189b115262f065e089fa93bb19648ca8aa7008a2534629909301020d644d88a9314c610144338e9d0e0e32da396c45b08e2189c396917891c7053c9d0965b0355182e20b8469091612c41a889b51232053c4ee860b268a51d21cfc40d06c611d40dd814f1c7a3bcc1cf918700ea33b2469c045129a0d647c247118c9e202237ac4090916195c3c389b5246112de24587d3096d198eb09889283f71e8c101824b055614bc38f8edb1cfe1a540fd882311a61c4437a86f70cc6238c76e86d1030a1eec752cea51d8d47c634191f08e8712bc0da436f8e860dba580c90115c90bde3bd82f68ac318fc40988ed1926139c81e8b01025a02043a38707299a158291dc5a30bc142ae105949e98f711945118a348e0327a44cd89e50ea2308c4e244b788d248ec25b45318a621c048554c71933652544e24ba5a5b631ea17bc851107e0cbc1f88ba505ee31c279fc3f1043e3cfa91dd34106ad437632785810cb90e96476881308ce139c64987ab010204b438383a49eb70fb47ad49c183ce18a422c9685092644949cf83ed13813eb60f38f2696d716445b54bf1869e2fc24c0c9810d0d3d6e3bd92609e7b189c3148a20885f10bc2fd472d916a1cb48924f278c5257ba1bfc37f1df704b40da4d7383be46d2157c36108ba218c15788492579351e95a831a8ff70d8424287fa9a5f18fcb2442bb88ba50ac15d42af8f3a2184431885711da0aba68fd23b0ddd0aee86e82ba84a7094c68f8f2704be3bea696c43f252d097600580070315094e12e825304d634ba12ecf5d04a235d212dcd4704b609741398d2c84b73d6c12d8d729817306c5be826b1815351e7d68d4704be3cf27bfcf7f1ab551fe01984dca8e30024003931496b700245ad5453869e1c9aa1dd453022550b630886172b8a2502a11c78d1dc1506e00381609b03360430f47618e361d8494e53a989064ea29f7c17727dd4fce0b9903ea7df05cc9fc44fb89f62a629eac05103654afe1a892be98834e146204a39947213ca620c0bd218231029d7c0c92941214e1b4814527a91fe63fc8853275d4f4e3c483dc95b32b4c1b08ad89a8b10241b18d450dd648a43649592a79f164408c53cd91be1e629e1d49900a614629b7c13d0eae4f3c93d536d8f7652045ca475b8b4e4db432b95ed2df21dfc3ad936e854b1914644840b26560a94a65512ba26a1d123dad12b0f6a1c4c38c875b172a440a9dcc765215d4eae2c881128ec719142068363054a532c5f1932b19110a9623a84910ec60a929cad27b27e64952895cb6d0f6a44ac3b0873122054dbe85795888ebb4dbc38987192df257043ae9676a6df1914a658b6d0cc61d8c39895eca6db1d84b6042a58eba4d745ca90fd054a08f4a4e535d8c8a59a41528784a67b59a418e532b8e261c643c25321a0e6159a985c7190cc53cd62468f34a46f48dc1ee4c2788f61924a118c26a60f12fc7c85303888a4bde2258367063d150e2bc85428dc70d2437152ed812e5adc0d952e3840a05a25ecc479053a0b7c83884911856083c2ab87310e5e2f643088d2aa4ab117c92a509988be4d1c3ab9098a43f4d1c9e6927aa267526c8804a2d869e2004209822f295a4adc76486e719f927761b1913293af0d1414e8a2c842312441a2829d08f2487c06595f113ae43fc108823d0e6227725c9c35f172548c624790fd260648c43e752d18286054c0094a2da8fe28b2371c4130dc54b2e5ca9470a5330d3c94c52a3ab8259da94cc20308325c028fec5a32c7147b632996509347030c4d1519fa33e242a338c6370ce1479e93d93cd2711473e34d92ca931f) (ReplayFast.packedGroup 6 0x43d2142c6f10cb216744bf8ecf1a0a3a7c13894f082df2e54ad541079dc619640b7832506e202141748107068e1f64322875d054a061472a853115f61ca41188e91050a1694758428584960dc4142828b072e39fc76c8d071dbe1a6417545a5875a2a22298caa70e8622fc435827511fa1a3c2ea42758c9a16146388267a29a1752083c16f06ba11a43e984af0a62191c0ec8eb101020c945278267020e09d2133c26704e639fc5e48ed88a63178c2fd8531116a23b437c85a482df0dc404286591382571c3ec875d054a2a9c0c28e55151205bc4d849f1954e27c447e84050ba927c64f885d5066e512a4f8c64d18e127064e08ea1149e09d419a8a62938351744d1caf91d41041e631810684eb09d449b47298c8e1ca4602498f83324bba164ca51059228f24c0c6290c4a265a485c90b138a524c4cd4959a1be498a48fc5031fbd130e4ac84c31755244695a8bd2918b341c76c850b1d751c76462871d192123167c488c51a7d24362d88b94920f16144a247018cb2167438047a58f4a4272482c44b21564ad2438c36308d20c1ca9f4867a2a22e9a41fc23100ad202632c84f90b023ada372c6e50dce1a1a076cb950b5203b23ccd1d712091d0eae186b514691cf62258367172a0c6a076c7bb01da2e52380c97f1d991ace5078793128e204ca4b87931581178e65385851312260c63e891e8b4b1c042d245318bf622d44768813137e14c457785e3292e1cf456045e3942231ec4ff45a5921a241c4c78a228a63251c4a1917512210c461888aae870311a41c044b5868a0a742388bde885f169c89e4243810a26c412181e111ce326c215d42113f5090e0f68659232a198c1218a8c87e7268c47e42fb8c4e18a44ce41db8b0a2432042c0851361031623484b4810b007c0428a71018a553c17d86271a36076c1b18469116a10243c988e711da0fcc59c89fa87e727ec1b1862717fa1d1ca698a6283b717640c2842f11ce2ce42ec81850c4e346c45b87e7101a22d447688131166227c428864d151227ec0b783f303b6139c0d280f1090a05bc1f9877b07722fd40d285e30f3210ac00c86b30f55076e0b783f303b510be33a8a630c4e346c45a88ed10262a244fd936b02de0fccab581da85ff27ec591893485f70314aa78aac83b7395c72884af1c9d031647384690c9a03143d186271a3622d445b8897101a0b2417d836308121e4c0ed89fb06c6122c23485d90376508421c80b318de1fac09690250e8e520c39c9055130224c41a68dd515dd076e1b187a314ba27b482c81bb0c8e04b40ed8ef285f7189c68d88b3113e1764473818505f60bfc8d68a8485ff19342d194fd0bc227c217dc64d0c4e346c459889f0592407452e923b14ad0b262328d82818b239c06282c91559076e0ed8c070d0a4aba164c48b08d219143e9942d28b214c49959580818b17643268185018a06c45529199151503163e98e73011b05bc5444085803e29c404280c513622a4c046848319da346c45f886b05fe27ec5568325101103164d88085003e1764538808d11ce591c263906903f61d1cb798d1b116a22fc409889710d603142d289eb195e292a062c9f3193a2a3a046d01d11cd021600f8a71010a0314676808c818b023433a81b0811b234c68d88bf10d650f45494085818a11d400f85d914e2234c3a18363091e3a841aa840b011a19048a08765010a0e8413c94af07aa5354b34932b05f60b24779408d8c9a5bcc046865f116a22fc409886b085e2964547958713e51d0e538801f0bb206143a1883f1ca91d0e32689a90e86262a41fc64d02de17544f8874389062702062c01f14e219344699053018a0234b0988e6818b55448a08b9b11ce1c1c04089a910ce2682046c9a9134226b42418e52803f2a9c0818a71003e1d0c297808d082e11a443880c506a24ffa062c83f10e214bc0468417018a122c83b83252076298c312829913f6023c5568e97154521c6097852f011a51b402288709173516c49a47438206007c538874311712cce8418a628e8714bc04684170916195c5ea89b523de1d0a45cc045107e21c649a8a6328b62ab241fc52f22fe023241ac52f0e4e19642be859b1da23764b129508818b053c9d0809501425adc0d5401f820629c400f80c5106a2a7c20b848b17aa232c39a89b524ea4b1c4fd8aad107e2a6455187510c9e314a41fc9b5082e3cc40da815328e606fc04c93ab00f20e646398a4e906b2a7c963812e8e9f24dc0f289fc825f27ec0f28934818b0314097841709162f544da8a83149249d46344749a27606ca097d2c7082e122c465907706a22ab439a812e8e872a246348a4e8e6b122c83b945502ae1d0a37ad46d11522a844389683153509d649188db1261031654f865727b64b1c0628274896f1d445514275808a2ab4676897f0bf604bc45a85a70c7e413c4fd40c58cae4f6c96380451dee0314097c64f1d3a27b44378a5c818b011449b8b3314c9007e081801f14e1020e4d981e113f9007e25b801f12925084514401f929250847848ced08d2007c4d88a63155a27ec63e835101562a8c04196e9149e2a6420386e121ba018445a88b90e6a285441a840903ea411413a4083882a2fc200fcf09129226c4556942113f631f455196e915320a64676864f0b024374a5588b3116a1d3c3a4883f102623b464994d126d604bc00f8083056a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b40fd41479a8a02145ea8aa70c9a0d8c452825525a24aec44a95cf02b2520c27b851d24d6051c0fc42698bf622cc44f8aa70c9e09a4558877b1485051e32c897f0b3a051c75741fb920e283c0fd96f715dd09a64a18a0b292a2ae20acc36308d23a64246940f180e43f490a868502b20c2c30b950084ab06fc88b423fa172085c8f5423da3aa31dc028818b048e002c97241fb94222b04a49894683f324fc55a9495140d064e1cd82e682bf0a8c968414784de3dd41368d5c810b03b44d8404781da0dc404280470cb2057c0a3904d0f321cca0a3c0ed008e405c32c819302be0dc404281f9028e2faa0fcc9811a3622fc43589a916a2269a0afc04706e202140af80ed008e064c1b8808503f2329c76b905d1b7107e602381930cb20dc480b80450fb207ec2128f651d61064e023901701da0dc4042829d09120d0c7819391070a453c3dd8ee10ef6269a076c04706e20214076815f9832413205fc491185611c41a280ab017e536403540ed8cb2057c0768bea817f11c414e83450156026425a82e30d5202fc00940ed808e0dc404284911856239c14e869706864e4420a85f9070a02ac0588557008a1eec398818503264e9407687171a29064e0b1941e82bf011c1b88085092230ac4738471053a55b4b23871f0eba41445b7818517b2058c60c83411606064a08aca5911b62a3a023c047020f239c4d84047808e3b8a052c5910229011e0838371010a19640239551014a12341b1951f0fb211d48a0876529be1d74152885b0c9e1c4c995936d07be4e9488786870c2a08f49748f0b042e0e9c09691b129aa014c18e86db064a1bc408b808102be071e31489fa82bf197c45a88bf102621ac0e3842913e502960238371010a041c04c8659014a1f64248847522821d94a6f875d0e264db40c285ab02be0d24212885b08960d9c34388ad0026032c11f415f830a16ac1b8808502be07e437884250de502960238371010a041c1a595c7014a06142d5815f0de2095476c8767176a508c76f409985460324294809900fd0956ae3834b030a16ac0af86f1149e3a841388cfa82bf164408c811b019652ca08bc591225d02fe06592f6814b0dc40428659017e571c05240bf808e169c31f810706e2021432c875d0fb20d2c8c180bf05d61d9c26986f12166057c0a583930d621c1c03295290a5215342a380130196045a0fcd3af1ebe52cc00984d502be52fa0b7c6eb190a1a0439191fa817f099c13493a502dd02963ae87d8808f19640838371010a029460c80472a3e1f6423a81f926ba095415280be84ab0d8c246847522d60a8411e8313179a54043098702817f11d40fc935d06c612341d5961305d20dc49748e911e16085c05f8e7f1c520e9c01287af1db61a54683803f04a22ea41124047820e196405280d906e202140c28e550922095412595c70fb211d40fc827529623b1c02382851d6209ec1418d071cfe3b6400d86910a0a45b40ff4285a9623b1c11982312b8e0d2460c8d07050a1644b3f93cf01920c42142c6e9172e21f213ac371010a0d24750824b030a395406c8e9104ea341c14289c70f4240ba142c371105620c487583db11f238a41c983971cfe3b7c34c801b03fd09d60c28e551d223ac41d6819713a509560838371010a0294b09865904aa1f6451b834b14c23a8445a881311da0bfc45e82710cf60e545e3811884e348a4138425586e202140c28e55183211d43e981f9084a09541428edd04ea0c248568ddb0ae63b1a13aceb11d220eb49668197136d09560c28e5504aa42b49148ec7168e3b6418a85911d9a09d42b48edc862b291c2828d0684ab3ac412a8e91075a2b6a17fc64f15de283c4df888f2b0e2b02142c491172a0c145db40a5820e0dc404286590eba1f641a595c705fe041c1b880850eba19643ec834b2b8e0e5414284cd0a621b7434e855f01020dc404281070696460c1ef84692c261d7424880a52b561dcc9e68813062914c614284cd020e0dc4042875d0cb21f641a595c7072a148218ac9fb09ce2ab2052c119023603240658315014a52e455743958b220bfe3788a4f1d4209c676c82711a0d0a161b880850cb21d743ec8267020e0d2c81091832b8e09a4ad5872f172a4a8c1ca9513149d09d618b811884d312443dd877f1221099e39887832b5507e633d867d2615041e771826906e2021432c82850fb207e41ae82a5030a0c940838aa70cea395413a88fd18c6099a0fcc659050a1f6408391410e261c1c23a94df0eca0dc4042849100ca07e49958ef3274a4db41518687047a4ba4832831c83f3041c1348aa7050a19643ec847529be0bfc12581850eca19d42da83711d4239544f88eb10e0213e426585d31d760e4c0fc8e7e85ff45043268371010a124433a842510b64bdc39e922926fe085c8ea89bd2e0a2be44428a44850b09a4553864d020e19d41b8808508d2571caa782ff095e3a8c14283631a8a14c42d28c1910e116960c1823b18ed14c6ab086b322a90bfe083954f06e20214ae38269154e19d48108285949e26c43268ced0cbe22dc40688b510262ab454482ff1296248a134c371010a1244083863f0b6a19642d3875d0cae1f64ae38285095e29b4a278eb1190a39fc2988ed904d213e426581f91d7514c637886590b3a25fc7578ecf1a0a09cc527428586e20214ae3810723060a14175d0af072e) (ReplayFast.packedGroup 6 0x188448c86290c4e09b4138827b2a9e28ea13dc1470c42246413ac629145509c651b81af2ddd09b608a81470c4224642498244828f04540a3826d232a09b4083826d028e045432c866284db09b49d092c728da298c54f8081155a505c386826f91ea15f442f426d828e0454122c9fb03ce2a4a11fc25d270a435c05e423d952a079c4fe4233951a07bc497422182a606d20d5d5d503de25ca0a7c45721cd051e0a3814f0356508408341ab822a051c514414f828e326c08a4147846608f40d5814f2a0e0284a0e827b0cea007c2ec8a710f46105c23481470bae50cc11f8a89149e2ed479f41ab882e08f4a0e801f0c9a29c4119846914c6119414c89fb0bae293c245824515120d8c13685790442055c0d58ef1217205dc004931484431e8c1108aa3025a51444f1426da95654743a393a7154509a623287a305522a7c479870d26b62c12122c1b90f3a12141f8877b286a1fe43a3875106be0e8c0ab8aa282df1a740b7423d847a0914119426794c622e454f4245a58e298c32789352d1e2a7a11ec12f022908ce08a81af155908861b189b5283a105c23481ab2a82503c0bb9483048906be1b8848b11961f4c20b8cd904864e5c4ec4115835e08f45318115046633b400f8a711a3622fc43582211526021439a81ae846702140d78571038e06bc042857104ce045400f864d14e2197c45f886b046608845494267810a06bc9a18115003e17644f6826705fd08f62b880848467553c0d7c115003e19345388085035e08f40d8865f117e21ac134826d0466120ca1e822114a609ec173426d822a007c32681af047a09a4042826d0916182c4da82c884db0454042801f0c9a06bc11e8269029e541c9638c21106a1bd2134c9f713da5a644fe423d835e045400f864d14e20214137946d2de627cc4f684830652127a119c26d152906be08a801f035e07043268269155906be08a801f0d6a22fc4358a71035e08841378a928447187411141af822a007c35a88bf10d629c4042917f05fa29620a3c417035d045604281150ae227ec0428115028e08cc62382a5081a0bac13a86290ae22ab48418a9f047a22d41504233846609c454486292b4221a444d82a084e30bac13a81470466124c08a86590fb20c447b28a8904ea08cc24986590fb204542d3808505d6055c24087f304e2494454f43118c5202142b8841906922a24ad083ed10c63d9c40988ed2ad64daa175c275046618a40428115028e15c40ab8a6505d610341528c4714be346c45a8813047a4e1c9ad8a5a85d7193c22c86292896295c13391f516ea169c434874724a2226c8ab8a5a84eb021408a934314d245043b284750c82051c0ab827505d5099e52f944b14ae19344aa4147810a0454a5b814684670214119941d152508ce08a8233010a2a4c45489fa8467099c55382330c9a525449a423384ce0c445538629010a051c20c811514ca296449184671a3611a42448347116a204c4768793192e1ea43d5836714b61d1c119431184ce0454553864d05fe318ca48954f12550bfeaa78a5884cf021408a8a69028e099c54942eb8922174c2e888950d4e184c30d85a91a660e9c5ca87cf21ee0f2c3928a1d013222b40658bdc854b0d2420c8363045e322c452935900260324151856684eb0d2420c81570eca450438783a918924394222836706ca082c5ca831f275e3d8a138c7670ebe195c965426784ce09c439342338e0e31245b6820b0d0e08cc39e4271868e055c2d3865704ce42fc38380650761099e20c815708d2099c138827518920e8ca66820b06ce2e54b614275868e12443b3875f172a1a1c18d938f0e0a08c48704271920a1d7c872413fa2a217ea08ac08504e20a9413d8275022a124c32c87d905d604fc7b282fe827f09ec20c8eb5289604fc54442ff861a10a2175c085029e519443188ed05530bc454f42a584ea0214138814f08e6051c20c82a505510b9e5328a5d289651ea154ca8904ea04542498a63196e04fa08ac08504ea0aa4a0e8114855309d40a395c7022b045454a42a586c6503c644427b881a238a13ac08528da09c653189fb04ea5bcc138808504f62a245ea8763050a0a8668d8aa6850b22d440987fd153d09ee24083ed0e2109d61388a93010a1f4ca0e8381028d09c61388a5d14ca193c43789ec84e309c44fb88db13f909c61388aac84d328dc32f90a704d109c62318e3c84df45fc042423d91da0e943a3823c84db2a3cb4c8a5884d32a8c4f189fa847b40f4a6989ec83f31f7c4fa8a5a828f02140fc826914d251b40a3841707be193c11e4269810a051c20b853e83f3051c0fc808528da105c55383df04d244c49538417134509a6326823d95f25bcc32f88bf10d610a413441f9810a051c20b83df154e19340fc823d0cea2be4676865f117e21ac617826994b2450c495423d954e193457c81b10cbe22d445f88ed10d630bc54a8a8f055229620fdc02f27c107e6ab0864f0cbe22fc4358a4515f210a20a3c085092206cc0da903b0286054c0a7814708ea232c1ae815903f607e432b817928ea1e94866928683f70d7432c890703f61d7405d859b177224820fdc16d04d105661b188a504aa4b420a3c085036a053c0a98143207606cc0ac8469028e07ec24881f90cae099c0bc824728e907e60c5823d00a22e920acc085036a053c81d86590fb20d746888eb51d52)) (q (ReplayFast.packedGroup 6 0x167c7de84bf153d13362c58aad07c75024ae5427b8c46193413d41e5828e24d2048ca9903ca188c2c5809113f507960f28147022a24b4493961d126d07961e58a988123079404843cb829e051c3e98808874b0e941d8cda9056a368a1d2cf1b2a5e3df21bfc92703ca27ba178d35f036905be3a481b4828f0dfc1788115029e051c3b6848b02de5084ab88727074a517c478884b06fa2bac9bc8aee874b1c9c08a876d11b24ddc5a1416f86fe11940a7814702de0d4c20d83150ea6517c478884b06da122c258843f12da2a221bec75308ca07dc1fe81eb06fa2a241af841112d905be551837f022a0bc40a78a7d13f6517c47a881911e2226442587530c4e122c1d28a99287e16f49a3813d0c0602041899447295612f452485790a4205bc2af43a5a8be23c43f390612d560ff4527437f85e22ab21b6c3e706c20dfa178c14f022a0db40a3814f022a195c24588cb0fa64f6c3e583df0ee629f454f8aa30eae1e5c46f8813271227ea0a3c3a5028e0bc43268aa685e304543b6852f0e4e18941788aad154e23ac478870d11622264551879d0ea2168c65995c8828f053c0a39421153d0e960a78147022a0db20a3c115028e29f455189fb154e04f4ad48aac828f0c540a789fb2cb22a8c0dc845d029e11bc08a813d11961f4c1ef841b272e4cdc0a38a87149a29bc0fb829918721fea0a3c45d028e4dbc0fb8a428667047c0c542bb843e3bf20a7c14f152509be3868b5883d711740fb83a4829f053c53141c784ca098c6ae414f838e053c137811514fa115c49a41c7829e0e6a0d8c17b207d053e1d881c704de07ac08a83e3099a505c478884b029e0f2c29881b10ea640fc0d696a9150906c61d88115038e0f2c298876d04de133438681b10cb21d4439387d92029053ea0b88f110961c340a7853118da292c1fc8753066607dc15d414fa82e23dc435817502f605e47b2841f2242510c3b6854d14962a14240814e8a9b1d447d3453182a206b2266c3b115590f8e1d881c704de045453f83cb035a05446368a78879709bc1d88115038e07ac0d8865902ea05e4890944307950ec60e39469212607ac040812d282a09bc0d883e315460ec454c43e3a8d2424cb1094a7012a5adc0a094152caa30cca3984eb0a321474ad9966f05065bd21d8c6250b0e12fc1d888b50cba181430185ba8763220c44b860684df06c454f4233a0ae0ea20f5c1b1038e0ec40a881eb07c608cc91e8081155252d41379416893f1934abe4457866e1624adc4233822a07ac1f182330c9a1894556857d2ab508cea9e8a7e83d706c454e83e30362045411981ea87e305441f8923c83d7389449e8a77154207ac535423387c6071c1d881b1022a08ca1f8d65b035908ce0a8893d14ee2a846c9826d2aaa08cc541877303ae48f418f965b224208ec69643e3838e50541d8c1b1153e2a9c1d881b1022a19641e5c76d0e4e2ab43ec8aa30ea233e21d8c1b12d7a071c08a857d28d204b4326865d116a0ec4326865d116a225c9758aa28763225c4419093010251a40968a7920aa1d1c94e870712290ea624094e487471c345b4405f866a017a0d8c1b11525017e1fe805e8363298c0d883a3126a0cdc63195b906290e961f192bc87472a4c0d8839b83de24d2189c759273a458c2e041b1838e51ac35b81b116aa193ca328141025a49640548647022a0e6c5ac8b5306262cd43ac939d11e222641d185c1097a45f42ae85290a4e004c391804f0d3a146c4ee43a3838e1adc0d8874116a50c4e2bc95cb06250e6e0d881c70c9e51ac05486b7022615e41898b592b962d4a0d8c1c70d6e51ac0d884e308a651940a0812d24b202a408a839b20460d9c5568395154629f43ac83f926a50e6e0d881130af22ab41ca88f511362a8c327911a872b0454b5c87a8838f2a4c53181c7050b0e544fd41c793f6071c53181e7050a2f0218fc17310a5071e4fd81c7063e0d9c18a81e70c52193cadf92fe863f298c0f38629022a29f418f886310d2204c44d8665270e4804096808107350c7e0f386290c9e197c0f38115019229f4ad382a1019618a445a831f102643049c38081240a2a245278a9907f24b4c1a484132d9a2a9c2728eac8737193c33085811546481454c41c7838e27ec5318395a92624d21c0c56b14ed071e0e38a9286cb1644b3942e7837e0b9a0e3c1c7048a0d9408a8a7d13f6298c54f87fd1026218c45a96710d6a2a249698aa6838f071c122836713f632ac3278f26838f071c1b28245072a15e41c0811514fa298c4fd8a9908aa132c5b589cd0a322ab41fc875b09ee2a9c32780530d6a4e7c45f848110d62a24ad386e3149d0e560e385fb116a204c1c089fb153219949c3812d010248121c0c5810bf622fc43584f9022a29f453196712b4e2a245278349045e52b4209865b06390d96122836506290d9e4698a7086cb5bcc4fd831f14c10ca624783dc863f22d4409920115450c5608a8a7c8627045459a431182d206f48e142ff89a2174c9be803685fb0a4420f42eb986242fa173c63f0c3e14a469742c98b0a259a152c5231e650a860f3967084f7197493992ea84e31d5c1f392f284db0f9c48941eb8652582a0a3c36107ce4e5208ac115028e18a4311862504da09c413d86752c2626b40f5893084f704540a3826d2de633b432c954f112509c647389970cea2782136c115028e) (q (ReplayFast.packedGroup 6 0x9b68e9935f03a904764c9811d026a04e4513421184ba5baa0f3c4f103a7013c08841c3a8d6041a09dcd931365041e00f81068123090c4d2401f83d6007c09d953514fa07ac00f834502760a6c88983df06de074c0488a890c9e0d8429c8aa2812307ac00f813b2a6a0244ac783b508d60a741a2945d26c2444c1ef836f03a65a84051809715120d84556826d23562a9c09696b7035904ee0f5801f053a0d140e9813b03ce29d422e81c3152a124405f864f085a30aca8e89d720460a8454790a92911079e09d81eb003e0d140e981e708b20d94108831308e202fc15083812b42218c8408aac87032a145458c6d150508460e981e7027607ac00f829d068a2dcc108855f0702568c5394365827607ac00f829d068a02440e981c309220d941c4845d02ae30ac81189d7215206b21c4c1e714fe29cc5b595a122460e021b2c1d303ce07ac1a28629145a4b4c1508a7b14fe346c45a881311da2854332903d23ca2dc2150c3450711070e09d81eb003e157c53e413b9526074c314865903ce0fe465e84850fb2070c09d8aa52cca2a1209dc4850cb21f640e1809103a6070409d8365054112160e981eb003e0a741a28b7304220a860f38a8905422f0210fd2d3083d007e10f81eb003e0d44245907714f90c4e53f96c914f1007e10f8313152629c4242801f14f912160e986291a3622d445f881310d615a453e421f83d6159c1a8846b091612c41ef90bb28ba0dbc0e98629043e29c21dac3510156586a10fcaad149e2a248318753043e0d8424288eb27c6214409693e70769159e54981d3062629c465e862907f2120c96e923f0102218c43488131136536c0968aa3012248145e04539a23621ec92a449f8906127a14dc5790afa046c0558a9e84d3117c31481e7093d091620f81b4847b1eec2f9409181222a62081c7bb2b1102460f58091068a040ca2e953504d229f2081c1eb0122074c32c823d02061f6414d81c114fa09145448a93155a1204327872c853728b437890611962413453e423d83a6040c14d961d08be18a40e0823d152a2a2c1fc9622853719643ec81c383a60704896813b848a070c556410383d6024410885668123040c0f5848b06a241dc53e8a7103a6117c0f5835108d6122c25883df28ba0dbc0dc80910a720d842428aad0f3a1d4c83188e1235623ac47887770ef204ec42b884b0fce0a6ca13879b028e442434886788a7358745a6410383a60c4c29c810314e21ad445f886b116a204c549856983d6074c31493870cca5b14040812d2532293a2b3c31303a6159c45f886b183d159e0e9862921b914e61898a9314fa16042fd88bf10d632ac91f43e38c9a556a150d12305410e262068c8c865b1154196940683a707ac32c83e306a211ac1c489fb2842029c35c81d322d2044408d81410b2e122c85d93c72312013c7d7908d26d23694170438983d60e241f1ca9313f607ac053847703a604b4464862127661ae41898a7d2aa62ab2189c24503d6029c23b81d3025a431435c93b30626196453e8aad15462a7c3ac87d90eda07dc1f185391b91157e1a2849108ba30ac5ec90230e0e1c6c981806520950c4e0f5901d04890b9e1738d2e83ef18b4189405f83ee017a0acc40d02b115761ff96aa8aaf11a46a2454d8c5a4162298c62d27e10e5623b839486a7001c1a94327801a0c9a266c753118d0aee29b82ba825f04bc55543a988aa0ea225ac0cb107d119633f92a288bb028c25a444b888650b21b7c46b257d0246155809081db0634076424386e2090a094c12906dd0ff60c688e6879f112c5df422d862e08b21e5c643204d0e560dd83ce86fb06f49b9436d8daa55921a9c00b251d0c9e0088da685eb11549a942bb803a0bd214cc1a921a10a1664a8ae483d7024453141c39b262a9a0bfcd951e2d053e3a9817e8123053c04888a9050a070c0a78091115227ec0f582bb155a1f4c9c1836c83d7053c04888a913f618a408a8a7d03862a640f593830fa609a6b0e8aac83d72a6453e88a9149e07ac83086f106a607dc1fe8a711d022ab47598299064e0e54134436d891611bc32087d306fa4e4c9a494492bd21edc81c921321d21f221a9c6f1091611bc32087d327264d24a128ee718d63a1c8309611148d0aee8418b6b153d070e0a780911152070c09741cda056004a0e1c31508ba053c04888a903864e0c1a9841b0fa633b44fd8aad0ea621b447888f5109620641b68a8925a62a9c326955b0af2046c0408efb03990ae67d2900683870c5422e814f012222a44fd8a4f0c5207dc0f58a71064e0f2c1fe82bb155a1d4c43688f111e6212c41d838303860ae215dca71149e122c23787d326922a2463582ba83d7293c0fb845d06965174556875310da0ff4478884b03d60e0c544812d082206d21e5c091022a580a1cac843119a50c48e9933a86fb537c265859104cf27340f2c6eb0a41051e1fe94848123298c551814f079611b43118147022a0244232839511e2212c53e8935099a2a9c1be8a4f083641e4aa38a7103ca099a266c64d2b52572c09685892526191c54f409181222ab20f2d259214a0274a3940918122051c0a781150cb20f2cac181e48797051c08a8a7d025e32f44fd41e5a12619243e994492832526c2ac85552cda1482048ca99022a0f2c3b681e50b16053c04881470cb229f43ab84cd025a4a4ca8386472666) (ReplayFast.packedGroup 6 0x71c0d58c2708aa052409694df291e02a41ff818d008e176432681db09220264839801303c215e44ee84cb022e029430a8325069210a44428427190a21842fe851b113e178493780531a26072c52141e188f60ff43f185fb09022a2445b84a30395076e32683fd01520ffc0238367229a10a444289dd14e2218443185ff0bfa180408b8483113e17845318a89091e4c7c1af82228357115409683ff07fa41a42e587470af21f8c0d585fa83a304ec0ed81e10c9e0ffc3f489f702721d5c0e841e1808e07840238a2b03b7068c041813b07fa0ffc23d954d025a071c551875703a2180c573889d10d61fb4ab141d18c461154ada939f035722d421888492651068e041813b038e068c4fd8c632aed068e22a804707fe0ff423d901d212651a404e812d03a2430ca6f8c630fc645340d585fb08fe10c42408325151222d445b823b26ba2124406932903461d1c0b692b907ba2e5460141d1808e06341fe901d08f61154322837126223b0c8b38c630fc645340d58481064a2a2457c8f35045e4cf20e5d35d0476072a09dc2430275072e83a918f065104ee09d81c7039640740e881eb138a0cdc65395b883a304ec0e5901d04e9072e0e381cb03d623f44d084571355072e0e581db154e19340e383f908aa020c09d8761126a26c454f829b0c4a531c9cf83392da612045278a8908260ed20e5c1db154e19340e383f908aa5af468d939f116610d421b8a9f1546168c2ed413b8276072c0ed8aa7126a27ec35a96a3153d072e09d83f9010607440e5804503d6262c0f586291e0e26820e5c083027607441fc8455154e09a44fd86291e0e1ad445a88bf102621ac0e5842901020c9415084792cbd09a64fd8cab04d107460e8901704eb07ac47e41d1a9c20fe422a849f1a3622d445f88fd121e2494409886b03d6072c2148479053a1c7c040832505c504ee09d96db03a1076e4a4804503d504ee023813b008e076c51581e1997a2d4a0edc04704ea011c55381d11a3622d440989a90106011c32c81eb0e3e1614515845f29b6072c096808125e20bac2a28ecc83a3011c4bc413b808a07ac4d44083810604ec0f681c7808e2a4a0d7d0f509965ad486141ab929a453209dc0470a7d020e4d8801f071201145568aa7010604ec80e83e3008e06aa09dc047003e3d52041c01f03c20e22023c1af008e041c0e880bf14fa020c0e88047020e55b4a1081c6810706bc023810703a202ac0ed834b29b211ac245829d08a20d7c16e81f505c61c1cab69421003e0bec164845f0276020c70b875307ce1eb2164c99d13220f9c23082c88277011c00f810728420744ab6813a85931d4c3d641db89160bb439890a083a3011c0d7834b28ba0c5402381072842007c5148047020e508400f813b038f07440e3413b8276279c4f4899b24b658744f296e913bd074690189fa838f011c2168106808f076c0d783430916011ca2e81d0808f0a741a186590d2e54d420a8047199227641c281bb203a530c8a78ba122a2166c78b8f73255a071a0e8c1db008a2a9c0e882c905ee0dfc80e83fd134a29fc53b88a90a6629e217bc2f703a20b240ed8659203a1f7217bc1af03a2076c1648045154e193479e8661116a0bdc1a1846b2102287a17bc1d114fd076e18a81d183a206bc32c81db0fa64e440f589d92832424c2aa8c631ff1076e0e885f703b50a860f589a083b707440d781db136207acabc8045154e4544327893d0542431432e88b5116e2a2447687e704e2434a150d55b0e9d076e0e88659072a407409741d186e207441fe82a1126a0bdc55641d1835e122c0ed81d10fa60e241a1829d060a46a20e8c365202e0fcc0ed813b035e26ec14e834308da06ec1b8848b0cb245a4b4e90b52afe4d849e28129229e4cb48a8859b0f823b5430f81d11c4e0de478b8219079e459c89b436587e607ac4a48365154d0fce0ed901d07110d960f5813a83b70dc432c81db0fa6219c150c7d308de06bc26382a103d6232c626842283b706bc1f982fb085611ac80b83430c9a0d940ed8661116a42044d9442b92160fce0f581e183c2405a1dad2b7070308bc67e42ed853a0d0c235909b29b233fa165c29d0686387a0f0cd93155906be0f081af0393007c1f941af83c207243e9848b089611bc1da81af28ba0dfc4778859283251a4849835705964c3417641e1839207840c683fd076a0e040e487d313b2318ca338ff8876b59ec0e443818da628a20f0c9b1039207ac9de89fb039207841fe93db0c961fa20f0c1e10487007c4d841e1838207840e487d30cb2034c8a8859b1c22589449a41e183921f4c32c84c703d6456c1c041c9839206341218a7d03c207241fe842b076907860e481e1236a07241fe83b5085b50848778a3a87c7189c1f143b5876a07240c683f3848629f21dac1c9155a063464d893505ef517c47a889b2c1d07264d88389039222a480e801f008a2a9c55683b515462a7c14d8532839329c400f8659025e27ec1c48aad003e0114553864d0c4e0ed423396250b0a198445988b5102623b427381c926d640f4040812d0e0e1d1c6c98a7d2a822c4c54482f7149d0ed600f8934872b07ac64d438983d626c21c0c3f32d01076e6c981da86cb0bec47d924113390c4e36683d8860b465c1ca42a18916112c237864509761ed438c871328921dbc88190ff060a517214dc589153d)))) (q (q (ReplayFast.packedGroup 6 0xfe4544848106c205241db427196b22a24a008b6284ab0954563423d82a2169c4ae83cb0a2217ba0d7c1bb00be2a9c02380830c7a477c04286530cde02e40d7817b0eda09c42488bc5053606d420f94630f760abc164823d0e4e39047fe93cb1e310b2676f8d6d01c63862157c76d0e4e2614150d50920090a6e31e805f154e477c02381bb029a073c88a892884e306ec02f8aa7008e020c31e91df0ca602e40d7817b02f20d6413881a9083e12849348291087a483c3e74271852e50cc0e5cd13149d06be421802d0a3a44542f3952881730214041805f154e194c31e866f0282477c02381ad036605340a880b9269a10f422081af083e09dc0e59463002607bc30c807e835f1e1c0d7948d12bd02e602f8aa7010606b40a8814d010a194c0a080470376073c05c807504e23a4c13dc49104ef25341ac94ed04eb1db439389852a123e32138c1bb010a020c31e81ad02a21db40d980470826123c1e0826d06ba0c64134c94d194a07b47c042558e8e22ec3c89000848716648ef4085810a020a11ec78d1c3635bc0718ee083f72a241198966815f054413b944312ba07ec04ed259035a4a4404e96b68133191c05780130132076211cc7bf0f0e4fb2111cf7f04463fbc2848fc08447143469141dba90e02e403a8e92808f041c8b4805f154e11dc0ed829d091241e4023939125664f1404d96b7059607be32b823c83b7041c8b4901d00be2a9c041863d23be1b040bc93bf03b616620f6c1ed15e21d4c56841ed8ea21d5c56a41db80be2a9c0bc800f001a30cc275947301a6076a0a0c14102ea06b20f5c10101d238320f0c0fb01d233920edd27700ad074621d89ba820f041c14e808300be2a9c329863d0d8240748ef847700be2a9c0bc800f037612440d78e92839705e4007800d186613aca398787107e107a0e4cf8101f635b2083c0830c7a017c55386c102f2003c00693b7203a477c08381af0b32034ca3996f5083e09fca7641c7838612a45a241c38eae1d4c55241178eda471c26781171bed06be3c38c330b31041e041805f154e18f40d78477094204b4360800f001a477c9db901d03ae166461994730f0e0f7c0e195a512ce11544c281c710c6126c0e489830a62041c4ab41c9866225820e3c84907c225ba0e1c96312f625d4298896a835f017c55380830d8211dc31e93b7203a075c80d91df0ca656c41c6800d00be2a9c0dd85990a5a30cc275836d0a3a599c8b041ab88aa08ca02fc05f034751bc041405f80be29f20b5c77b1511051e53f8a55170e29da09fc963166e2cc45c38afe822b49ac6898adc814b11049a6405f80be0246a2b808280bf017c04890c502d62a4c1fc8753126a04ec5448481028e298a048c083010a017c556811501220fe43a9813f034602945448b1902b312040a3413f9eb62a2208ac08300be02145568a8f08c2288c47887e704e22a0202fc93502d62a4c02f90c5027e0fe45318115153d017e549816b126a020c042876d0caa02441fc87530346298c08a8a9f218e2a6402f8159149d068e3a983f90c7a06ec23b901d00d612841af812d2b524f043188a9a82d7020c0428aac82b3104c7d3414788c2126c0a393f4829321541d441478c020aba08ac3370e1a022c71b941680bf017c0a3883711c90246041946f012229f2083d39d11e2212c3ac83e111ee21ac1968461100a0e0c19281f5128a51f44b74091820e0454862893509260d64b6996250121041e041863d022a041c5518cab07f2124cad48805025a5b744a6413fa886054418f80af02ee06b208bcde101f6339208ac08328ae2a4a083caad01060dc4042c7d1010903ae0758ee08123034c6f84085a126505442c94190d4a19240dd865527ae526c992876f02d644d4af9959a8107007c5554047868655fa022d6d10be5007e0428083008e1964022801f0cc6041a022c0850106045423880470cb201144999195022e2a9c80e946d07362a545478a8d22a214ca041c091003e020c09f81ed134904fe041804714e90246041804714ea07bc4934085808e02440a48115092230ac042801f027e056454481a3126a583c55641a388e222d40d788ed0406318465c870726d504fe0a48115010a02442488c2b02b2011c00f901703462a240d7813f203a06aa0d7c8bf10d62a4c49a8577149d06aeb23874283470a74238849104060d0482d81a31972453c11c8bb6834711c41018801188632e20acc471081a09540ac8363257622948bd40ed92d22cfca818a208123020c0e48083012203b453e4091810629c40e38483012207ac80b864d034624d4b6981ab053640747d689fa835707ac80b91271559068e041809103d6405c3268a71038e120c0d1901d126a5b4c79389fa834705240418091038e29c449a96d3053617ec45f886b2ade10a422c89fb07da0e7c5444149810629f209dc33714c5045e0eb9194813311049234083810602640238117003e1a3208bc04701323d54041c0830132070c023919508f6192425081510736020c23d8649013212840969093008e465454781eb008a02cc5538a8d0afa09ea052c983066e2c6204cc13b013243bc4fd40998346020c09d83fd03a20ffc023847b2a9a523ca6f812d0292071c22a81ab014a045c8a68367013241cc0f08012822f02a42bc89dd022e14a40d78aa6814b0dc4041813b0346074423d83fd2a9a) (q (ReplayFast.packedGroup 6 0x814170822f04d109de0528341256e08bc13b8295840a09ee13482e084ef3ce495b8599145a032c2cb80a50682090c23b846b053a416c117902304ee0a4414a820721da09ec6968299024e0a6c94f876c8537243495b427ba76246fc13d8165024653e213dd2c3172909de1a092b704e31b1c90386e8823b029495b8341023a481c0ed82e105120e0208ec341045e0a441388f39256e02941a0824308d611dc14e905b29b209dca568a99040e081414d859b045e459c0b0811d265e466c288827b0b4e4a1459e94ea823b276c14d859b13621bfc117827b0ca614740c785e70c3e18dc334876d130a047214dc595112509de79c92b7068208bc27c929b052243b49354271814a4adc1a0824308ee11ac79c8277040e081414d84f904e24a6c8768c8e8537046ca5688ff120608bc13d91e1177909ee397878522ce4eec6964277814a4adc1a0824308ee11ac117828f082609d610e89b084e315ec54f421d93f605f60ef8a92823b15bc72640ed9dce3b5c765850101d903e66c68e231c42389c07c8e2a81db3a1c7738da11d522aec74d40a78eda1d12052c0a5091a11dc14e81bb21fe029c1a092b71e722e548c682072c121a7411a40a59e7201cc95b86ff068208bc138846b08e20b54148828d2a0a104c4d880ed0196042c05193f9014a1b9c06584430e5e2e543c28d2d0b6205f43b694990b8e19543e0811c814b10fc37486a1043a5b44052421da536110c10e87d90f761f0469694d5024e187c31b8275153233ac0cd952484eb549c4ca8e28843b19cc08ec8931dc503b61558f39256e09c4235847105b60b541a0822f05220a3408e841313620f7c36e8453010208740768d7314f903b60ef824b055603b440b88151026221c40687e710c612742188b65168a2624319855d026a472c62f85230afe235c2a0421d9476287c3a98a330c624dec627411d9456020c8c9802b005e104c22186ff045e09d41d586550e5e2e543c2811d0c6e457a08ec11d238e1db410e8e311c9233cc7178e4b0d2608ae361822a84eb464c015802f082626c4373929b0b322cd409a8ceb169d03b60ef925701d909c61a092b71e7208bc14e827101964592138d5d32512464c86c820504d34a0434e829084870a7497e9070847b18f448c805684670d3c08d421d82ca471c3b68e3a808b1e1c02241fb8f0631120fbc653218d078608d8113069201c20edc69d2501022e22c9271195d021e04389ff01162822043c08701122ada0e1c491267d06be21e92ce829307840e74147803e2bd209fd34b09e2045ea0181ac81734fa455640af954e02bc04c8aac815f29f404189fb20c623c444c927b11d6222c31a8aa30c6e19548dc85930b2a2a7c54c85752aaa1cac3b9877b0f9e123c544409d8b2a46e204cc01f27d22aaa042c7bb12e2570202bc05f154e02640578085038e0214041805f154e015c09f80d3013a02e404c80af0eda3b7c0e4805f154e3b7c248811706060a6c6df80ef1ad904fe02f8aa7010602640d740b980be2a9c041805701320214329863d015e1db48ef8047130a02e4b26809d01a604b4248813f25f2256c8ec952d1ad904fe4c2876d130635b47ff850b131207dc4b3411782f65c3c3c3964481731c9c15040998106015c023937f00be2a9c32990c7234e41fc096863d1786114c04291df047a1db439381bb013205240bc817b03524384a9485e905722364a84811704e102660418057008e4dfc02f8aa70ca6431c8d3907f010a18f48ef823d0eda06ec04c80b902f206a4870836b04a902e60418057008e4dfc02f8aa70ca6431c8d3907f025a18f45e18453087e02148ef823d01a6029405c8117822e070c0a34117828e04ec1198a888173020c83f812d010a1db40238727027e471c1388dc51af203bc77540a589225c3c3c38c288133020c023805f154e194c86380850c7a477c11e82ae80af017c5538083017249640a0809902f206cc0428653218e02bc31e91df008e045c37881b105060a2c02b94ed0eda194c31e866f130a3e044a6896f014a39bc7ab83b32019045e02f8aa7010602e492c8141013205e40d980850ca6431c057876d013a04b4b268047022e107c0ed81c705910296248863d03761eec9158323222a02920edc76d130a25e43d981db064a07ea0edcf81129a08c414888430439045e02f8aa7010602e492c8141013205e40d980850ca6431c057876d0c7a011c2478787036217d41ae81db219e48da05cc08300be2a9c31e91df0b32020c31e805f154e477c32980b9010a011c11e876d029205ec08b910b0352107c250828b087a110418c894d04ea071c0e7cd3d1bee038c753411780be2a9c05c814902f605e404186530c7a477c042823d0a2a011c39381b5029a5adc0e7934d087a110403f852b24725704373835d213a24ec13a8cc3022e037465483f911b1073e0dd81cf222a01d413d89288293020c31e805f154e477c28a8085008e194c3378727036617c42fa86190b5a1eec3df87870292107c9a695d90dc908766b68fff0a163f1a0edc26d12ca09a205cc0830172017c55381af8c7a090a0a4c05f154e194c02381ad029a06ec0e781da81730214041805f154e194c31e866f23be011c39380b902f608f43b681af20fe4d3413b812d029a06a421e84412d6e1bcc15780dd11b209543b987bb0646528410e832504e2) (ReplayFast.packedGroup 6 0x2a8c4fd811d03be32bc09b808d23fa20542478a7d113227242a68aac85332a8c04180d90382025412c8a7d0eae4f2432a93e927fa1db43938295809a401212cd46f13610256041818d0bb2124c04a8a89030a02341f5877b13f6096433a8a7d084239945da93e9155a46fc3a98e6284b31dec1f58aa324c202e204ac93513f610149e4863d091e58d412c84e309424d340968081012a298c556804d153e18c464c941714e223c44798e371132221c186854d1546430c291854312a109662479635080a11cc53e825908e629f4229848f2c6a4f242498a63155a1d4c14a812d28ca41fc154804d010223c44798e3710961f9c41d832506ce0c34156879b045e0afc36e940a852b123cb1a93c9052a5194393804d1c850a562398a7d091e58d4556875308824f24249828f05520bd41b3932106190a3e32a93fc84b32a8cabd8aac84af29f409c8a3482cf169c2d78166846b01040314191aa5634da0a3cd371ee214147bd412fa552550a095d119114656ea08ec1df08b23c0207cd3d5048d03b65b18b1a81ab118c41e82bc816b03746858d9b01b63772058cafd0e1a2c9a026c79f153d007e50c8881146500660df81bd01aa019405880ed108e004c0268019105a536405a801f0fa6542200fc489089e0c6cae3801e816b110c626401fa9b20194383861d0c222e2c2b188d10fc9006600f80d5016203b442381bd037606fc00980b500ca1c1c227844305be080c0b095d3009a013c01c80650e0e113c22182df04960ba42499113051200642a880f9181e2df460b8c0d182a03fc19f40f9888606ec583915a803314bc03287070c3a06ec308855b0032456c93588c080332f5c5be8c0d1826305461b8c1b00321b1484b40ed8162035400f81bd0886408c065800524ba00ac6f780cf136102c606a801f037a110c0dd84890162036481180cb002a0014258802b005e042c4d880cf01da37bc20483c50256280c308861b0b9d03b60328b7917ca081c5f040cf96f62f5c5be819117dd02c606a8443091212c406a80650e0e007c2278443019e1ef4a6c82df2322031c025804d009e02c41c9811d01f203b45be411d83762dec8cf40f988862c1a058d4d901620194383844f08860b7c0de81bb0c360ba490d91e50432058409595590d1203e4501898c81f32f6c5f48b7917da1aea067c1bf019e007c06a80650e0e113c0dd8489009a02d418d8b8d01da224441680650e0e187430895091716158c4688879128903b60dd915b028e303c12b8c0c81ab0c3c0768309068e0d0c06a8489061e499c07c9119028d03e6221844d052a45c44208c2481ab0c3c184834b089a06fc24480d501da41941e940ed895e250206ac347003e108c00f834706120d0c06a81bd1bde03b44cf80f918ea2e1207cc1a1032a2fda076cc1116fa30344c78bee81ab108c147401f803e035420b841b01f204741a583090de2051c84a8a99009e03b2095cc3d025e001c063411d81aa106c208801f089e122408e831b17a6013485694b90d9a00140179222823b110c032870701f2035420d8411082e007c22781f325362a6437882350dda316c8f294bd05be30b4159811c81f3110ca098b0681db4bd48f286ec81ab110c24484b1061e4464221944501aa007c2ce40d5a12a013400386170c22122406a80ed06860a54336814681db110c25840d5888641e200fc4430912035425880d5037a0f7c20b84110836096481180cb000a031c040802b005e042c00f8c3d0aa6091a00fd499037618448ef94a3025603b400f909901f1096620d841701aa019438381bd037e113c22181bb108e004c026804f025e096416f91c1105a24e45d68b11173d096620d84171f5d04be61e921710f22e3c5c08259170503560de81bf09f206340dd82e906960c241a38343108e004c8e080390096013c0d98417095e084c06a8d8b025d03565cc8c1516fa30343629331045245bc06a429596fe4b6c612428f96fe4d3c61241838ea2060a13dd355054e004a105c20b2cf909c62388451155e57ec051827084ef11c46404271887e320a134c45b27d5081e2848206803f007c56c4235803e27e2103c01f0b1907c600f81f08307007c58f412b803e2b4a08ec01f157903e600f8aec81db007c50640a788260d0405283b5285222aa052c22f068208d4148834101da08d4a5680f91e724adc053822f014a0a54121811d08d610fca6c829d05ae081c67e812b1a5a1e045ca412b8dfe12341e481830256408c2cd86531dc619a48958b948307012c4ac818322ce16543ec804b0306459c06c8ee71c5a34447548eed17f63b2a11ad2b7045e0d04052823481f34adc1178341014a03e411ad20703b60b841448cfc81f33ce495b8341014a090c11780ed052a029c27c811d08ee11ac14e905b05d252b40b091670b2a09ec3ec82d71dce344474d8eed0d161aea053c0f9082608bc95b8341014a090c235829d20b63ce413d8207023610fc3978b9522ce1e14696804b030656348f080a681f308bc05292b7068203e49038cfc81f308bc1a092b7051e081c67e40ed8682029495b8271014a4adc1a08243023a09dc1348f39253611dc235829d20b608bc174829b05ae08d490c80ed051e104c3dd87c10fb234b43b88299132a03e214dc341014a0b8487692b7023a09dc79c811b2536340c29d8bb912f909a695b80a50682))) (q (ReplayFast.packedGroup 6 0x13e42848d0d17f21bbc684409380463b741a783450af22ba45fc91590125018601180611dba141c1a7818115d215e436e834517f24f5c0f29281153e55d429b82cf1a1609ac74141e5869e02ac14d8035006e0d3c1a892e122960b1416882eb049d060636e85790125048601b834f06a20b0c16791d518160baa030c023006a3b042bc80610dba024e01a852080c300d41a78345012634040308ae8812714346804023806a008c75d4061982609ac139825f1cfa3aac13b8e8c804700d41a7834500c22fe409093d7012613e401191591d9d024e1a28bf9069e024c3778ece8127008c2858d0480470d145fc834f055603640c08d970536008c74781e504fa21cc43b87ff0fee024c0018d0504be019a0f2c52f250214ea0c0c2ab01b20b3c0848d051e2e37641358754824301842ca834517f20d3c090818103c909de16082cd07824f7a0f2c595153106062858d0682431bbc76c4061869e0364769810f021a164c2ca8d0d1b3a377c030850b0de23b92030c03b05562a5c29e8ee905a23a145d1825104d63a541b98ee4806b19549fe80350ee24cbc030803727920594238826122ee04841d0834522e6004406b834f0cda18441a882eb0586044a0b0c60d25b101861a88035054206241a2834f006e06046c8828f084a4cbc0b0806102262d6c6734181884e06220bec2c105d5058605580a3059e339c030c471194100d62c9859521da043c15093c9006e0d3c1a88035017200cc3f093630b8a137431b867d0d42018433382f505ca110c238861f02c2004429640619dc64c4c54c81e500c100d62c9859521da043c15093c9006e0d3c1a28351006a44a426d84dd0c6e19ec35086ab18120604337942f0c2606140be85d121622c2c23882f70741060626e86ab17f2136c31b912921da199c0c0827729d6061213bc18904ee411a0c0c5c520820bd4aed4035800e00cc78591e903120f240c08035084d06060c0928485d71094b068426857b0fd48e889ca854300dc4d8429f891e2e7214dc839022509de21e8446843f18ec3dc41e5a6ae4c4a0becc57262505c60b8817c839731f45ac418f93d628fc9d48a4a82fb05f451541719362077c4fd40b9831e507a01bc3511526020c9e48171017200dc10f40b988e2020c05c85950ce600dc1a783450ca6477c79893fd0c1a184431d81cb02f24fe40898b5b231209dc0da81e508a22c2c95890f3242614642f687ce83cb11c43df85ef09d20794172819f299109de0d482770bde13a414d8445053e0796997820f03c90a7e23882e5033e0e9a14dc471175e1f3c1728bf9250109de3df85ed175e147c13b92208397477c308860d1e62194c2388673035a419c2f882bf02a613ac3df96b082e302e4041859527920d3c1a88171083e0bac057817b0f0e0afa0b8c083017216549e48037068a06d40d9811f280605a49fc9470817300dc1a7834506a2020c14d8a9f01722d3c5a98ae5097e1bc48a98fc12646136c3f084d91202001cb7581b50cf60f140b840b9806e0a8405c8083279200dc1a7865327fa2a7c01a8aa3039628c450784bf0de21b847e041cb949e4fa45568403054902e601b8aa3069e0d141928351006e020c9e4829f142e0af46558a7d03960f7c40280b8839706d40d9811f02d200c40e542bd869e1bc214fc0af0ca64ff43788a9924d6136c3f096eb061a06d214dc593015633bc15e811316b6137a10fcaa305362a9a01bc03702ae05441a8821f048302bc549421f806e09040ab834f06a2087a120c03702ae020c31b815102aa0d3c1a2832503660bac05791e10b4e4bb4b5b817902f6164c2ca829f04821bc44038d1305f62ba413086f102ae49ac27993e923e10bee9b282e508f22a7c53e8af7195658fa175c351152500de1768037041b0274041403785da0bac041820d27d200da106c59306a500de0da82ed05d60d3c01b8ac505f500de1a7835105da0bac0038083036a06b437880371532028cb3a820d04ba10341e280af22a636ec48091af1c81083637886530b4e05ec20f847105ea0b94958925f09e62b0c5c6403781060bb417580a3000e0024b3a834f068a0d4406b81130b26083401b82fba3ca32d42e7873b27c900de0d681b5006e0bec2e8830d210a0c12186c17b083d0c1612e80af078a338c57242fb8b4e170c12e86f105ef0f245dd420d800e06b40da800b08e20834206818b0ca6169c17a82e51832497a17ac44f1b010bb631b808285d7020c32a93fd16be0d3c3b886f1021e4ff40d686190c36169c9a582ed08e20baa176c1ad024e1dc4087810d0c325bfc0098177036a0d3c1a8841e85d706d456282eb05ca34cc2e382d685d744a416bd26b15310b5626f84db206a57f2165c0af238d0b263079278857f4b9c8ef42bd8c72462c9fe42af8c1a0ab68dc808285530a7c04b807f0a565b8a153c5df0ce1060631b8655250613ccb8786810f060df40c0964a854b2a64551863508b2020c511875111e216e43f387730f36418420c8655054a078c49a93fd153e3cb498342a58ea251ec5ba8cab19122a22030c0611aed0a8614c8aa6812b036404a89b101060a6431b89fb282a1adca02867528862ab48dc8a9f14c629f4040857905490a6614c8083023a2a8c14dc29b15123d6c05c429b93f611642ec80af091e10344e48aad144623c444c8efb0a99047604182991362) (q (ReplayFast.packedGroup 6 0x3c407a80fb0de24dd466844c181b2020c0e484c1064a034c8b3937f091241dcb29816884cb020c06c8325177233442c780d326fe1224a749077064a4f1439382132a16331413282728983072419580f1020203d407480fb01060c9406c84c11982130e66e858f274602ea260c0e901f612a6378937519c107260788083064a0364454844d28de1f5c0e3876d03910cae254808281e30c94041909101e2020c19293a3065512ee8368ede896353ac744911c886b459c0b440f1864a020c9d180832ca610d41928083091253a483b876d096203641928d0f1d4e03c461f918d1b3d10d621a832501061224a74907701b212ec25f876d1a1e3a9c078922f1b3d12feb2980828977020c244965309630c9404194e920ee071a21ac32501061224a749077115210d202fc05f154d12a6192909089473efc7ee83e31ac9127e141849e890701dc241449f8512383a24ecd5709f6358a19ac02f0aa2464a197c39902d10cae1958afd066a2b22195c32b065e2afa1e7c3cf0105126e54981e313f512662f285eb0d9613cc007800d09061f6c4d8848588321bc2241c5490a5911e65ad84dc88df1afc02186f7105620cc3a692c888db0b242ad44658b1e020a231c1f701051186329904888bf410c50c40d5953e2a8c4fd804d26b6035222ed3850225116e9d6808288af39847cc85dd1f51114e53384f2838b11640e2444d8c7a017c9c58aa681ab04dc06a444b88d64d22223c7270eda09cc0f69004888b4dd476c4437a5ce4e2a11bc0bb046d10d60e3969088631954041442d9db23b1c1f08eba87ff0ffc498442b8c6e2d7a171c47105c50b9630782e48807408c9054401851e020a1ffc1e3151d0d7e011835e80cf13e4033400189f200021fec50f15310fee2858a9880b3016454c43f78b062a621fac57b15310fce2848a9887df141c54c43ed89822a621f5c50515310fa62818a9887cf140454c43e389fe2a621f0c4fd15310f7636f8a98845b0d041164345a1be0d12045c1df0115011632b804487a70d2c5f141818ca60602097d333025d081e00e8206870306341fd4233814608ca12fc18d0701010e021825e879f036411e43cb8d0a11921e0c34b1a550efe2f4873e83f7195c0fd43bb9392020a1dcc34b29950ede05192ec845b124411643b588020fdc1f58acc857b0fd415e89b88753058487843a18d4251fa0c8c00f2835051e54c8191221a051a0b1cb5b06a2058a1add1f30b4e54821aac35500460d6a1cfca7d0aca2c22173c5a714ce47cc0ba82e6873716540b0961923ba053427093c2872b0a74235848908a10e4e6aa81a11f310e3e367861e831f194c0c740dd8e4e09cc04380dd1b35017602e8a98846f1c9c11b804d1b350e268cd91de870718e404140e19bda038466d8d84870306ec4ed914486ff06d40c489b086fb2a642f7908924d50db67ea836c86e7048c09382f686db2a6437484ef24d50bde0d682f686d7186c30c922b0bce0f721b2d5af0a5a01ec088435fa7f20eea1a9d49b09e5024e049822286a3004400780d68447088c2908a98869f2a643788222869718ec0414345a4de498c18c433f89ca2a62073c4e10152046a070c0e701c2332a19bc4bf15310cc64578082865b50bc04143298faa020a18ac5a724bd022e202808a861b102caee4305a01e400c3c69010846f07e411b892e85f713c4006800f2bc50bde05c89b085d70fbc59742e58c2a19ba083d3c928de041a168c65302c25292166c1f300fd0aa626e950d09b509265dc893483d70aa432b910b078a014412481fb220e00d42f6910f03e604642618934839f07ac0e742c392d625d44bd891723ee258a01ac0350a3e2a62124c249216e1e9c01a8a98855349bc885851f1532442c01a42a5977212bc6d742a182d206b214dcf2917260ee2138c469077d09ae0f488dc83fb013c9688dc682df16540b740bf817e157c248845d1856408cacf872f03fa27ec2af8aad017e2a7c04193ad017e11c42af80230922117461590232b3e090c040829d06320aa413880510462293c1358a9315120fa42408c1d03be04644d88595035a055c1524271abe209c213ec07d08a101862488b951a8d00d6a1b803500c2355213bc29724960a3209eca41027a27aa0b7c0cf02de0462139ca9f157e1c3457b426b891a4f42127c24f2c81097e35f926c84af1a6c0ff424f96c200cca75413594fa04d412b420f9b6e3f8429e8fb0831f49f43374181a50a04949da40f79dbe36fc07b8ff482fb11c4170838f05b905c620593fa8243008c83d40cf8b2a046a049c6eb139a1bc2030c5011acd00d6286891e8047020c1a780230de2195471a8351068a4f24150821d064a00d437886551c6a101c549803793f632ac22c849910c6204c6578aa2806b2b94202818e8047008c3958351069e4f241508035043a024c32a80370a42088c5744037806e0d3c1a2835100c20484a1d8113091e31fc3e7409386a20d141a7803727920a8401a8023043a1cac2ca86f10126231457440938caa018404994a923a9024e32a806105821be42138b8905d60e4c067406199c631dc16882c1084e1094175820f18960a7a011c02305424f2401b835102e1008e01a834f068a008c030818101263b742bc8037069e0d141a88bf922b2306c090829b19c605f463b41e597f245620c0c4f903023b0468f8ebc8303) (ReplayFast.packedGroup 6 0x4d2c209903b00460e2c3f082d722720c9a00bc083136200040d884130caa005c9c09599205a0dfc9f494790ce64a84a2980af0b2a078200bc0830fa226c400081b1060212a4a29848f0caa104c81693f306fe005c1cc830b07420bc200bc08306fe514c254824b08b6165471a96310eda471c17c84c302d23fec6bc8dc505020a1c0198f611e563f3401f80168603020c32a80af2c560c0404189b1000202bc1f887d10046514c209902d06fe13d402683268603020c4d88001015e0fc4b4a902d09e20b5a0f0c4a9064d01f61d18b1c8003000404189b100460c9403e825906021654087907f2126510c09687e10e4e0dc4145825703c212a21ccd28d26e21f3a1b8c45b083d0c0603e91bb010509fe1aa841f0922443c0af85192e1600d20afc4eb222206b40af838684cf09fc1b8407d864a00041ef808304ce01f42ca91df0c4218ec1be8239155a09a42408a888473116c549407d81064fa403e41fb8a9e1ebc9b2407d8106099c00089b1004601f48f0837d0e4e07ec20c876d038e40120fdc08308b647841aa86f1069e0c2c0fd87e12cc213ca03ec08304ce00044d8845b00461c9c180828b083211f40268ca304ae0c2c1cc807d02f213cc33d91f1049e136203ec653035a17cca3f87e1285e172411c807d09810e662d385e70fc206b2185cffd1fc20fac6b4430188b6020c011872704ce00044d886f106020df412b88951e4a1bc4393827307310c0620f835506160c041b8860d0c360f0c9c543718ca642b4a52953884cf00044d8802304ce0dc404c8727009a0e6a1e1c66709221f3c1c390cd03590e6e3788399a6ea3ff21b8c45b083209021add3e909510cce6c8808284cf000404189b10046165419982670cf60d6c0b0851886b7099c33d80830b2a008c35081610069099e22d80830b2a0d6c1e1826686b70024003825d035a4b4420f43338106165400089b12c760ccc1088102866700040418595051600d401182938cf6058627b926308b9040e1e180828003020c4d880230002040c2ca81b50366058408f825d0a3200d40c586a104c20034025839b206d040e00089b102c2040a0f0ca89038e06ac53e416183660dfc029833282ab1f4404141159af63fac1f18fce820700044d881150106008c0d9837f023e062c006810303c246ec9c24103810626c400093e906fa008c393810f06fe116c193903b28860902000c08327d226c41c5808303660dfc0118727000250bc33985950fc20c9c98781611af500064d8811506920e2c01187271946020c0d9837f020605e4329845b000218dc81d8e35218205542d3861f08fa2f9c03e8239250a0d6c27982930cf6086a000c9b1022a008c39383490716020c0d9817906fe0e6400087e1064e4c3c12bcd6902c33f0c1fd8ffc8003008c08a872713620d241c59007010606cc1bf810302ea194c12580d90b2a05841648be70bde0e74111828707a600043f887ef21d640c412b837102d21f6c00481e084af100c4848ef91e8a006c12b44039f26473c78643d38e4e35a21ced32f0a260a4a1ccc37f234217b419385952daa1464373803307850c9e3f082f0820705d40bc80830ca6008c31e961902a259ac0a69621269a4e2c2ca810d0e4e136cb5b843d064e186408187cf0bda0bc21c5c08327d20df6011804c84fb09f430f42f19ad20b467e1829987c63f8212dca0515c62b7c5708ab323ce2b3a10bcf1729ae00a46a5419383263ecc1f48d4e83270fcc24e41159362020c0d9819306fe047c0c5805100a6012c12e845b00460d5414c823f04b6044c5da85950caa124464284dd042e344c08a4299810626c41bf80230c7a0964136815105321bc401a8d13021e424c22342998106027631e809c84b7020c0d9837f023e062c028805300960974011823f0226165437882991a260bc4a20839d07160f4c026825a85331bc41bf802305320454178839d04a90a66263837e822b1bc422d8115015e40ec14c8af28327020c4d8845b0046194c1aa819307321654087810d036605d41be800905460b44201437d86fe05e4aff87e10de20bc432993e903f61c9c3b680f909e61ac4689837d0bd2133a1ccc45b06aa020c32991e12c320584164849103660dfc26181750fb61bc464286a10226146418785ed221d064e4d88f3108b60d54041865303660dfc0bc815325a2408c15181930b2a043c90582d18c320b94a52810309220c8a0c9c45b06aa020c1bf81b302f24b4415181bf1e62054c81180230ce60b4424893d70646064c1cc87bb18e6133e39382730571131e1308254898706cc1bf8223023e3ee2045c08b1631130633e84d30a5912a622d802304df2c241378a9e827304dc09c89ee88773f2c7fc83f31ae10fe6999811a834b01740d241598ea605620a4c1491d4d0f96342843b0fd50ce6a79913b0ba50cae1e8825485d71d4c1fc954b0851099669b824d87c63daa103c43d246903fe07f820683930af40e48ad707ca2b3a0e4d1d105d504065498339149d03d66fe83fb07c6384c8718e0281e303c407d80e906560934254824d01e203d40748d8901b2020c07880fb01d204040e4824d064a130a126c083098230fc19580f101ea03ec19280d901a64dfc8c6848920ee53a49e28213098e0c940da8265177206b46628517221648446638cd50ba609340f644c7898230fc06c918d0656))))) (q (q (q (ReplayFast.packedGroup 6 0x397477f8d370036538c97c82831e5e00fc7b5824b01062d8475094ed154606544748de300c63e0c3f8849921d60e9403440ed84ca3dc2073c3e31ee1037e1039608813b0ffc4fb407d80fa14bc141828b01161a8c34e86e70496166478b809d0556481c034881f2062039c7b980ed01be2fe4b0484772d3e081a076d1df29c5039e373808b051601f404e821f240e14bc2cc867b0c7a18dcae984f302121b9c297807d0b321a7c350867b0516481cae984f30326092c351808b1e2e0aac034881f20620a0c34e80df17f2582423881c681bf037c6a98d2725ae358206fc3e3021a1e847a3409d8d4614bc2cc8f17066e1a8434e869f0cf6039c01b853d0a5e166419b950901be027405d80ed0566042669a83e31edd03b629795090b3203b45b08aa700be0cfc4d8805d1aa5037e8f184f32292037a073cf771abe0354a7191e309e62d84704914901ca05fc4a940d59fae0f8c6af409d999a0f8c6da40959a0a0f8c762408f853235a203ec6a10d3e1b9c041809d00fa177c4e8841503260a9c0e3407d81060f7c34e869f0dba01f42058a7d006e2ab4318814e80fb0274373869d0d3e19ec33f807d011e1e2c0418037012a2d5c5a4877b067e3f9a04acaa7012a070407380d51559039e20c80ae81ab26c421081df017e2cca047c0830dce0cdc350869f011d01f604e869f0d421b9c19b807d0326020c34e8655006e1dc45a98b4b16521204041828b07be1a8c34e869f16ce071c64c8419163226c49e492071b8e28d4040812d03be071203ec0830a5e035433387d11546020c5fc86a30d421a7434f867b0cfe2d843c587cf087a19dc07384190cea26c40c2821d1d4a01f476d40e788422a4c0eb80ae81ab2fe4350869d0dce0454041869d0d3e4a9435186a10caa1f343e38677176a2d84259409d8dce0cdc37380830d421a7c33d84ef011f2d84551408b8dce022c1fa8a9e81171a743508579010618e423640378fa24a92011ccd70a31005e28c80350d42039a000c001013a2a9a000c0830002478400b80368003000422d8017043a023c0c6802302ca04d471440238106164c54f800108b6005c10e810900460c94196808b0fa20352045c00108b6005c10e808b1455005e0478a7d0106194c000818d00460c940dd863d2c624ff42ca810f21260754393812d02ee169c0ad861f03c21d1c84291f104c2095c16b801709e606ac00681f683c3169c329824f16c219ec260800d09e617c42f78787219105de011808321261c9c54f96950eda071c7e38dbf0a7a4012047c0830ca6023cb18810f210d023e08480830ca6000422d8023064a087401b808f02ee4ff40f041f7808a2a220f0c5a70c6e2a7c0f080d588522ab406a886283c345043b2936482ef020c3298e3481ab23b4a0b845e811f000422d821d0106194c515808b27fa2a7a045c45b00462c24047808b021e3662045c45b00462c2406a8082806f000422d821d0046020c01b859502ee2a7c0458b09145603569eb908316b1022e0bb8083006e1654000845b043a0424011832513f62a7c319808b0866298c9eb80d481171fd40454177810607dc01bc45b152600040bb834908b60424192803682ef000422d821d0de2111201bc21d006d0586849872682271f44896410d87c60fcc7ec41098002101411c409d88b62a4c0008405013202740c6845b0046020c192811d14c62ab410e89fb210610a454f88630b26158204ec1c1012a08e200bc0830e0e577c254401195c22b8c502921f159d0006041828f08b6008c04189b10002005c0bb809d03c200442ca810d06aa0424057811304b60a4c867816085270b5c894830a84b70d6c0414161a6e24a349a590748227001c27882d710865bac019837f078a2c02084c17b035a0424003803305ae433c27992830f1241d2084c17b035a123408482d7219e4b4c0b4940306d24f4c2794109a5a61f82008c1e1013a020c0118113044600bc05e8011021205ec8f082a08213044c04e802303c2088c01780bd00ea00d49c2810902c21234950926f0645058622d83548227116c1aa811303c202740118309061e088c01a82b902c25bac270970f0525058601181e10446210c01a8083013a116c0bd80af02c2096c81c835b1e490ae606580c90106008c8f0831f2182590c17f902283c3027415c81e100464e14084845b010619cc1aa848d0de20c04a4c817b2e1e1eec15f43018de2144c350802f2e1a48245e880bc83c3116c15c83550de2044c064830f01965c3ca4c81e10d42004c18f84e083c3116c04182b906aa0274378811301960c0c246949900660ef49f4845b004611f4b0281e085734d44041409d810618f404e81e181064d448dc409d81060fc404e80830c7a06ec22d969504460b5c087810d219e4d341aa843f087a11041919283251a0034329836b2a1d064e0c98fdb1ac60f8c7de417793620004206801703660dfc81d817b02ee078415c926f20324b440a98023006a4924366897107820df419396e529310ae615c808283c3103404181b302f640ec0f082b98b2a3cb4106d34b0de20b5a0f0c40d010606cc0bb837f25a2054c0b9845b0ce60d54246902305463d4c87e40178002005c04189b10362104c816940d207e40ec0a981e10b2a083431d945306fa0c04a4c89b1082609841ce83d105710c0628c96cf006907860d8903f281a) (ReplayFast.packedGroup 6 0x1040ea40298dce1a8400e90cf03560a0401380490d461a7412590cf00fa00a469b8d5519be353468c8d69092e0acca998823108a15cc0a7833a8053433c03e808f05a206844d881b300a203d401d81d500d1007601380490d461a8434e869f0dce19ec125801d00524be4279930f007206cc03180591c7226c202cceb11dbe39fc72a819700b1018e66f81831a5100a633d80490dce3b24000859d003a166401386a30d421a7434f824b035603440148d2900c605dc66f40298cf601243738ec900021a8c350869d0d3e092c01440d181a2010401f8f4881a3018c03e81a100b201a678783e31e25016600d8a13261100a631c81151a9a018c0ad80d100f9007633d80490dce3b24000859d0b3218e401386a30d421a7434f824b00d2478c08a80e5003a35446ac8d491a4234c40149309103e40c4461852500b233da00ec01d1f2a3c447da8ebb00364c240d0817f1049007606f801d07c600fc7cd8f151d964c240d08a1280d3012437386a30d421a7c12580db00d203960748d7e80d301a40738f951e223aec700801b01c9039e00e83e31c0a3e6c78a8ecb01cb4c2441095b680d335446ac8d491a4233a46988029261201a407240db8d3e012437386a1261e009c351824b1f9635c47d5900f1e4639cc00e930910422892047c24d1ee1009e047802701b637ac74880e31a51036e14094ec811f009c37380d90b3a166431c852f00921a8c350869d0d3e19ec344824b23c6045406d806300fa023c0d5815b098a0a040738d191aaa34dc6b58375056654cc37b8201103e1d2c35e40e781f6039a0adcf4907c634a206fcf4b07c634c206dc0270d423aec6a68f4301f60a047b540278dce0124350869f0cf6092c06f80db23c6018c35080d90b3a19ec8f181ab0d3a166431c81150d4601f40138d4d01a334646aa80292612207c81888c30a4a33d402cc2e901a1009e33d91e301b2167433385990a5e1a8c350869d0d3e19f402c803f01de009c6d98c791e1e3ec424193092a46207c81888c3230a399c7e48339077d009e01f867b23c61a8c1f18f131b6e4c2440f8825206221d40ad80271fc638fc35f913b246639a20d5cd071d760f8c76340db8dce03642ce85990c72012435186a10d3e19f412580db1c32376c66f8bcb1bce37f46fd8059007e0f8c07793091c06362440f94e3090640c491591851c35036e37380df01b216742cc863900921a8c350869d0d3e19f412580db01c6060e6b681778d12350c6a68d191ad21e3c0148d6f08de1eec6b540db89763b846838ebb1832036c1f18d991d8e120c91594e2822b01ec039856281d33f441f18fec81cb35246be8d7f1aa2348402180292065037e37380d90b3a166431c8a910cdd01f66a18f9107c63e62037c3e31fd1018e7e38fe507c635b2024c69f0d3a01bc802817704961a24373869d009201bc987807d00c606ac6b4801d01be132443b87f72052039473640df8dce1a74024806f261e39b40bb824b0d3a1a8c0378063035635a400e80e901be3c6a074c82507b640a4072c1951db5037e00e86892b5901be0bb80630496060ca998823103a207c81882b3022a037c04186690dce06ac07280e900920a0c350869f0cfa19ec34494e309e64c3c03e8b6100de071472d8bff1b1e235424186c3245639c20e2c24b038a26c40ca8b8d1a52333c4e38483245635ba0e2c18d083206b40f881c12805060e06f806303560394074817700920a0c35186e70496346477a801d261e396447481951e4222343dd8f1c81cb06ac0bb806305061a8c12580df1a0e039473f8e912a660acc40f88292062078476e40df9ae21a8c79181ab00c605dc14180e51eb20bbc34f900f0076007408a804925f20a2c34e8689049654cc15981d5103e208c412818d2062211443a8829213e0cec80583ab09262fe4210807d01be0ee42648a9f0306164c49141ab822a012497c8ddb022a012497c869d1c2a045402492f9050637ac0e2803f0dce06ac08a804925f2018c351824b261e379c6e8819503a9071608a804925f2337a0d5c11500924be414594ec82ef045402492f900c61a840e281ab038a045402492f900c60a0c35186a10d3a1b9c12581771bca37fc6f48dd7007e07540ca930f1b9905de0e2817700c60a0c35186a10d3a092c0eb8ebf1cfa3a3400d82b32a2220a440f8ec1206207863dd961711a9075e350869d1f86071401d804900c60a0c35186a10dce092c787801b03aa54440ca881f2062399c9298fc91e861b0c46a41d58036284ca8841c58d4235320d5c0fb25a905de3508fca809305dc35080491f6105de35080491a9a0124350869d1f861a843518063009205dc1258ebb1e1e03ec00d82b3105254447e28069903e40c4034417f87b608d20bbc2831e850126373804907c6018c14186a30d3a092c0478f491e2654cc01f881f20621e847f18fe902b72fe43dd82e9249e3f9a024cd550506056c0248d2882b7207c03186a30d3a092c68c95331ad101261258063009240c429291f9029f0ba45fc8d6a822b1a8c04586a1042e3c5c03182830d3a1b9c12581151ab501f603e8082822b043c7a68ff12a22207c81887a11fe64a6c70388d50d863fdc3dd843a821f3edc6ad83e31fa5035606a8fba821b3d041f18f4680d314941748bf880c70a2c0458f730d461b9c350867d0d3e1a7414580ed261e)) (q (ReplayFast.packedGroup 6 0x2d6a04bc001025e0bb4876870705c24a2c04b86ab09820d6c0d685c50b920bd422180f286b7000438382e103524fbc6e3841e869f0ca41a4c001015a0aac09783418862098219dc27300021c72155c727009a0c2a122c0ad03460aac0a888a907e2091219cc3391f6e3ec41f38fc086730ce47e983e11fdd0ce627d83ef1fbd020e04c8726806f00dc04140d581aa020a047c08f0105011e0238082864f548c041431fa54a020a133c26701050c662268082862710dc04143118856020a187d29f01050c0e2308082860312c404142ffa89a020a17dc3a9010508f611e808285cb0b9404142ef9b16020a0c7c18f01050aa615480828303060404142d7ac32020a0b7c16f01050b56b198082857f0afc04142d1a3da020a167d6310105096612c808285930e2404142bd8592020a067c0cf01050ae69c58082825704ac04142b3a33a020a0e1c1c301050aaeb4a8082854f4d9c04142a1a8ee020a14cd59b01050a3eb288082851758a4041427dac7a020a136d64b01050996863808284c34e04041425b9e0a020a127d5d101050936add808284874a14041423b96c2020a11cd3a3010508d6a75808284634e34041422d93a2020a115d4ef010508a68ef8082844b5184041421f9122020a10bd34d01050806851808283ff4f6404141f7960e020a0f8c5df010507869e4808283b341fc04141d7a3c2020a0ead1db0105074e8cd808283a3473404141c98ee2020a0e2d11901050686329808283331f5c04141978ce6020a0c9c66f0105060e335808282ff19a404141778cce020a0b3c63d0105041e04185930b2a000405682930a9e4d8c916800b01720dfc0888f0b020e37ba094cf6b07f634da084c099256103a637d83648137020c32a849101c9018e8e49696803f007c0ee950880af020c31e84770942020c0318477053a015c2468827130d015e04d806300ae091c34181d080c7020c9e4804701d2024404d80570476018c20e805100aa042423b81bb154e05dc22b4109810611dc31e84a10106015c9e480470212001c02a805102ce54e204dc08308ee18f42508083013606ec23b806b09221954b1e805704620d04117829d104e50e4aeb8243221d026e04181bb08ee01ac32a8057045e08b421c9439221d015e04193c9008e26c404193c9008e026c0488421139e11dc0dd865500d6015c0948185024a46cc8654177a87201aa084c08308ee0a7431e849103b2209caeb406380c60af2074c08308ee4f7204dc083013611dcb1e409b810611dc31e809b094102b628e82d681370424041809b015a406a04dc0832792011c4d88091084e11dc31e81d901360b3c0bb913b01d20f344dd40e981060a74246832301224f2402389b10702109c1d582ab19fa1a246a180e91dc23a2c1158e7a81d303a449a4177810602441c093c9008e109c02bc0571a85026e04184770c7a076404d829d091a0c6c18c860907b21eec3e2866e829f1b4408ac4f3022700040e9410da5624aaa073c00101cd042680e80a4820f0f2494240e981c606846fd40579c723ac40cc8e548007020c001912d021219a40bd81b30362103420886f100ae4b4c07481ad0ca654e416b86192dd60c42074c17b035a06cc20684110006015c96994030219000e969865327fa05ec0d687e102f60424001912d207e194c9fe80010cd203a40d981ad05ae10342088113021a500c027810704da04441bb96290e4e095c13981c704a50436941970e80071bc420980030219044e1e38c3482130424896410d81ea0c4c3744109959605ec867878707b2104c2088d2d057e06b41a7803325a60b543ec40fb8fc2137426085c881eb1bc4001908881d34b4c0418bd502261db2073c02f02350396b2780030de1037e35691be81b70a74845831881ab1f5c11e4047a8de011a068c341093d028622a880b101a2124432941080df3f2c0378d70802f000408d80a1023206b4b10804f002d02567b596431ee1023e3ea88a0811709f41c7407d88d2105463282032992067c01040698ea224da033c2fb0d0613ba031c3b50391016636380498de2000c37440438b26020a020c595010500ee000811a8073006c131806680533f0c7fe83e11fc1009e24d893480430d345ae40038d46022c0018f170d3e1a843738029219e064c024802706ea1a7406a828100820acc01080830faa0e7c24b80951d7100a601080030092022c35186a10d3e1b9c0218bf90f760ba401c80270076092c01484a3103e0ebc3618bf28073010c5fc82e900421eec351808b00063c5c02486a10d3e1b9c33d86890496478ca7184f3261e085c2ec803900b2018c415882f106243ac45383db03fe01a47cf8e5f1f421b0c39b83b30ef9018e11282290d863e841d68e6a80871a8c04580031e2e0124350869f0dce19ec344824b00c6478c987821700fa3d340218df91c1654c46e7404380863fca03ec82b21d607fc41883db1f3a01a61ba8d631c1a56dc76a406381161a84373810e80b33cdc7a7878f1ea101060848f688043000c37380208077043469340299e2e085c0c99309004f3e3c7cb83e31a810086350843a803b10f4587400381061b9c00e90cf004e00a449a86e70d4206ac14080490d461a74344824b0b26042c03e80031a9a35a4667853d153d000e1d2808f05a2068401d83e31e2636dc10781d50006008201dcfb11e1e) (q (ReplayFast.packedGroup 6 0x1a46b68f1f04a23d5a034c0691a0e585473f40698002126c0344075834208a41a5814704ca065c07b86cb03ae00ec07e8325129e1bac88080b102a201d46e3827320090546192816f0a962be207ec19704520d2c308814701ee144c36581d700760b5c07e800102a244041aa835d092249fc83385ed02a63b8425d80750b6e2a8a0a9c9eb22ba078c522415185ae00ec0eb80f70d96051c2898229069603f40008419036617b40138ee11a0e3a4476d8e7f1d763ac476688cf20de242207ec94f22023a840c680b11a7a3e347bc8f6d01fa0aea0a3c0f702871b2c02440f78286068415785ef01ee1a84a06922081ef0abc07b414382a60abc07580f78a320272075c6a1059103861fb8934816f0e0c0df906a80c30684030409d8342012407a8b7681271204b1b406d8b4e0c3a030c2ed062900ee114819706960e0c030806d2562012401d8075013900ee0cb822906960e0c03681d700c2050c95880490a321a7404981b12bee1c9c0ed82af057a0b5c0d081b3222202dc887803b0a3206cc88880d3126a0384075878f01ed02de0ba81a105a644ec1db802b0fb60b6405b828d2992528485b406d8452075c03081430445018611483830696075c0d681b502f607ac030932f0d4e01b401a85ed028e065c0eb95f72502460486d414783ae08a487980e707060d2c31082d70e4e1a9c0eb855925524cbc0cb87072502051c257846b2119051e0eb876d006a4cbc1ef841f21b652ec23f8325028e071c07b4147858609a449b406d80c2075c11490f301ce1a9c2ac838325524cbc0da83df06960abc0d086dd0a2617bc3938773244201b40be841b177226143ca88df11da5afa030c1b5035a07ac0ba966104520e0c1a581d704461a740ed819f0e4e4ac437587210dd2146420c82892c761a142f6806121b610f484693f901a624d46e981c7039d0276114834b0342099404e8726828700cc879409d83520afc5d887bb0452075c16b83292e1e1dfc3df841f013a5bac119802b2c76092204ec41f0c2205a487982232c761a74372828300c20f941a882db0232092203ac1a903420abc2f884eb04520d2c30882bf04ca054c0a187bf00ea0e1c8c4872680d301a404e4141819e01cc08c40758352068415785f109d64b4420684190286054c20b82290696184415f826503de1efc13f838702be462403c807502322ee44a695091f163ddc2b68df48243065c15c85152e21031e0018c5d06aa02645dd93751e324dd40588f87202639d47ae8d7502024892058c4b714a101560d08179036606b400a90cf00060004a0181e10542015414880c680ab005408980070006084c24a8030805b005402a9283005a13cc0a086d52242085c21e90da80f702c4596405580020152016c02d002a0684001800109e61a04084812102ea179c0a3813f05da0cb40a8807b0222310424181bf064d01ee0db807100f60c9a0a8c001147203240db89d5064d00b600a8003000200b20a3c01524a6014c0008147005b433c279867b021200c410c8215005a04440d780db16b5051e1a98001219e0a44126841f04a904fe00090d4824300c41b881b2812f05e40d6812f2805007612b81a9002a0004b318d1720ce0e440a98143072e0ee4358804d203e0d7c22783cb000213b40899385003a2eca007c12f002a00c40d681b3012e048412b818d000213c427781e70cf624740078259270a0074033c4310731003e277867b123a1a042788007001e00040f38169241a06ec0b381e100ce05dc3db833a825f005401881ad036600040a8815701be13c40f39385054e107a090c7e12c86055c06fc32d018f0ca420f4097802a000408c811b0446013c03990c107f100c604b80310359025e00a8051000206a404b82af0446039c18883f8812f005402881a924a6014c20c8001219e13cc9a582910cf606840ba85e721da031c12b830f2936025c10d800913aa187c1a5804c812f0004063820527f2004c088807b064e0c12028c0012bf100c600a80010366106420d80510d0619ec36a86d928fe0a44018821b013207843b580970476090204bc13f02d206841b985f280a3005402884f280ab075c1fc822280a306cc20d841907be04b400a8001001a003c0038055052207d4876825709de068402881690376059c0f08c27043623641378a890cfa11541b0852d06f6187c42685a111122a7c0e384b3066e18ac2df4051834208ec8f9809901bd00560008035015a43b404b82970832104c20d8121061600543f0947f035203cc0a881450cfe19ecacb80af0f1609bc170801d27f212d45fc84310f9d005601a80ad000243b404b82970826048420c81ad000202b4876829100a2092c09782a9001200bc0888b0d05d20052097c25d0316136c1b98310802b014418580ad21da000406c82a9002a04bc0a3967914fa0cf455187571e3d04be17683010486169c04c8b3c8243000438391290a9e4d8c07480650016001cb758301031606842e340978132025a079c34b00021f8493291c50066171418f844302ee03ec30f807b00ee044204bc245015a43b404b837f03661f84a3f926526c640ec33d830b01e609ccb70832b01f103ce0d9800105c200741db93ef024202bc07c8284812f02b4876803500020aac097834902ee0d3c04b829306165bac26b802f25024ac488287210222423437e843d0636) (ReplayFast.packedGroup 6 0xa40058a6305620adc083400b801a002c06389b100860104876813f0e0e041a014c00f00020054021804121da44a41708028801b031c4d88043008243b40f8800f0002001c26d912905c200342e281d9043a00a61588a62801b0104021800709b60bb400684dd09821aac89480c7136207c42e88029005e187c0bb819f201100a67718177183203ea00ac003003a0094002c041008600544d8842d03e2003c00281610439007600780410229000e00186d70082433c02181090cf6009400a800509b251fc26e824303dd00160208043002a26c40f8800f085a01540144003804a001417480031362010c084867b001e0104000811108f201ba001c043021219ec0f8800f0082000400a81e709da0444001802d00622d6c06b84dd00f204a41718f3a800b00940288a7100861a04007800102225b2c020801503ce13b4002802d034219ec06492d105ee179c193832d09b20072028c043021219ec01281f1001e010400089b100a2019406580c900de1364876965705220b84480821d05622afa037c1f1001e010412b81b700ab0874849805480cb010c084867b03e2003c0208b2500ca095c0db81df14360784849807a80cb010c020847880a30004007804100a201940f382ed0daa1a040078043008200040d084ed000a169c136861f0a5a002418886810cf60a7c864406580020c7402181090cf6009454f800f0082036426c8b29066e37f47e08fc31e863f146d98f6b056a26ba028c0250db6000418e804302122a7c007804101b20144595833f1fbe083c7f08e031fc63d247b890ed076226ba028c6810cf65702012c097001e0004088804302121b2436580410862256c14c809b035e2d6c0aa9295009a0bc2007c041001e00940d0805129c605dc0374051801e05dc028400f801e05fc012804100ca050c037406582fe01460128041003b35c480183fb1f95003e00784830d020094020801d009202b200ec4830d0219f4021800101d201dc012804113aa13bc029948d05ee422412b81b700a201944d88003025e0072032c1f101320152028c0410002433c0288c95149d003e032800f012a05444d8810b0082012436680010d8e1bc412586cb004a010c06c80ed05e2028c0ad8a9f07da044c1798393067a0a2478941518216003c02080490d9a1b1c3658025031a05440adc0a31f6215cc6fe4151804a01040518043153e0004076810b01b20fb40898d55111a056a089c3e30ae6337a051cfe302fa3f12032c00f004a010402486cb03550156021804d03c20872007c00f012a0094021804104ae064c0f881b704ea05540c3401d803a0154016400f812a0194012804300820dcc05680a302260544277934b251a19ec340829f001d05460208025015a010c2f3800305ee06cc018801d083d044e0208025015a010c1b981130b4e179c17b81b3003a015417c4113804a02b40218373008216cc278934b1152003c1b79384814719fc2d485ad06d9025e0208048812b0104021808303250196000861f00ca1c1c30f81930132113c0de8443037611240df8025008601040008095002602f416f832901ca02b460c80530732011413a8d17012d0256051800100ca010c026402f83760872012d31b0082010c99980010226031c4d8928b0cfa120c176922d005e1aac14981510362067c01283eb0336321c2e48e3e804b010494586ab245a010c99982ed2636000408980c7136200bc1498151036219ec33e8483012a067c0f890ed01b235b4a8a8b8d1a321724678802506f20cf453e82e91b8e0d9a0cfc1f1008605dc10e87b1030f078402641518082010c98d800102264ccc945867d0906031c4d88d67193e3b640cd8e4108621722089d28b0cfa120c33d922d21da4ccc279964303420cb42d383270376110c22782df270902567bd84bd1a6e0bb41f58c59012a3dc40d0922b08a5031e021804100290046129801081070ca40a880c704461664063810902a2061c0898082830f000458a8338818f1c1c87692a926c644a40e782f70016001c0fa81fb018e00040a881090522019427983c5033e00540c341fb8b3207d619992a8839f4d8c1bf419f82fe05dc2a781fb24bd044e383800100ca04240a880c702ee03a41938113002a02b44e1854f26c61a9c91685c304ee0a4417b83c5033d044e00091e3219e39e408840c782ee1c1c37881cf031a16640008109002a019407490cf09e613bc19380530226169c2f2805503664b14afb8259082e24049c280bf018d04a60948f7a83df3c2c17b41cf8b3226c437881770e0e000408480e9020e019419384ef0bca13cc2f38a6705ee45cc0f0808282c307840b041b79a0e3b641fd8eba8363341c1f58ec6833f1094628842082a304240244133a21a136426d867b026600d2087c10f02a2353427d8d5482fb0f8c6b5415fa076520a0a9c6c90499054608783e907e63ec205bc1a12d6e17a405b414787060bfa07ec091047903de19484b8816324d42bf8a9e80eb09cc0438daa80d303dc0a384eb0d963cc40eb803b05ae08a40cb861100d2345c98b86a30bda1bac20c940d04120a1c10194732602082c4b8827b0f860cba034c1a117aa051c13282bd01ee13ac3658f3100760b5c03490b7048e124420c81b3050205bc11094730bda2c5c05d82a3059a436a034c229069603dc36581d705ae01d412591011a4a)))) (q (q (ReplayFast.packedGroup 6 0xbc1a687270012017c05d80d3009a02d449a4029882206cc1e881b52cb2002402f83472226155c01b810d1676013405d8d1d0652019411581ed1b8900860048bb502560d1c910401985661b248ec4009808600240a980488013010c168800905da009c0eb85a70a2a145c03195950e7208ea004c45b0086008420b841b0012485c0488019095e12ac25282ef024200a4018806d024a30ec1ab40198086008420b841b082201840048463005a44cc16881a100b207b400c81c5091607dc642820717f1006600c919304e6011a02cc0430042105c20d841100c2002490b82d100b10186366910b022e091a004c0430042106c20b800900c24d3c194806d88c60c640cb81210176145c04f4059a2660162030c0430042106c194803080b3071c0ce40218086054c0488021036606d40ba822502d1008602180210dd61a8c0d9817b01f20b44231810d006e06d4110814d005601bc0268d1d03da011e0328dc48043010c0d9817502f605e40da846305a20084393804700fa444c1a681691b824b7a010c1b302ea06d423182d100b2011c235807d25c6008202cc0590c1a0bfa02cc2b3036605d40da84630342016405d802b222a068c3ed405985a2010c15985152b2a213c23182d10652071411284b91722013405a89852029010e021806d0565010e0a38061082e0f7c16881a101b203c403d80831d4201640cb81c900860a943b695d3231a052202cc2d100c2105c02c80f100f6020c75080851f0e34e43b691bd23e2038c12195f51be502161688061082e0164078807b0106106c0428d3d0eda46f4121851126e902161688061082e0164078807b01063a840a38a0101b2106c04880ef26ea1444042876d02920cd46d6408583420bb42d3832d030212b4253808a81071d1c0a3807b14020184208841700b20b4404184ad094e071c0d08235028a17240d491ff1d25020e19681c680f7018420b82d1095e0cb40e382d100c2105c257832d0eda065c04880d900b23bbc03d8d7501de038c6e183351c3901ee030841b0122105c02c91e5082212bc15c860d04ce0b44196876d04a6065c9ba85112a6e06a4723813d1545016602c822300db000c49a405980f601b40d6806105a202b420881470836105c06f939b0446000c856809100b212bc25584a505de0c4ca1c84510106021416282c107ca1ac4190408581764d7c12980dc8107000c92240598446000c03680610822024403d81ad05a2106c20b80df273601640a4407b80c2104420d841701be0b440e3406183660184036c0ad0bda0932030c1b3036a047c25f80330652024469d4029832e063c99c8312804f0894176800d00c200a40d1802680c3055c041807b05da0ae412782290b4e01b47988a692cc21d9c2688511002656540df8061010900a649a8029081a40ea014c2ed0862064c0d18083296e055c03d8aa7020206b40b58ee10f7e487486687bb013202c454f8a89010e28ac5728b5919f6200c0608028810f055c041807b153e068c2408c0113f5020e0ab81b5082e06b404d80970106021c26a82ed03460ab40bb808f016e0b9a047d34b011e06c476c409b834640ec20b808f1dc5025e242903a812b10c40c9408f8016009a043c15700da06d40d684190419020e0058599066501ee23282fa80f300040b7800a80ef10c413240398b4e027401c406f88d6023a028c00302ce02a4114805080cb021c098405d806a146401980ea80b34dfc21a4055817600ac000814101790146b6f926280870b5c02f4041811a2a9a01cc22308ca0104056806d0072169c17681a10c3e14a42a385490086013c0c88a670402088c23280ad219e000c196901d042e10f422087bb06460d644a68128808701b411d8223015a000c27990c323e2087c8a381b6807308ec3af85a705da052c536842f0342119404e80ad0072187c020cb8d193e0fec63c40398a4e14a434384ed002500de9089101082e057a018d391005f07940e2402da5564ac4a4d822c8033006415380d2803300b4235845b091200641a1829d229e00bc01892ad243500c614e834309121a5c9568ba0805f319c00c845b072a459c889840f234a0932016c46b005a116c1a1829d26fe0b741c293c50512444a016c0d30002000c08d402986ba28bc1aa402584be2df200ec01d1525006e131801a803b0474553401b803654444108038802b000c2cc400f8016017449a400b8016100400183330265003600182ac8017000c0058143021d002e0018222800b065c001c00f0002044400a8043008200348768003000a0a4414b81f3062e0f145fc947f05ed001600a800300160014020830b001e0004088800d008643b41708839003a59e401b890104e5007600780010222000c41c801500160014020830b001a031c02190ed05c207c400e837f1202109c8a08272803b003c0008111000620e402080150016001418580430dfe003487682e101e609cc2188c3d0b9100560208059000500160018043008200040418109242612440e1801524861c9c65f834b223e1104002929b29f500560208043000604249098491000202640ed92810d4e001486780da801b000c005804100b20012005c00f0082053a001c01500160094001801d018e26c4021804121da07c40078001043a07840b083a514c5002e01280150006007406389b100860104876800f0002) (q (ReplayFast.packedGroup 6 0x4c5498aad197629f200bc01300ee003c6834015955a2a4c0498a888027063401f4007802a004c23a827d152601840034015800227ea009c00113f6004c0dd834b031a424ca34801d2632013c091838d0a5a008a009c155000200644fd40018002005400b8405002600bc5b38b190c6a016a017c4050c5e32bc40d88f70a6a016c5904017802a000401b81cb16a5004e00a80010382063400b876d02ca071c0098e44802f00cc00a8001002e2a8c01b8caf026e206c02e88f70a6a2bda00bc405002a000401b8017195e206c47b8998802f005c5b38635061a2d2c240802f23e900ce00a8017000200dc4058813195a2a8a00aca93000200dc202803314fa0054551403380022a8cb45847f0775005697d968a800300045498405006e00b454f805900a212044098863085201b4030807300662a22000c037001e000400a807e800300dc0c6800100720124247849100820614002805f1b95000601b800f00fe2a4c25e854500ce0004181406780f6003c2028037154e0cfc1fe887f101e0094046848f00ce3b1a03fc07b1a09012603a80670159006e00d89b08033059ca338018808f003c0d340038006341a01ec0491bdd0036319803d03721e740238811102e206c42e888711ee16842a0903d097a1d1c006407d89960742001c91b000500260048002804b0694001401188620042000c001004901ee00080e080f30004058401f8002007a03ac43101c901ce080800280e3000411b406f84d6000a036c13b000501a60fc800280cb252c0014063800238ca030d6d30005017eb12800280bb3754001405b9e0e000a02cd30500050156669800280a753b40014051aa06000a027c001290d012e00080cc809300048b34047992e000a022cc230005010e46e8002807f46dc001403d8112000a01dc05b000500de0ee8002806b07a4001403183c6000a003c00308f6124c003825b02aa09f41458405006100ce0ff80a480630004a0c909328d24c9caf28f66805f2dd44bb92dd10c61d1c38380811026546c589402d88620752015c155014d007600e9310800f001c1e7401d8002035418c401b800203f2006c2ed0b99002e7718e73032a35c2004c3f701860412002c00101a5000e49a8001800a0ca400489b10002059c0064001843a0004001800508620ca40e4801c8003000c0d082cf03ae006c004800100160464015816305ed002e00d802b05ee002c00181d7003608a41a584630e4e00240d082cf017e0592015c0010006046408d807300e244ec005802b08c608a40eb837f069615640f5822303b65514393402b8006000408c804b00160024785802b2931006e00180010232046c683801b007a00fc72a8e91227607ac1bf401b805e341c76d800b01b2006c73f8003005e00b46838edb01fe3aec07386af020500be0008ea0805b000c766402b8d4e040a00bc459002d0076004801c8053001c4d840238862187a010c4312581005e2338b58802704d44d84011895e064a004c0030002046400580cf001200d41118bcf002e01440408141055e001c04c82ad07064cbc67380210026008c81f804524de0b2c05780108047004c0d6812d0006026415683830042002411180170c42002c00080cf179e046401a805100f20f7c0408a7d038e2a249f18361147642645514013800e000c1568383004200241118017265e002c00080cf179e050408c8035009e004c03c81eb02e60bf2010c00b0002033c0018119001200d41118bcf002e01440a080bd19ce4cbc2ac81fc802f000c199400980060ccc00481ad0006002c00b8001019e0084200805480430084001800b001206b400080cf005604640558cd72dcd00860058001019e00240d6802b0006005c0a08197023201e4003846300760afc02e8069017a1e1c3dd804f01ae034420f40098002000c0058119019e001c02580090452118c01d817500d20d2c9fc876d038e0a52004c0210046026400440238006000408c800b019e00a401683b90ab2008a016c079005210340d18021001600040678003023244ec1568383021a097411f8dc72dce1a8c91340298042000c0008119009601e40058141000e107c0b9801301ce008a010c0030016000406781190802335cb6c40198862060a004c02124221a7c0138768800f002400c8029005a00bc218828f044a0ca404881c5049a0bfc15982390972423c5da83830006210c05d841b03a6001c82f893501e2329403a402f882200a407b402d8652002400c80ad005212e4208848b03ee04ac2208344805300bc0008029095e00b40cb402f8052006400481b32696000401a802d828e1662014c329003200a401a8465015a00b4013841728aa4cbc6c394c8805b0b9400c8029006a119405680090002017c016841108964d246c381b5036602ec4218441006605cc0e6807f01a60d1c1848d1300ca36c2016c019005202b4004824d176a0bfc10881d280530024000805f0052065c288802d005e0bdc1268417001242f42188261280500be2088417001200640d48053222213dc0c58127061e526c182402d8052002493781b50366047c02991110316121c1ea843f269100a600484af0366014c27b9111036a047c0cc926f03160064ac991f104a9008633f90f880330934004801900422ed4194931d2441008620880f680330084b2c80190566000c07a84650052) (ReplayFast.packedGroup 4 0x5400580371c510056000800b046204e2009c0150002121c00584692a8210241388363002e520ca0783d72b2609e40098c0900762e141834017ab16000200ac00107be101c00a8b412b16004e1b1800108d2002c95d8aa30462503cac9827913d6004c5284015800240845a04013806e31f2005c0010652002a007c727003e0152005c00b031a003c1a08164801f0244000400b800202441a08001031a45cc00580c52191002625f8000800f1c9c034804d1b7900065498099000227ec003867500262a7c556800113f6101401a800714fa1d4c00a806d14c610a40ac886310ca2a24476880d227e1c2c384802d001e009473b82eb02da1dcc9ab937507ba09b40048aa714e21dd42ee8021045e089c39884ef1e9100563a98405006a02cc21c8057025a018405084cd008e1c1c03e4013955a00044fd8405006a010c3188a63002629f402b875300c232ac9fa4013800227ec55680350086298c23b8631080a001c0ae8013151212045ba8c550e8e218443282d510a220343f38aa7053601941018a4e8027001c00089fb1736057455680350086298c23b8631037610141b1817100e610a443188ed189e1d1c1d393f7091e0b1a003c001000e2a8c00b8013152600d44fd8aad153e00540dd84732c5e01bc1b18cab00d6298a009caa3000e))) (q (ReplayFast.packedGroup 3 0x2540018005000e02640188aad001229f483e924d00e601b4240802b151100260038099155a001424880750062009c551875101263b640228a8926ea0c345314005800a00c402f8dda800f00044d84003805200060048001001608c40c680b90662004c0318007001e00440058189001202e40c681850c1a099c3088001095e1294118801300c60d341a1842300962ebc0018037273227aa007c0010472000400582310012063405c801300c60cc400780708027002c05c8009031a0e0c008803d00a50046005800100220622004c0090002004c8108aa3002a0004005823113f5004e5518001001608c400989fb002b) (q (ReplayFast.packedGroup 1 0x2640028aad000e2a8c4f188f51032014454f4007955a00140038031153e00240288aa710264b4c4318714801301e454f85230ca20032002c0770706) (ReplayFast.packedGroup 0 0x62a4c000801b13f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36078 : (runProg 6 (evenMask 217) (s36078,get4 s36078 0) p36078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h44 h56 h60 h64 h68 h79 h80 h103 h108 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4237 u15 15) u56 56) u79 79) u120 120)
  have u81 := (R (R (R (R Z4238 u15 15) u56 56) u79 79) u120 120)
  have u33 := (R (R (R (R Z4239 u15 15) u56 56) u79 79) u120 120)
  have u97 := (R (R (R (R Z4240 u15 15) u56 56) u79 79) u120 120)
  have u39 := (R (R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103) u120 120)
  have good : Claims4 f s36078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R (R Z7821 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z908 u17 17),Z5074,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1430,Z6270,Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R Z7136 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨Z1022,(R (R Z5247 u15 15) u79 79),Z1022,Z1022⟩,⟨(R u29 Z1554 29),Z6562,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z7405 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z373,Z4740,Z373,Z373⟩,⟨Z1175,Z5434,Z1175,Z1175⟩,⟨Z1824,(R (R Z6783 u68 68) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2720 113),Z7506,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4872 u56 56) u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1331,(R Z5978 u68 68),Z1331,Z1331⟩,⟨(R u39 Z2035 39),(R Z6886 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u127 Z3038 127),(R (R Z7670 u44 44) u108 108),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z953,Z5125,Z953,Z953⟩,⟨(R Z1462 u124 124),Z6350,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2329,(R Z7188 u80 80),Z2329,Z2329⟩⟩,⟨⟨Z284,Z3718,Z284,Z284⟩,⟨(R u93 Z1077 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1631 u64 64),(R (R Z6633 u44 44) u108 108),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4768 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1199,(R (R Z5504 u56 56) u120 120),Z1199,Z1199⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z6805 u64 64) u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2781 u120 120),(R (R Z7550 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z582,(R (R Z4922 u15 15) u79 79),Z582,Z582⟩,⟨Z1355,Z6058,Z1355,Z1355⟩,⟨Z2083,(R (R Z6945 u64 64) u80 80),Z2083,Z2083⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7710,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u81 81),(R (R Z5195 u15 15) u79 79),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1486 93),Z6414,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R (R Z7272 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1122,Z5325,Z1122,Z1122⟩,⟨Z1725,(R Z6713 u68 68),Z1725,Z1725⟩,⟨(R u49 Z2589 49),(R Z7449 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z486,Z4790,Z486,Z486⟩,⟨Z1228,Z5632,Z1228,Z1228⟩,⟨Z1946,(R Z6831 u68 68),Z1946,Z1946⟩,⟨(R u113 Z2934 113),Z7589,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4954,Z671,Z671⟩,⟨Z1391,Z6122,Z1391,Z1391⟩,⟨(R Z2162 u44 44),Z7022,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3245 127),(R (R Z7748 u44 44) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨Z161,Z3614,Z161,Z161⟩,⟨Z1000,(R (R Z5217 u15 15) u79 79),Z1000,Z1000⟩,⟨(R u29 Z1507 29),Z6486,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2459 u64 64),(R (R Z7346 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z357,Z3860,Z357,Z357⟩,⟨Z1144,Z5366,Z1144,Z1144⟩,⟨(R Z1763 u97 97),(R Z6742 u68 68),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u60 Z2648 60),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z506,Z4824,Z506,Z506⟩,⟨(R u29 Z1255 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R Z6859 u68 68),Z1974,Z1974⟩,⟨Z2989,Z7624,Z2989,Z2989⟩⟩,⟨⟨Z790,Z5022,Z790,Z790⟩,⟨Z1414,Z6194,Z1414,Z1414⟩,⟨(R Z2212 u44 44),(R Z7079 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R (R Z7777 u44 44) u108 108),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z923,Z5079,Z923,Z923⟩,⟨Z1440,(R Z6290 u64 64),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z7147,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z262,Z3677,Z262,Z262⟩,⟨Z1030,(R (R (R (R Z5254 u15 15) u56 56) u79 79) u120 120),Z1030,Z1030⟩,⟨(R u93 Z1581 93),Z6578,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z7411 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z382,Z4746,Z382,Z382⟩,⟨Z1180,(R (R Z5460 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1831,(R (R Z6787 u68 68) u80 80),Z1831,Z1831⟩,⟨Z2743,(R (R Z7515 u44 44) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4899 u56 56) u120 120),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1337,(R Z5994 u68 68),Z1337,Z1337⟩,⟨Z2045,(R (R Z6894 u44 44) u108 108),Z2045,Z2045⟩,⟨Z3045,(R Z7677 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u17 17),Z5143,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1468 29),Z6366,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z288,Z3737,Z288,Z288⟩,⟨(R Z1091 u81 81),(R (R Z5301 u15 15) u79 79),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1641,(R (R Z6646 u44 44) u108 108),Z1641,Z1641⟩,⟨(R u113 Z2555 113),(R (R Z7433 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4772 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1203,(R (R Z5568 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z1906 109),(R (R (R Z6811 u44 44) u68 68) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u120 120),(R Z7556 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z594,(R (R Z4926 u15 15) u79 79),Z594,Z594⟩,⟨Z1359,(R (R Z6074 u44 44) u108 108),Z1359,Z1359⟩,⟨(R u109 Z2115 109),(R (R Z6975 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3181 u64 64),(R (R Z7716 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z988 u81 81),(R (R Z5199 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1491 93),Z6434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z7284,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z329,Z3794,Z329,Z329⟩,⟨Z1128,(R (R Z5336 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z1737 u33 33),(R Z6719 u68 68),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2603 113),(R Z7455 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z492,Z4799,Z492,Z492⟩,⟨Z1233,(R (R Z5659 u56 56) u120 120),Z1233,Z1233⟩,⟨Z1954,(R (R Z6838 u64 64) u68 68),Z1954,Z1954⟩,⟨(R u60 Z2947 60),(R (R Z7598 u44 44) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z694,Z4979,Z694,Z694⟩,⟨Z1396,Z6138,Z1396,Z1396⟩,⟨Z2180,(R Z7035 u64 64),Z2180,Z2180⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7752 u44 44) u108 108),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3618,Z165,Z165⟩,⟨Z1004,(R (R Z5224 u15 15) u79 79),Z1004,Z1004⟩,⟨(R u93 Z1527 93),Z6502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2475,(R (R Z7363 u44 44) u108 108),Z2475,Z2475⟩⟩,⟨⟨Z361,Z3868,Z361,Z361⟩,⟨Z1148,(R (R Z5378 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1799,(R (R Z6747 u64 64) u68 68),Z1799,Z1799⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7479 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z510,Z4836,Z510,Z510⟩,⟨(R u93 Z1292 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2993 u124 124),Z7644,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z794,(R (R Z5052 u56 56) u120 120),Z794,Z794⟩,⟨Z1418,Z6210,Z1418,Z1418⟩,⟨Z2231,Z7097,Z2231,Z2231⟩,⟨Z3335,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z28 65)⟩,⟨Z928,Z5086,Z928,Z928⟩,⟨Z1445,(R Z6306 u80 80),Z1445,Z1445⟩,⟨(R u109 Z2317 109),(R Z7151 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z268,Z3688,Z268,Z268⟩,⟨(R Z1038 u68 68),(R (R Z5263 u15 15) u79 79),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6598 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2526 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4752,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1186,Z5474,Z1186,Z1186⟩,⟨Z1845,(R (R (R Z6792 u64 64) u68 68) u80 80),Z1845,Z1845⟩,⟨Z2759,(R Z7530 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z567,Z4909,Z567,Z567⟩,⟨Z1345,(R Z6014 u68 68),Z1345,Z1345⟩,⟨Z2069,(R Z6932 u80 80),Z2069,Z2069⟩,⟨(R u60 Z3061 60),(R (R Z7690 u44 44) u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,(R (R Z5153 u56 56) u120 120),Z968,Z968⟩,⟨(R u29 Z1473 29),Z6386,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z7224,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨Z1107,Z5314,Z1107,Z1107⟩,⟨(R Z1653 u80 80),(R Z6670 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,(R (R (R Z7437 u44 44) u80 80) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z465,(R (R Z4777 u15 15) u79 79),Z465,Z465⟩,⟨Z1209,Z5599,Z1209,Z1209⟩,⟨Z1925,(R (R Z6817 u64 64) u68 68),Z1925,Z1925⟩,⟨(R u127 Z2831 127),Z7572,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R (R (R Z4933 u15 15) u56 56) u79 79) u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1374,Z6090,Z1374,Z1374⟩,⟨(R u109 Z2128 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3205 u125 125),(R (R Z7734 u44 44) u108 108),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,(R (R Z5206 u15 15) u79 79),Z992,Z992⟩,⟨(R (R u93 Z1499 93) u125 125),Z6450,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7296 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3811,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1134,Z5345,Z1134,Z1134⟩,⟨Z1753,(R Z6725 u68 68),Z1753,Z1753⟩,⟨(R u113 Z2613 113),(R Z7463 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z498,Z4804,Z498,Z498⟩,⟨Z1241,(R (R Z5721 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1963,(R (R Z6847 u64 64) u68 68),Z1963,Z1963⟩,⟨(R u60 Z2958 60),Z7610,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z715,Z4992,Z715,Z715⟩,⟨Z1406,Z6158,Z1406,Z1406⟩,⟨(R Z2185 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7767 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z218,Z3633,Z218,Z218⟩,⟨Z1008,(R (R (R (R Z5231 u15 15) u56 56) u79 79) u120 120),Z1008,Z1008⟩,⟨(R u93 Z1531 93),Z6526,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2485 u80 80),(R (R Z7381 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z365,Z3876,Z365,Z365⟩,⟨Z1155,Z5401,Z1155,Z1155⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z6757 u44 44) u68 68) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7489,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z528,Z4849,Z528,Z528⟩,⟨Z1307,Z5915,Z1307,Z1307⟩,⟨(R u39 Z1994 39),(R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2998 u124 124),(R (R Z7653 u44 44) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z799 u15 15),(R (R Z5061 u15 15) u79 79),(R Z799 u15 15),(R Z799 u15 15)⟩,⟨(R u60 Z1422 60),Z6238,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2237 u108 108),(R (R Z7111 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3352,(R (R Z7798 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z933 u81 81),(R (R Z5098 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1453,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1453,Z1453⟩,⟨(R u109 Z2322 109),(R (R Z7155 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z277,Z3710,Z277,Z277⟩,⟨(R u29 Z1044 29),(R (R (R (R Z5273 u15 15) u56 56) u79 79) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1627,Z6618,Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R Z7421 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4758,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1195,(R (R Z5490 u56 56) u120 120),Z1195,Z1195⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z6799 u44 44) u68 68) u108 108),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2777,(R (R Z7546 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z573,Z4916,Z573,Z573⟩,⟨Z1350,(R Z6042 u80 80),Z1350,Z1350⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z6939 u44 44) u80 80) u108 108),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7698 u44 44) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z88,Z88⟩,⟨Z972,(R (R Z5179 u56 56) u120 120),Z972,Z972⟩,⟨(R u29 Z1477 29),(R Z6399 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z7249,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z296,Z3761,Z296,Z296⟩,⟨Z1116,Z5320,Z1116,Z1116⟩,⟨(R Z1657 u80 80),(R Z6698 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),(R Z7445 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z475,Z4784,Z475,Z475⟩,⟨Z1218,Z5608,Z1218,Z1218⟩,⟨Z1937,(R Z6823 u68 68),Z1937,Z1937⟩,⟨(R u113 Z2921 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4941,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1383,Z6106,Z1383,Z1383⟩,⟨(R Z2157 u44 44),Z7011,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3209 u125 125),Z7742,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨Z154,Z3591,Z154,Z154⟩,⟨Z996,(R (R Z5211 u15 15) u79 79),Z996,Z996⟩,⟨(R u29 Z1503 29),(R (R Z6466 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R (R Z7313 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,⟨Z1140,Z5358,Z1140,Z1140⟩,⟨(R Z1759 u97 97),(R Z6736 u68 68),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2617 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z502,Z4815,Z502,Z502⟩,⟨(R Z1251 u120 120),(R (R Z5748 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1969,(R (R Z6855 u64 64) u68 68),Z1969,Z1969⟩,⟨Z2965,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z721 u80 80),Z5007,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1410,Z6178,Z1410,Z1410⟩,⟨Z2189,(R Z7074 u80 80),Z2189,Z2189⟩,⟨(R (R Z3316 u120 120) u124 124),Z7772,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1016,(R (R Z5240 u15 15) u79 79),Z1016,Z1016⟩,⟨(R u93 Z1535 93),(R (R Z6542 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7399 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z369,Z3881,Z369,Z369⟩,⟨Z1165,Z5420,Z1165,Z1165⟩,⟨Z1818,(R (R Z6779 u68 68) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z7496,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,(R (R Z4855 u56 56) u120 120),Z547,Z547⟩,⟨Z1327,(R Z5962 u68 68),Z1327,Z1327⟩,⟨Z2030,(R Z6875 u68 68),Z2030,Z2030⟩,⟨(R u60 Z3008 60),Z7664,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z5068 u15 15) u79 79),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u60 Z1426 60),Z6254,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z7120,Z2241,Z2241⟩,⟨Z3368,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3368,Z3368⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z8 1)⟩,⟨Z920,Z5075,Z920,Z920⟩,⟨(R u60 Z1431 60),Z6278,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2302 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z255,Z3672,Z255,Z255⟩,⟨Z1024,(R (R Z5249 u15 15) u79 79),Z1024,Z1024⟩,⟨(R u29 Z1555 29),(R Z6566 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7406 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z377,Z4741,Z377,Z377⟩,⟨Z1177,(R (R Z5439 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1825,(R (R Z6784 u68 68) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2726 113),Z7507,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4885 u56 56) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1333,(R Z5982 u68 68),Z1333,Z1333⟩,⟨(R u39 Z2037 39),Z6889,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u127 Z3042 127),(R (R Z7671 u44 44) u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R (R Z5134 u56 56) u120 120),Z954,Z954⟩,⟨(R Z1463 u124 124),Z6354,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2330 45),(R Z7190 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z285,Z3719,Z285,Z285⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5294 u15 15) u56 56) u79 79) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1632 u64 64),(R (R Z6634 u44 44) u108 108),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7428 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4769 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,(R (R Z5517 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6806 u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2782 u120 120),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4923 u15 15) u79 79),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1356,Z6062,Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R (R Z6952 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3158,(R (R Z7712 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u81 81),(R (R Z5196 u15 15) u79 79),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1487 93),Z6418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),(R (R Z7273 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3773,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1124,Z5327,Z1124,Z1124⟩,⟨(R Z1734 u33 33),(R (R Z6716 u68 68) u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2590 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z488,Z4792,Z488,Z488⟩,⟨Z1229,(R (R Z5634 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1948,(R (R (R Z6832 u44 44) u68 68) u108 108),Z1948,Z1948⟩,⟨(R u113 Z2939 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z682,Z4957,Z682,Z682⟩,⟨Z1393,Z6126,Z1393,Z1393⟩,⟨Z2170,Z7024,Z2170,Z2170⟩,⟨(R u127 Z3246 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z162,Z3615,Z162,Z162⟩,⟨Z1001,(R (R (R (R Z5218 u15 15) u56 56) u79 79) u120 120),Z1001,Z1001⟩,⟨(R u29 Z1508 29),(R Z6490 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u44 44) u64 64),Z7350,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z358,Z3861,Z358,Z358⟩,⟨Z1145,Z5367,Z1145,Z1145⟩,⟨Z1765,(R Z6743 u68 68),Z1765,Z1765⟩,⟨(R Z2651 u56 56),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z507,Z4827,Z507,Z507⟩,⟨(R u93 Z1281 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z6860 u68 68),Z1975,Z1975⟩,⟨Z2990,(R Z7626 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z791,(R (R Z5025 u56 56) u120 120),Z791,Z791⟩,⟨Z1415,Z6198,Z1415,Z1415⟩,⟨(R Z2214 u44 44),(R (R Z7081 u64 64) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3325,(R (R Z7778 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z924,Z5081,Z924,Z924⟩,⟨Z1441,(R Z6294 u80 80),Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z7148,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨Z1033,(R (R Z5256 u15 15) u79 79),Z1033,Z1033⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6586,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2523 49),(R Z7412 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,(R (R Z4747 u56 56) u120 120),Z383,Z383⟩,⟨Z1181,Z5464,Z1181,Z1181⟩,⟨Z1834,(R (R Z6788 u68 68) u80 80),Z1834,Z1834⟩,⟨Z2752,Z7516,Z2752,Z2752⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4904 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1341,(R Z5998 u68 68),Z1341,Z1341⟩,⟨Z2048,Z6896,Z2048,Z2048⟩,⟨(R Z3049 u124 124),Z7678,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u17 17),(R (R Z5144 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1469 29),(R (R Z6374 u44 44) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R Z7196 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z289,Z3738,Z289,Z289⟩,⟨Z1095,(R (R (R (R Z5303 u15 15) u56 56) u79 79) u120 120),Z1095,Z1095⟩,⟨Z1643,Z6658,Z1643,Z1643⟩,⟨(R u113 Z2556 113),(R Z7434 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,(R (R Z4773 u15 15) u79 79),Z455,Z455⟩,⟨Z1204,(R (R Z5573 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u109 Z1917 109),(R Z6812 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z7558,Z2787,Z2787⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4928 u15 15) u79 79),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1360,Z6078,Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z6977,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,(R (R Z5201 u15 15) u79 79),Z989,Z989⟩,⟨(R u93 Z1493 93),Z6438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z7290,Z2382,Z2382⟩⟩,⟨⟨Z332,Z3799,Z332,Z332⟩,⟨Z1131,Z5338,Z1131,Z1131⟩,⟨Z1749,(R Z6720 u68 68),Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z495,Z4800,Z495,Z495⟩,⟨Z1235,(R (R Z5689 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1956,(R Z6840 u68 68),Z1956,Z1956⟩,⟨(R u60 Z2949 60),(R Z7604 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z695,Z4980,Z695,Z695⟩,⟨Z1401,(R (R Z6142 u44 44) u108 108),Z1401,Z1401⟩,⟨Z2182,(R Z7053 u80 80),Z2182,Z2182⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z166,Z3619,Z166,Z166⟩,⟨Z1005,(R (R Z5226 u15 15) u79 79),Z1005,Z1005⟩,⟨(R u93 Z1528 93),(R (R Z6506 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z7375,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z362,Z3873,Z362,Z362⟩,⟨Z1149,(R (R Z5386 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1800,(R Z6754 u68 68),Z1800,Z1800⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7480 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z511,Z4838,Z511,Z511⟩,⟨(R u93 Z1293 93),Z5883,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),(R (R (R Z6865 u44 44) u68 68) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2994 u124 124),(R (R Z7645 u44 44) u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z795,(R (R Z5057 u15 15) u79 79),Z795,Z795⟩,⟨Z1419,Z6218,Z1419,Z1419⟩,⟨Z2232,(R (R Z7100 u44 44) u108 108),Z2232,Z2232⟩,⟨Z3337,(R Z7790 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3452,Z7840,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z930 u81 81),Z5089,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1447,(R Z6310 u80 80),Z1447,Z1447⟩,⟨(R u109 Z2318 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨(R Z1039 u68 68),(R (R (R (R Z5264 u15 15) u56 56) u79 79) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1606,(R (R Z6602 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R Z7417 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4753,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1187,Z5475,Z1187,Z1187⟩,⟨Z1847,(R Z6793 u68 68),Z1847,Z1847⟩,⟨Z2768,(R (R Z7532 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z568,Z4910,Z568,Z568⟩,⟨Z1347,Z6030,Z1347,Z1347⟩,⟨Z2071,(R Z6934 u80 80),Z2071,Z2071⟩,⟨(R u60 Z3067 60),Z7692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z5161 u56 56) u120 120),Z969,Z969⟩,⟨(R u29 Z1474 29),Z6390,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R (R Z7231 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z293,Z3758,Z293,Z293⟩,⟨Z1108,Z5316,Z1108,Z1108⟩,⟨Z1654,Z6677,Z1654,Z1654⟩,⟨Z2575,(R Z7438 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z466,(R (R Z4779 u15 15) u79 79),Z466,Z466⟩,⟨Z1212,Z5601,Z1212,Z1212⟩,⟨Z1930,(R Z6818 u68 68),Z1930,Z1930⟩,⟨(R (R Z2836 u103 103) u120 120),Z7573,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4935 u15 15) u79 79),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1380,Z6094,Z1380,Z1380⟩,⟨(R Z2133 u97 97),(R (R Z6994 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3206 u125 125),Z7738,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,(R (R Z5208 u15 15) u79 79),Z993,Z993⟩,⟨Z1500,Z6454,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R Z7299 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3813,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1137,Z5347,Z1137,Z1137⟩,⟨Z1755,(R Z6726 u68 68),Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z7464 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z499,Z4806,Z499,Z499⟩,⟨Z1244,(R (R Z5734 u56 56) u120 120),Z1244,Z1244⟩,⟨Z1965,(R Z6848 u68 68),Z1965,Z1965⟩,⟨(R u60 Z2959 60),(R (R Z7612 u44 44) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4998 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1407,Z6162,Z1407,Z1407⟩,⟨(R Z2186 u108 108),(R Z7070 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3294 127),(R (R Z7769 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,(R (R Z5235 u15 15) u79 79),Z1009,Z1009⟩,⟨(R u93 Z1532 93),(R Z6530 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7382 u44 44) u64 64) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z366,Z3877,Z366,Z366⟩,⟨Z1158,(R (R Z5404 u56 56) u120 120),Z1158,Z1158⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6761 u68 68),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7490,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z541,Z4850,Z541,Z541⟩,⟨Z1321,Z5939,Z1321,Z1321⟩,⟨(R u39 Z1996 39),(R Z6869 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2999,(R (R Z7660 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z802 u15 15),(R (R Z5062 u15 15) u79 79),(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u60 Z1423 60),Z6242,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2238 u108 108),Z7112,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3353,(R (R Z7799 u44 44) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z934 u81 81),(R (R Z5111 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1456,(R Z6326 u80 80),Z1456,Z1456⟩,⟨(R u109 Z2324 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z281,Z3713,Z281,Z281⟩,⟨(R u29 Z1057 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1628 u64 64),Z6622,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4761,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1196,Z5492,Z1196,Z1196⟩,⟨(R Z1867 u68 68),(R Z6800 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2778,(R (R Z7547 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z576,(R (R Z4917 u56 56) u120 120),Z576,Z576⟩,⟨Z1352,Z6046,Z1352,Z1352⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6941 u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7704 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R (R Z5188 u56 56) u120 120),Z979,Z979⟩,⟨(R u29 Z1483 29),Z6402,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z7254,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z297,Z3762,Z297,Z297⟩,⟨Z1117,Z5321,Z1117,Z1117⟩,⟨(R Z1658 u80 80),Z6702,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z476,Z4785,Z476,Z476⟩,⟨Z1222,Z5610,Z1222,Z1222⟩,⟨Z1940,(R Z6824 u68 68),Z1940,Z1940⟩,⟨(R u113 Z2927 113),Z7582,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4945,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1388,(R Z6110 u80 80),Z1388,Z1388⟩,⟨(R Z2158 u44 44),(R (R Z7016 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3242 127),Z7743,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z158,Z3593,Z158,Z158⟩,⟨Z997,(R (R Z5213 u15 15) u79 79),Z997,Z997⟩,⟨(R u29 Z1504 29),Z6470,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2450,(R (R Z7325 u44 44) u108 108),Z2450,Z2450⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨Z1141,(R (R Z5359 u56 56) u120 120),Z1141,Z1141⟩,⟨(R Z1760 u97 97),(R Z6737 u68 68),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2626,(R (R (R Z7469 u44 44) u80 80) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z503,Z4816,Z503,Z503⟩,⟨(R Z1252 u120 120),(R (R Z5757 u56 56) u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1971,(R (R (R Z6856 u44 44) u68 68) u108 108),Z1971,Z1971⟩,⟨Z2978,Z7618,Z2978,Z2978⟩⟩,⟨⟨Z722,(R (R Z5008 u56 56) u120 120),Z722,Z722⟩,⟨Z1411,Z6182,Z1411,Z1411⟩,⟨Z2204,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2204,Z2204⟩,⟨Z3317,Z7773,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1017,(R (R Z5241 u15 15) u79 79),Z1017,Z1017⟩,⟨(R u93 Z1536 93),Z6546,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R Z7400 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z370,Z4733,Z370,Z370⟩,⟨Z1167,Z5422,Z1167,Z1167⟩,⟨Z1819,(R (R Z6780 u68 68) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z7498,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z4857,Z548,Z548⟩,⟨Z1328,(R Z5966 u68 68),Z1328,Z1328⟩,⟨(R u39 Z2031 39),(R (R Z6877 u64 64) u68 68),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z3009 60),(R (R Z7667 u44 44) u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z905 u17 17),(R (R (R (R Z5069 u15 15) u56 56) u79 79) u120 120),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1427,Z6258,Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R (R Z7121 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3370,Z7809,Z3370,Z3370⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3397,(R (R Z7824 u44 44) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z921,Z5077,Z921,Z921⟩,⟨(R u60 Z1432 60),Z6282,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),(R Z7144 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z256,Z3674,Z256,Z256⟩,⟨Z1026,(R (R Z5251 u15 15) u79 79),Z1026,Z1026⟩,⟨(R u29 Z1564 29),Z6570,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7407 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z378,Z4742,Z378,Z378⟩,⟨Z1178,Z5445,Z1178,Z1178⟩,⟨Z1828,(R (R Z6785 u68 68) u80 80),Z1828,Z1828⟩,⟨(R Z2731 u125 125),Z7509,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z561 u79 79),Z4887,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1335,(R Z5986 u68 68),Z1335,Z1335⟩,⟨(R u39 Z2039 39),Z6890,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u127 Z3043 127),(R (R (R Z7672 u44 44) u64 64) u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z957 u17 17),Z5138,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1464 u124 124),Z6358,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2331 45),(R Z7193 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨(R u93 Z1083 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1637,(R (R Z6638 u44 44) u108 108),Z1637,Z1637⟩,⟨(R u113 Z2553 113),(R Z7429 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4770 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,(R (R Z5538 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6807 u68 68),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2783 u120 120),Z7552,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4924 u15 15) u79 79),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1357,Z6066,Z1357,Z1357⟩,⟨(R Z2107 u33 33),Z6971,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3179 u64 64),(R (R Z7713 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u81 81),(R (R Z5197 u15 15) u79 79),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1489 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R Z7275 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u39 Z319 39),Z3774,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1125,Z5329,Z1125,Z1125⟩,⟨(R Z1735 u33 33),(R Z6717 u68 68),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2591 49),(R Z7453 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z489,(R (R Z4795 u56 56) u120 120),Z489,Z489⟩,⟨Z1230,(R (R Z5648 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1951,(R Z6833 u68 68),Z1951,Z1951⟩,⟨(R Z2942 u125 125),Z7592,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z692,(R (R Z4962 u56 56) u120 120),Z692,Z692⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨Z2171,Z7028,Z2171,Z2171⟩,⟨(R u127 Z3254 127),(R (R Z7750 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z163,Z3616,Z163,Z163⟩,⟨Z1002,(R (R Z5220 u15 15) u79 79),Z1002,Z1002⟩,⟨(R u29 Z1509 29),Z6494,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7351,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z359,Z3864,Z359,Z359⟩,⟨Z1146,(R (R Z5369 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u39 Z1770 39),(R Z6745 u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2664,(R Z7475 u80 80),Z2664,Z2664⟩⟩,⟨⟨Z508,Z4831,Z508,Z508⟩,⟨(R u93 Z1286 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R Z6861 u68 68),Z1976,Z1976⟩,⟨Z2991,Z7637,Z2991,Z2991⟩⟩,⟨⟨Z792,(R (R Z5038 u56 56) u120 120),Z792,Z792⟩,⟨Z1416,Z6202,Z1416,Z1416⟩,⟨Z2229,Z7085,Z2229,Z2229⟩,⟨Z3328,(R (R Z7779 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R Z7830 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z926,Z5083,Z926,Z926⟩,⟨Z1442,(R Z6298 u80 80),Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z7149,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z265,Z3682,Z265,Z265⟩,⟨(R Z1036 u68 68),(R (R Z5259 u15 15) u79 79),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u93 Z1590 93),Z6590,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z7413 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z389,Z4749,Z389,Z389⟩,⟨Z1183,Z5466,Z1183,Z1183⟩,⟨Z1837,(R (R Z6789 u68 68) u80 80),Z1837,Z1837⟩,⟨Z2754,Z7517,Z2754,Z2754⟩⟩,⟨⟨Z565,Z4905,Z565,Z565⟩,⟨Z1343,(R (R (R Z6002 u44 44) u68 68) u108 108),Z1343,Z1343⟩,⟨(R Z2056 u56 56),(R Z6902 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u60 Z3054 60),Z7679,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z962 u17 17),Z5148,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1471 29),Z6378,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z290,Z3739,Z290,Z290⟩,⟨Z1096,(R (R (R (R Z5308 u15 15) u56 56) u79 79) u120 120),Z1096,Z1096⟩,⟨Z1645,Z6662,Z1645,Z1645⟩,⟨(R u113 Z2557 113),(R Z7435 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,(R (R Z4774 u15 15) u79 79),Z459,Z459⟩,⟨Z1206,(R (R Z5582 u56 56) u120 120),Z1206,Z1206⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6813 u68 68),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u39 Z2806 39),Z7567,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4930 u15 15) u79 79),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1368,Z6082,Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6979,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3183,Z7718,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,(R (R Z5202 u15 15) u79 79),Z990,Z990⟩,⟨(R u93 Z1494 93),Z6442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z7291 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3800,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1132,Z5340,Z1132,Z1132⟩,⟨Z1750,(R Z6723 u68 68),Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z496,Z4802,Z496,Z496⟩,⟨Z1238,(R (R Z5703 u56 56) u120 120),Z1238,Z1238⟩,⟨Z1960,(R (R (R Z6841 u44 44) u68 68) u108 108),Z1960,Z1960⟩,⟨(R u60 Z2950 60),(R (R Z7605 u44 44) u108 108),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z696,Z4981,Z696,Z696⟩,⟨Z1402,Z6146,Z1402,Z1402⟩,⟨(R Z2183 u108 108),Z7058,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7760,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z167,Z3620,Z167,Z167⟩,⟨Z1006,(R (R Z5228 u15 15) u79 79),Z1006,Z1006⟩,⟨(R u93 Z1529 93),Z6510,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7378 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z363,Z3874,Z363,Z363⟩,⟨Z1153,Z5398,Z1153,Z1153⟩,⟨Z1811,(R Z6755 u68 68),Z1811,Z1811⟩,⟨(R Z2677 u120 120),(R (R Z7482 u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,Z4840,Z512,Z512⟩,⟨(R u93 Z1299 93),Z5903,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1987 39),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2995 u124 124),Z7649,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z796,(R (R Z5058 u15 15) u79 79),Z796,Z796⟩,⟨(R u60 Z1420 60),Z6222,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z7107,Z2235,Z2235⟩,⟨Z3339,(R Z7795 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,(R Z7847 u64 64),Z35⟩,⟨(R Z931 u81 81),Z5092,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1450,(R Z6314 u80 80),Z1450,Z1450⟩,⟨(R u109 Z2319 109),(R (R Z7153 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z275,Z3706,Z275,Z275⟩,⟨(R Z1040 u68 68),(R (R Z5266 u15 15) u79 79),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1620,Z6606,Z1620,Z1620⟩,⟨(R u49 Z2529 49),(R Z7419 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z402 u68 68),Z4755,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1190,(R (R Z5477 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1850,(R Z6794 u68 68),Z1850,Z1850⟩,⟨Z2769,(R Z7538 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z570,Z4911,Z570,Z570⟩,⟨Z1348,Z6034,Z1348,Z1348⟩,⟨Z2074,(R Z6936 u80 80),Z2074,Z2074⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7696 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R (R Z5174 u56 56) u120 120),Z970,Z970⟩,⟨(R u29 Z1475 29),Z6394,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),(R (R Z7241 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z294,Z3759,Z294,Z294⟩,⟨Z1111,Z5317,Z1111,Z1111⟩,⟨(R Z1655 u80 80),Z6690,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,(R (R (R (R Z4780 u15 15) u56 56) u79 79) u120 120),Z471,Z471⟩,⟨Z1213,(R (R Z5604 u56 56) u120 120),Z1213,Z1213⟩,⟨Z1931,(R Z6821 u68 68),Z1931,Z1931⟩,⟨Z2893,Z7575,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4939,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1381,(R Z6098 u64 64),Z1381,Z1381⟩,⟨Z2136,Z7001,Z2136,Z2136⟩,⟨(R Z3207 u125 125),(R Z7740 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z994,(R (R Z5209 u15 15) u79 79),Z994,Z994⟩,⟨(R u29 Z1501 29),Z6458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3816,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1138,Z5350,Z1138,Z1138⟩,⟨Z1756,(R Z6728 u68 68),Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z7465 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z500,(R (R Z4809 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1249 u120 120),Z5736,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1966,(R (R (R Z6849 u44 44) u68 68) u108 108),Z1966,Z1966⟩,⟨(R u60 Z2961 60),(R (R Z7614 u44 44) u108 108),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z719 u80 80),Z5002,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1408,Z6170,Z1408,Z1408⟩,⟨Z2187,(R Z7071 u80 80),Z2187,Z2187⟩,⟨(R u127 Z3300 127),Z7770,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1013,(R (R Z5236 u15 15) u79 79),Z1013,Z1013⟩,⟨(R u93 Z1533 93),Z6534,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7385,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z367,Z3878,Z367,Z367⟩,⟨Z1160,(R (R Z5408 u56 56) u120 120),Z1160,Z1160⟩,⟨(R Z1815 u97 97),(R (R (R Z6772 u44 44) u68 68) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2681,(R (R Z7494 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z542,Z4852,Z542,Z542⟩,⟨Z1322,(R Z5954 u68 68),Z1322,Z1322⟩,⟨(R u39 Z1998 39),(R Z6871 u68 68),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u60 Z3002 60),Z7661,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z883,(R (R Z5064 u15 15) u79 79),Z883,Z883⟩,⟨Z1424,Z6246,Z1424,Z1424⟩,⟨(R Z2239 u108 108),Z7113,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3357,(R (R Z7800 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3471,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z5117,Z936,Z936⟩,⟨Z1460,(R Z6334 u80 80),Z1460,Z1460⟩,⟨(R u109 Z2326 109),Z7160,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z282,Z3715,Z282,Z282⟩,⟨(R u93 Z1070 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1629 u64 64),(R Z6626 u64 64),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),(R Z7423 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1197,(R (R Z5495 u56 56) u120 120),Z1197,Z1197⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6801 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2779,(R (R Z7548 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z577,Z4919,Z577,Z577⟩,⟨Z1353,Z6050,Z1353,Z1353⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6942 u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7705 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R (R Z5193 u15 15) u79 79),Z980,Z980⟩,⟨(R u93 Z1484 93),Z6406,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z7257,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z298,Z3763,Z298,Z298⟩,⟨Z1119,Z5322,Z1119,Z1119⟩,⟨Z1712,(R Z6706 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z7447 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z4788,Z478,Z478⟩,⟨(R Z1224 u56 56),(R (R Z5621 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1943,(R Z6826 u68 68),Z1943,Z1943⟩,⟨(R u113 Z2928 113),Z7583,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4948 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1389,Z6114,Z1389,Z1389⟩,⟨(R Z2159 u44 44),(R (R Z7017 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3243 127),Z7745,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨Z159,Z3595,Z159,Z159⟩,⟨Z998,(R (R Z5215 u15 15) u79 79),Z998,Z998⟩,⟨(R u29 Z1505 29),Z6478,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7336 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z355,Z3855,Z355,Z355⟩,⟨Z1142,Z5363,Z1142,Z1142⟩,⟨(R Z1761 u97 97),(R Z6740 u68 68),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2628,(R (R (R Z7470 u44 44) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z504,Z4817,Z504,Z504⟩,⟨(R Z1253 u120 120),(R (R Z5770 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1972,(R Z6857 u68 68),Z1972,Z1972⟩,⟨Z2979,Z7620,Z2979,Z2979⟩⟩,⟨⟨Z788,Z5014,Z788,Z788⟩,⟨Z1412,Z6186,Z1412,Z1412⟩,⟨Z2209,(R Z7077 u80 80),Z2209,Z2209⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3649,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1019,(R (R (R (R Z5243 u15 15) u56 56) u79 79) u120 120),Z1019,Z1019⟩,⟨Z1552,Z6554,Z1552,Z1552⟩,⟨(R u113 Z2507 113),(R Z7401 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z371,(R (R Z4734 u15 15) u79 79),Z371,Z371⟩,⟨Z1169,(R (R Z5427 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1821,(R (R Z6781 u68 68) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z7500 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z554,Z4859,Z554,Z554⟩,⟨Z1329,(R (R Z5970 u68 68) u80 80),Z1329,Z1329⟩,⟨(R u39 Z2032 39),(R (R Z6880 u64 64) u68 68),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3025 u63 63),(R (R Z7668 u44 44) u108 108),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5071 u15 15) u79 79),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u60 Z1428 60),Z6262,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2298 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,(R (R Z7818 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R (R Z7825 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z922,Z5078,Z922,Z922⟩,⟨(R u60 Z1433 60),Z6286,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2306 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z261,Z3675,Z261,Z261⟩,⟨Z1028,(R (R Z5252 u15 15) u79 79),Z1028,Z1028⟩,⟨(R u93 Z1580 93),(R (R Z6574 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7410 u64 64) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z379,Z4744,Z379,Z379⟩,⟨Z1179,(R (R Z5450 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1830,(R (R (R (R Z6786 u44 44) u68 68) u80 80) u108 108),Z1830,Z1830⟩,⟨Z2734,(R Z7511 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z562,(R (R Z4890 u56 56) u120 120),Z562,Z562⟩,⟨Z1336,(R Z5990 u68 68),Z1336,Z1336⟩,⟨Z2041,Z6893,Z2041,Z2041⟩,⟨(R u127 Z3044 127),Z7675,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z958 u17 17),Z5141,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1465 u124 124),Z6362,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2332 45),(R Z7194 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z287,Z3735,Z287,Z287⟩,⟨(R u93 Z1088 93),(R (R (R (R Z5299 u15 15) u56 56) u79 79) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1639,(R (R Z6642 u44 44) u108 108),Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R Z7431 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4771 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1202,(R (R Z5555 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u109 Z1905 109),(R Z6810 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u120 120),Z7554,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4925 u15 15) u79 79),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z6974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3180 u64 64),(R (R Z7715 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3550,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u81 81),(R (R Z5198 u15 15) u79 79),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1490 93),Z6426,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z321 u15 15),Z3793,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1127,Z5333,Z1127,Z1127⟩,⟨(R Z1736 u33 33),(R Z6718 u68 68),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2602 113),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z491,Z4797,Z491,Z491⟩,⟨Z1232,Z5653,Z1232,Z1232⟩,⟨Z1953,(R Z6834 u68 68),Z1953,Z1953⟩,⟨Z2946,Z7597,Z2946,Z2946⟩⟩,⟨⟨Z693,Z4967,Z693,Z693⟩,⟨Z1395,Z6134,Z1395,Z1395⟩,⟨Z2179,(R Z7030 u64 64),Z2179,Z2179⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7751 u44 44) u108 108),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3617,Z164,Z164⟩,⟨Z1003,(R (R Z5223 u15 15) u79 79),Z1003,Z1003⟩,⟨(R u29 Z1510 29),Z6498,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,(R (R Z7355 u44 44) u108 108),Z2469,Z2469⟩⟩,⟨⟨Z360,Z3866,Z360,Z360⟩,⟨Z1147,Z5373,Z1147,Z1147⟩,⟨(R Z1789 u33 33),(R Z6746 u68 68),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2670,(R (R Z7478 u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z509,(R (R Z4834 u56 56) u120 120),Z509,Z509⟩,⟨(R u93 Z1287 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1982 39),(R (R (R Z6863 u44 44) u68 68) u108 108),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2992,(R Z7642 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z793,(R (R Z5043 u56 56) u120 120),Z793,Z793⟩,⟨(R u60 Z1417 60),(R (R Z6206 u44 44) u108 108),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2230,(R (R Z7088 u44 44) u108 108),Z2230,Z2230⟩,⟨Z3333,(R (R Z7780 u44 44) u108 108),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z25 65)⟩,⟨Z927,(R (R Z5084 u56 56) u120 120),Z927,Z927⟩,⟨Z1444,(R Z6302 u80 80),Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z7150,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z267,Z3684,Z267,Z267⟩,⟨Z1037,(R (R Z5261 u15 15) u79 79),Z1037,Z1037⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6594,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2525 49),(R Z7415 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z395,(R (R Z4751 u15 15) u79 79),Z395,Z395⟩,⟨Z1184,(R (R Z5469 u56 56) u120 120),Z1184,Z1184⟩,⟨(R Z1840 u44 44),(R (R Z6790 u68 68) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2757 u56 56),(R (R Z7524 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z566,Z4906,Z566,Z566⟩,⟨Z1344,(R Z6006 u68 68),Z1344,Z1344⟩,⟨Z2067,(R (R Z6925 u44 44) u108 108),Z2067,Z2067⟩,⟨(R u60 Z3056 60),Z7689,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,Z5150,Z967,Z967⟩,⟨(R u29 Z1472 29),Z6382,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),Z7212,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z291,Z3741,Z291,Z291⟩,⟨Z1102,Z5313,Z1102,Z1102⟩,⟨Z1650,Z6666,Z1650,Z1650⟩,⟨(R u113 Z2558 113),(R Z7436 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z460,(R (R Z4775 u15 15) u79 79),Z460,Z460⟩,⟨Z1207,Z5587,Z1207,Z1207⟩,⟨Z1924,(R Z6815 u68 68),Z1924,Z1924⟩,⟨(R u127 Z2828 127),(R (R Z7571 u44 44) u108 108),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4932 u15 15) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1369,Z6086,Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z6984,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3195,Z7733,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,(R (R (R (R Z5204 u15 15) u56 56) u79 79) u120 120),Z991,Z991⟩,⟨(R u93 Z1496 93),(R Z6446 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7295 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3810,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1133,Z5341,Z1133,Z1133⟩,⟨Z1751,(R (R (R Z6724 u44 44) u68 68) u108 108),Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R Z7462 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z497,Z4803,Z497,Z497⟩,⟨Z1239,(R (R Z5713 u56 56) u120 120),Z1239,Z1239⟩,⟨Z1962,(R Z6845 u68 68),Z1962,Z1962⟩,⟨(R u60 Z2957 60),Z7609,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z714,Z4991,Z714,Z714⟩,⟨Z1404,Z6154,Z1404,Z1404⟩,⟨(R Z2184 u108 108),Z7060,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7762 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3632,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1007,(R (R Z5229 u15 15) u79 79),Z1007,Z1007⟩,⟨(R u93 Z1530 93),Z6518,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7380 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z364,Z3875,Z364,Z364⟩,⟨Z1154,(R (R Z5399 u56 56) u120 120),Z1154,Z1154⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6756 u68 68),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2678 u124 124),(R (R Z7487 u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z522,(R (R Z4845 u56 56) u120 120),Z522,Z522⟩,⟨(R Z1304 u81 81),Z5907,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1989 39),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2996 u124 124),Z7652,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z797,(R (R Z5060 u15 15) u79 79),Z797,Z797⟩,⟨Z1421,(R Z6234 u80 80),Z1421,Z1421⟩,⟨(R Z2236 u108 108),Z7110,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3351,(R (R Z7797 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u81 81),Z5093,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1451,(R Z6318 u80 80),Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z276,Z3708,Z276,Z276⟩,⟨(R Z1041 u68 68),(R (R Z5268 u15 15) u79 79),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1623,Z6614,Z1623,Z1623⟩,⟨(R u49 Z2530 49),(R Z7420 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4757,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1193,Z5479,Z1193,Z1193⟩,⟨Z1856,(R Z6795 u68 68),Z1856,Z1856⟩,⟨Z2770,(R (R Z7539 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z571,Z4912,Z571,Z571⟩,⟨Z1349,Z6038,Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6938 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7697,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3515,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z971,Z5176,Z971,Z971⟩,⟨(R u29 Z1476 29),(R Z6398 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),Z7248,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z295,Z3760,Z295,Z295⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨(R Z1656 u80 80),Z6694,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),(R Z7444 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z472,(R (R Z4782 u15 15) u79 79),Z472,Z472⟩,⟨Z1215,Z5606,Z1215,Z1215⟩,⟨Z1936,(R (R (R Z6822 u44 44) u68 68) u108 108),Z1936,Z1936⟩,⟨(R u49 Z2895 49),Z7580,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4940,Z618,Z618⟩,⟨Z1382,Z6102,Z1382,Z1382⟩,⟨Z2156,(R (R Z7002 u44 44) u108 108),Z2156,Z2156⟩,⟨(R Z3208 u125 125),(R (R Z7741 u44 44) u108 108),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3589,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z995,(R (R Z5210 u15 15) u79 79),Z995,Z995⟩,⟨(R u29 Z1502 29),Z6462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7306 u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3823,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1139,Z5352,Z1139,Z1139⟩,⟨Z1758,(R (R Z6733 u68 68) u80 80),Z1758,Z1758⟩,⟨(R u113 Z2616 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z501,Z4814,Z501,Z501⟩,⟨(R Z1250 u120 120),(R (R Z5739 u56 56) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1967,(R Z6853 u68 68),Z1967,Z1967⟩,⟨(R u60 Z2962 60),(R (R Z7615 u44 44) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z720 u80 80),Z5005,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1409,(R Z6174 u80 80),Z1409,Z1409⟩,⟨(R Z2188 u108 108),(R Z7072 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3306,Z7771,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1015,(R (R Z5238 u15 15) u79 79),Z1015,Z1015⟩,⟨(R u93 Z1534 93),Z6538,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z7398 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z368,Z3879,Z368,Z368⟩,⟨Z1161,(R (R Z5413 u56 56) u120 120),Z1161,Z1161⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6778 u64 64) u68 68),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z7495,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,Z4854,Z546,Z546⟩,⟨Z1323,(R Z5958 u68 68),Z1323,Z1323⟩,⟨(R u39 Z2001 39),(R (R Z6873 u64 64) u68 68),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u60 Z3003 60),Z7662,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z894,(R (R Z5066 u15 15) u79 79),Z894,Z894⟩,⟨Z1425,Z6250,Z1425,Z1425⟩,⟨(R Z2240 u108 108),Z7115,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3359,(R (R Z7801 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,(R (R Z5123 u56 56) u120 120),Z941,Z941⟩,⟨(R Z1461 u124 124),(R (R Z6346 u64 64) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7181 u44 44) u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z283,Z3716,Z283,Z283⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5281 u15 15) u56 56) u79 79) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1630 u64 64),(R (R Z6630 u44 44) u108 108),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2550 113),(R Z7426 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4764 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1198,Z5501,Z1198,Z1198⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6803 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2780,(R (R Z7549 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z579,(R (R Z4921 u15 15) u79 79),Z579,Z579⟩,⟨Z1354,Z6054,Z1354,Z1354⟩,⟨(R Z2082 u120 120),(R Z6943 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7709,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,(R (R Z5194 u15 15) u79 79),Z981,Z981⟩,⟨(R u93 Z1485 93),Z6410,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R (R Z7258 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z299,Z3764,Z299,Z299⟩,⟨Z1120,(R (R Z5323 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1723,(R Z6710 u64 64),Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R Z7448 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z483,Z4789,Z483,Z483⟩,⟨(R Z1226 u56 56),Z5623,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1945,(R (R Z6828 u64 64) u68 68),Z1945,Z1945⟩,⟨(R u113 Z2933 113),Z7586,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4950,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1390,Z6118,Z1390,Z1390⟩,⟨Z2161,(R (R Z7019 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u127 Z3244 127),Z7746,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z160,Z3613,Z160,Z160⟩,⟨Z999,(R (R Z5216 u15 15) u79 79),Z999,Z999⟩,⟨(R u29 Z1506 29),Z6482,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z7345,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z356,Z3859,Z356,Z356⟩,⟨Z1143,Z5364,Z1143,Z1143⟩,⟨(R Z1762 u97 97),(R (R (R Z6741 u44 44) u68 68) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u60 Z2636 60),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z505,(R (R Z4822 u56 56) u120 120),Z505,Z505⟩,⟨Z1254,(R (R Z5779 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1973,(R Z6858 u68 68),Z1973,Z1973⟩,⟨Z2982,(R Z7622 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z789,(R (R Z5017 u56 56) u120 120),Z789,Z789⟩,⟨Z1413,Z6190,Z1413,Z1413⟩,⟨(R Z2210 u44 44),(R Z7078 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R (R Z7776 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z244,Z3660,Z244,Z244⟩,⟨Z1020,(R (R Z5245 u15 15) u79 79),Z1020,Z1020⟩,⟨Z1553,Z6558,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z372,Z4738,Z372,Z372⟩,⟨Z1170,Z5432,Z1170,Z1170⟩,⟨Z1822,(R (R Z6782 u68 68) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R (R Z7505 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z558,(R (R Z4864 u56 56) u120 120),Z558,Z558⟩,⟨Z1330,(R Z5974 u68 68),Z1330,Z1330⟩,⟨(R u39 Z2034 39),(R (R Z6882 u64 64) u68 68),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u127 Z3037 127),(R (R Z7669 u44 44) u108 108),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z907 u17 17),Z5073,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u60 Z1429 60),(R (R Z6266 u44 44) u108 108),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2300 45),Z7132,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3375,(R (R Z7820 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36078 ok36078)
