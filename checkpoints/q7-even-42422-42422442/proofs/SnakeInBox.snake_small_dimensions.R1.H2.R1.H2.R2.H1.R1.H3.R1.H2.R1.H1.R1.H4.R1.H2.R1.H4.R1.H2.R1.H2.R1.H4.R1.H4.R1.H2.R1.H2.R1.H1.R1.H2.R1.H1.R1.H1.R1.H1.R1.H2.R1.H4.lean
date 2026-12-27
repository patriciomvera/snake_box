import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 7084306414808068325404) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 9127813128) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 90170020102166) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 86866653675550) (lf 101716168335525) (lf 101716168335525)) (node (lf 126457193447558) (lf 891797948437413910) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257831) (lf 127556637229126) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 95662612267043) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 100067101294636) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327403610133) (lf 1044936279022436408) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 7305793459875714990136) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551489900678) (lf 15033720928) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 864791189114060854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764505) (lf 7969885227341442498568) (lf 119311441764505) (lf 119311441764505)) (lf 3326231))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 819740899189112860) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 738675560435449868) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 8707800033984021921814) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 10939990040) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 774711499985092648) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 13288824902) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 130857453863016) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 864791188308672547) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 7896161321232462676012) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 1071965573368102982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7047159865) (lf 7969930296323065118788) (lf 7047159865) (lf 7047159865))) (node (node (lf 84122774184073) (lf 7084261376612771282968) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 954868679756546112) (lf 4362543145) (lf 4362543145)) (node (lf 1007699) (lf 90169349013516) (lf 1007699) (lf 1007699)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 10469621788) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 10403037198) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 118758396592166) (lf 7852597349) (lf 7852597349))) (node (node (lf 11611119757) (lf 107212987547678) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416805) (lf 7822284270745919422504) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 882795697320525860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 1153040262869221412) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822122132367603810436) (lf 12885450816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 11677532206) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1108013062084804712) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248821441) (lf 1153035867104346182) (lf 17248821441) (lf 17248821441))) (node (node (lf 237595) (lf 6641611576436974796824) (lf 237595) (lf 237595)) (node (lf 864792845495894168) (lf 116553870327880) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321693) (lf 1153035863212032012) (lf 6510321693) (lf 6510321693)) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061863) (lf 8264925058224903012382) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 85222083657748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 129754720993336) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 94568939323436) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060943) (lf 123156577386536) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 1071947981182058534) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462165712) (lf 1153052357631524902) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 87421443301511) (lf 123158389325900) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 135249057988616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 8781695132953935151192) (lf 3260681) (lf 3260681))) (node (node (lf 990895282651873428) (lf 963853888912982040) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 14227767374) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 1153052356020912142) (lf 6375989279) (lf 6375989279)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 1548461) (lf 828747552714588168) (lf 1548461) (lf 1548461)) (node (lf 9445746397716005191888) (lf 108861718052886) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 79791760605869319544422404) (lf 774708756306296856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 1008893184392658974) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 1071941933532561430) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 17181491270) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 95668451000366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369129474381430824) (lf 105564659515436) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 102762974726248130400632852) (lf 891820488761327684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259766) (lf 9076689898154307928120) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759301653) (lf 6198808653873847435288) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 963870381587398710) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638552) (lf 8560226073697495678984) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 864776895194464284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 882790748511567884) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1153056754604359702) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 107212853280796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 783718699374067752) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 14496784472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 17181802604) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 12214255651) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 810743595270570030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 972891879123910736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007731) (lf 8560262135479863541828) (lf 1007731) (lf 1007731))) (node (node (lf 119307280507017) (lf 86871619387416) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 105558351380544) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 114358605185036) (lf 1810643) (lf 1810643)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 117658213859356) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 882790748645785614) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 17181229094) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750411) (lf 774711505823563816) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238059478307651620) (lf 92364077596712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1062939682415673380) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936173) (lf 1107976775717486630) (lf 17248936173) (lf 17248936173))) (node (node (lf 7822230220957885309060) (lf 13086867528) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 11677581358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1108016360619688046) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 1153049061244076102) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 7084360455804573614104) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 14227767368) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 107761669537806) (lf 15101305045) (lf 15101305045)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 810734799580200990) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276495052932) (lf 936833944576983060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 17181376568) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026924173) (lf 107213927055404) (lf 14026924173) (lf 14026924173)) (node (lf 91276186993368266130636814) (lf 783720898397323308) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 101165472088112) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 972878680487821360) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879239) (lf 116561319460942) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669491) (lf 963869282075738164) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 7674593206973476683784) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 1153056759033544792) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850382935736334) (lf 7896161310237346398232) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 123159530176596) (lf 1400987) (lf 1400987)) (node (lf 123160269340830) (lf 135249863294996) (lf 123160269340830) (lf 123160269340830)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 783712101901647900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 1044920334828765192) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564909264) (lf 6789140491931134230550) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11342520455) (lf 864780748853870616) (lf 11342520455) (lf 11342520455)) (node (lf 128104447385737) (lf 7896161313535881281566) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 11141341222) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 130855843250256) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509587) (lf 11677491246) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282405043) (lf 11543314476) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1062957274601717828) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913385) (lf 8560262128882793775160) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759285257) (lf 702645109585575960) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 1008906378532208694) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 8707836055084459556872) (lf 778333) (lf 778333)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 85767007830044) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 1044920335097200652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 114360215797796) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 10940022812) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7822230227550390878248) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 15973179502) (lf 5302214667) (lf 5302214667)) (node (lf 15906726061) (lf 17181868148) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525703317) (lf 105564055601216) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 7896026214343152943150) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1107999867945271376) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443613405) (lf 8707908145663846449220) (lf 16443613405) (lf 16443613405))) (node (node (lf 119309428007061) (lf 8264898033328603856920) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 12885524544) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 17181016076) (lf 1827019) (lf 1827019)) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 92369580261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 1044920335231418382) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 15570108464) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 11275624488) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062952877763674276) (lf 11274879016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 91269867372582) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248936145) (lf 7969822193439333613606) (lf 17248936145) (lf 17248936145))) (node (node (lf 47832447000599) (lf 117660831105096) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 9127198728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 8781623070961850581072) (lf 3326211) (lf 3326211))) (node (node (lf 10478020865789331144716) (lf 100065759117336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007679) (lf 639052) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 135249460641806) (lf 14832803997) (lf 14832803997)) (lf 3506485))) (node (node (node (lf 10134610055) (lf 3309943) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 100066161770526) (lf 57727649128485) (lf 57727649128485)) (node (lf 56630687948871) (lf 1071941933398343700) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927751) (lf 127556503011396) (lf 7449927751) (lf 7449927751))) (node (node (lf 114358739894408) (lf 1008913530458210348) (lf 114358739894408) (lf 114358739894408)) (node (lf 855780147877691534) (lf 810742496161595436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 127553751547952) (lf 16309215443) (lf 16309215443)) (node (lf 16443662549) (lf 140750642249776) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145171) (lf 1597518) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 963869282075787316) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1153022668803866632) (lf 53332287332377) (lf 53332287332377)) (lf 3326223)) (node (node (lf 86441664369572064459407374) (lf 123155503644696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575901) (lf 107762542403652) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 7231952420594004721684) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 7896017197248293535772) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 698136016963354636) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 1107967979624464406) (lf 843843) (lf 843843))) (node (node (lf 92919001325701) (lf 107212584878104) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 123155906297886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 12349300792) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 129756868477016) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801155093) (lf 963869282075697204) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 11543347244) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 936857584546742342) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986815033) (lf 7674737355146901635140) (lf 7986815033) (lf 7986815033))) (node (node (lf 10330573028832560988180) (lf 85772107743256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543157) (lf 117659958689846) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 1153051256106614792) (lf 778315) (lf 778315)) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3440987) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 963856087936237596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 1107970729880502284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 17181212708) (lf 1990851) (lf 1990851))) (node (node (lf 11610988683) (lf 878296495940796446) (lf 11610988683) (lf 11610988683)) (node (lf 24741897609229) (lf 8264961092519480180776) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 2097307) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1044925280483147812) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 963875879145463872) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 95662612480046) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1071975468972752984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753327849660) (lf 1153056757691367492) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 972878684850667668) (lf 7084324427007554584600) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288604825) (lf 116561118134336) (lf 106115288604825) (lf 106115288604825)) (node (lf 999920077649821850) (lf 140746883989516) (lf 999920077649821850) (lf 999920077649821850)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663461) (lf 7895981169550786134046) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042086981) (lf 698140415546802196) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 2097200) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 783720897659125804) (lf 11745222795) (lf 11745222795)) (node (lf 1062952877763625100) (lf 963862685006020648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 1153035864956862502) (lf 17248886993) (lf 17248886993))) (node (node (lf 84023517546404981246148614) (lf 116553870311491) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 8264961099116549947444) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 114358336749576) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 1153049061915164752) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 963853888912949272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 14362001484) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 1153012773601722382) (lf 6510338127) (lf 6510338127)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 7896071241543333707806) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 747682760361295894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 135253084520516) (lf 6912794663) (lf 6912794663))) (node (node (lf 13959790728) (lf 13087637548) (lf 13959790728) (lf 13959790728)) (node (lf 1071961176664227982) (lf 7084369473998944649260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 17181138992) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443416757) (lf 1044953867785797680) (lf 16443416757) (lf 16443416757))) (node (node (lf 6715326495144419672198) (lf 14227767363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 116560312827956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 8560172030501967134728) (lf 53332287234073) (lf 53332287234073)) (lf 3162391)) (node (node (lf 999903581552459918) (lf 7895918118056491204636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 130852286586990) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 8707800032884510294036) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 756690504137375772) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 738675560167014408) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 91269531746326) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 10603790366) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 936833944711200790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 129755660517446) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 95668450983982) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 864785691287486508) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 1071957876786708536) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 8781532985775163473976) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 15033172035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 8265006136212335362102) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 8560181037701221892104) (lf 123709622509721) (lf 123709622509721)) (lf 3408153))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 7896026204447548293148) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 747682759690207244) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1153035863883120662) (lf 1925349) (lf 1925349))) (node (node (lf 5033271307) (lf 10201096216) (lf 5033271307) (lf 5033271307)) (node (lf 3154485291) (lf 774711500119310376) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 13288562758) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 135255500439656) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 107214598111286) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 116559775957036) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 1098987171132375110) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862694456) (lf 8560226106682844512324) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715094462613) (lf 711652309108768792) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 963875879145504832) (lf 4362543129) (lf 4362543129)) (node (lf 679963) (lf 9395634188) (lf 679963) (lf 679963)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 127005875314855) (lf 7896161312436369653788) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 738675560569667598) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 127554489745446) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 10940039198) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416781) (lf 7896071247040891846696) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 891802896575283236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 828753594659766310) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957885309074) (lf 13087801408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 11677564974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 1071986464089030764) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248821441) (lf 8560262136579375169606) (lf 17248821441) (lf 17248821441))) (node (node (lf 253979) (lf 7084333434206809341976) (lf 253979) (lf 253979)) (node (lf 864792845361676440) (lf 639048) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241820749) (lf 1153051256375050252) (lf 6241820749) (lf 6241820749)) (lf 3244337))) (node (node (node (lf 4764852231) (lf 3211631) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663433) (lf 95668115193886) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358554259650) (lf 828747553519894548) (lf 125358554259650) (lf 125358554259650)) (node (lf 15369543845) (lf 130854232637496) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 107213927022636) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 6641611587432091074604) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513254010252525640) (lf 1098969578946330662) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 140753327947984) (lf 1153056755678101542) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 100615985504407) (lf 1335372) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 17180983304) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 1153049062452035672) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 10201169944) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 14362001486) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 101165002326036) (lf 15101321431) (lf 15101321431)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 774704902915325980) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548445) (lf 882790748243132424) (lf 1548445) (lf 1548445)) (node (lf 1013431976714764496) (lf 134150485868566) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9740205152083657170950) (lf 783715955561054232) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128104447402121) (lf 10603823134) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 1098963531296833558) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 118761215164496) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 107214061289518) (lf 1220629) (lf 1220629)) (node (lf 1369129474381414440) (lf 94563100852268) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974708232082422267924) (lf 936856485035114564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928128694) (lf 1153030368606601272) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48929945346069) (lf 6420169582758764707864) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558569) (lf 1008906378532192310) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647448) (lf 8707800026287440527368) (lf 119311374647448) (lf 119311374647448)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 7896071240443822080028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208975238779568176) (lf 891797947766325260) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 91270471270436) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 89620667269148) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 95668786282536) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 14496522328) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194860933164) (lf 135255903092846) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337380) (lf 810743595539005486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1044949473161969744) (lf 1761367) (lf 1761367)) (node (lf 1007723) (lf 8707836088069808390212) (lf 1007723) (lf 1007723))) (node (node (lf 119309428007063) (lf 6346436649659320827928) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 954868679756578880) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 118756651761676) (lf 1810635) (lf 1810635)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 123155772080156) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 891797947900542990) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 12348489776) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 878296496611885096) (lf 43432789794827) (lf 43432789794827)) (node (lf 90673421238059478307651596) (lf 92364211814440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 1071946881670430756) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960209) (lf 140748628820006) (lf 16040960209) (lf 16040960209))) (node (node (lf 1237015) (lf 116559171977288) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8265096203806836424750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 6789032397843495747592) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 1153055658313941062) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 8264952076524132401176) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 14362001480) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 108861181181966) (lf 1843421) (lf 1843421)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276495052932) (lf 972862741596012564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 108864805060676) (lf 7047274567) (lf 7047274567))) (node (node (lf 14026924169) (lf 94568939372588) (lf 14026924169) (lf 14026924169)) (node (lf 91277957943850287122169894) (lf 95669054717996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933395) (lf 107762541953072) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 1107986671322202160) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 117653516173379) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 12080185396) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401625) (lf 936823494652854280) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 1153051262549065832) (lf 3293453) (lf 3293453))) (node (node (lf 10551960965571011592206) (lf 8265096191712208519192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 123159664394326) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 17181081620) (lf 1843297) (lf 1843297)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 783712102170083356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 1062934733338279944) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214430691536) (lf 747680004737122326) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 92919001325703) (lf 83567716098072) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 8265096195010743402526) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 11141079078) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 135253889826896) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 13087653934) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 94563235102764) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 1071964473856475204) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986913369) (lf 8781623057767711047736) (lf 7986913369) (lf 7986913369))) (node (node (lf 48929945329673) (lf 702645109854011416) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 12214452278) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 1153040260990173192) (lf 761939) (lf 761939)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 85767142047772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047669808) (lf 1062934733606715404) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 127554355527716) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997285959254020) (lf 10469531676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055131685) (lf 98967321215016) (lf 26941055131685) (lf 26941055131685)) (node (lf 128656485138570) (lf 16509747227) (lf 128656485138570) (lf 128656485138570)) (node (lf 1941733) (lf 17181884534) (lf 1941733) (lf 1941733))) (node (node (lf 99516071190661) (lf 105564055633984) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 8264961095818015064110) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 1107999865797787728) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753864851676) (lf 1153049061109858372) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 119309428007049) (lf 92369177608216) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703145) (lf 963875879145553984) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 1153011673955860492) (lf 1826971) (lf 1826971)) (lf 3391789))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 6715389548831227346974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 1062934733740933134) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 15838576688) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105863866925062) (lf 13087604776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062944631225090188) (lf 954855485617045544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 828753601303609382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919785) (lf 7969876236634862157862) (lf 17248919785) (lf 17248919785))) (node (node (lf 47832446984211) (lf 1335368) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772698647) (lf 819754093060210740) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 101164197019656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 1153040265822011472) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 864774696573861912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007667) (lf 963886874261880908) (lf 1007667) (lf 1007667)) (node (lf 1810589) (lf 17181032462) (lf 1810589) (lf 1810589)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 864777994706092062) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834057990151) (lf 10403102742) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927719) (lf 129755526299716) (lf 7449927719) (lf 7449927719))) (node (node (lf 114358739894408) (lf 11543085091) (lf 114358739894408) (lf 114358739894408)) (node (lf 1071961176664260774) (lf 7822230229749414133804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 129752774836272) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 140750776483888) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 963886874261880899) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 12080234548) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 7305793433487435923464) (lf 5973385289) (lf 5973385289)) (lf 3522835)) (node (node (lf 855771350710796430) (lf 711654507863588892) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 108862054031430) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 7305739396888977145876) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 8264952078723155656732) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 698139315498287116) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 7231952421693516349462) (lf 843811) (lf 843811))) (node (node (lf 11342651529) (lf 954870333587488792) (lf 11342651529) (lf 11342651529)) (node (lf 8560118005452542083208) (lf 6420241649148895789096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 12349038648) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542568) (lf 130856380121176) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 29139004465157) (lf 12080930868) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 954857684640317484) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 972886381565771846) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852597337) (lf 7969885260326791331908) (lf 7852597337) (lf 7852597337))) (node (node (lf 84628054252196339615170568) (lf 6346391613663047041048) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639465) (lf 123157516910646) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 1153052355618258952) (lf 1007711) (lf 1007711)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 10469605404) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 140747891376140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 11140464678) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 86866250981406) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964965) (lf 100066832859176) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 747687708499165220) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 140748494602276) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 1008911880586788928) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 95662746697774) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1062977065811017832) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134156258083004) (lf 7969930297422576746566) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 972878684850667656) (lf 774702703892070424) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992488) (lf 117660629778496) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 7231952416195958210572) (lf 1810525) (lf 1810525)) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 94568603549726) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926090784102505085681668) (lf 10403086356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 107764488110136) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 878297596391964716) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 11274928168) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 972868789379727398) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753462198504) (lf 8560262118987189125158) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 87421443301523) (lf 116561319460940) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 118756383326216) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 1153055658985029712) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 1008889885857742872) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 15033172044) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 140747018207246) (lf 6510338079) (lf 6510338079)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 8265006123018195828766) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217821735768159698950) (lf 85222217875478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 17181474884) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 819749695282135084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 882806692436803640) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 1108004263508508720) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 8707745983091911983112) (lf 6510288921) (lf 6510288921)) (lf 3211543)) (node (node (lf 8191210140077751713934) (lf 8264852999531353325596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 698134917183275016) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179345) (lf 1153035863748902932) (lf 123710025179345) (lf 123710025179345)) (lf 3293509))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 756690504405811228) (lf 1400995) (lf 1400995)) (node (lf 1548469) (lf 747682759421771784) (lf 1548469) (lf 1548469)) (node (lf 141302345474257) (lf 10066722838) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128104447402149) (lf 954849988058906654) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 972862741730230294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 130855172161606) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 95662612439086) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879528) (lf 864785691555921964) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 102762974726248130400632900) (lf 1107986671658254392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 9076680890955053170744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 1153030365385375752) (lf 123709622493337) (lf 123709622493337)) (lf 3424537))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 8264961085922410414108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 85221546786828) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1153040261929697302) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 783718698971414568) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 13959913552) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 17181769832) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 963870381587324982) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 117659287601196) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 1107994370387132486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693418338057388088) (lf 9076734940747651481668) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119307280507029) (lf 7822131139562495524888) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 1008911876090298432) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 101164465455116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774343) (lf 8265096193911231774748) (lf 127004935774343) (lf 127004935774343)) (node (lf 581699) (lf 747682759824424974) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 130853024677926) (lf 7047258149) (lf 7047258149))) (node (node (lf 774704907278172292) (lf 10603749406) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403915789) (lf 8265006128515753967656) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 972867689868099620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 936839987327270950) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 13086851144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 954858784151945262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1099008061853302892) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162371) (lf 9076770970644182138950) (lf 3162371) (lf 3162371))) (node (node (lf 221203) (lf 7895990173451506008088) (lf 221203) (lf 221203)) (node (lf 516157) (lf 963886874261880904) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 82472901722126) (lf 6241820701) (lf 6241820701)) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 57727649128487) (lf 810734799177547806) (lf 57727649128487) (lf 57727649128487)) (node (lf 116561454579844) (lf 882790749048438804) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 134152767569976) (lf 1892455) (lf 1892455))) (node (node (lf 783713206178758790) (lf 94563100622883) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34637770711055) (lf 783720897994670124) (lf 34637770711055) (lf 34637770711055)) (node (lf 1843409) (lf 1107976778201088038) (lf 1843409) (lf 1843409)) (node (lf 1990771) (lf 882806686598234160) (lf 1990771) (lf 1990771))) (node (node (lf 118208171548823) (lf 622659) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 98961147363380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 738665108900970504) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 1153051261475323992) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 963853888912998424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 15033172046) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 107762072190996) (lf 15101321375) (lf 15101321375)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 7822194192156302082076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 891797947497889800) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 135249997512726) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9740205152083657170948) (lf 810737553325326360) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716168319113) (lf 963857187447881758) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 1107970730551590934) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 127557308317776) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 94563235069996) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 972885282054144068) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 8560226100085774745656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 6641530511643681980440) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 12214435894) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687640) (lf 1153035862943596552) (lf 123159866687640) (lf 123159866687640)) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8265006121918684200988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 936833944040112140) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 11006246948) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 107212853313564) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772016811) (lf 7084360464600666636328) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 15570526312) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429720636300764741676) (lf 17181818990) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86321931657349) (lf 12214362166) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 98967723868206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1062963871671484496) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985325) (lf 8781623064364780814404) (lf 17248985325) (lf 17248985325))) (node (node (lf 101715094446217) (lf 756688305114120216) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 963875879145537600) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 756691603649003550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 936833944174329870) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 13959299120) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863536651) (lf 92363808899107) (lf 43433863536651) (lf 43433863536651)) (node (lf 130303739076749) (lf 963862685005971496) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 1107975678689460260) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248936169) (lf 7231952430489609371686) (lf 17248936169) (lf 17248936169))) (node (node (lf 30238650343447) (lf 116561319460936) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1152999579059339272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 1153056757825585222) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 15033172040) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 114358739402766) (lf 15101304989) (lf 15101304989)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 819741998700740638) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 1044920335634071572) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 114362363281476) (lf 7047274535) (lf 7047274535))) (node (node (lf 14026907785) (lf 107213927071788) (lf 14026907785) (lf 14026907785)) (node (lf 96218744414351) (lf 810742495758942252) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 108862053597232) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 972885277557686320) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488019) (lf 117660831105102) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 98961281613876) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1044909887320358920) (lf 53332287332425) (lf 53332287332425)) (lf 3211535)) (node (node (lf 10551960982613777399830) (lf 116558433779736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 85221278965768) (lf 4362575925) (lf 4362575925)) (node (lf 53332555800657) (lf 1062930883168043028) (lf 53332555800657) (lf 53332555800657)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 95667980976156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 1071941932593037320) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 6789149499130388987926) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 107212584845336) (lf 10268778629) (lf 10268778629)) (node (lf 828755251310133384) (lf 116558836432926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 1269808) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 17181573200) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190542357) (lf 864790095440904244) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 954857684640301100) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 1107993270875504708) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913337) (lf 9076770962947600744504) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092846101) (lf 702645109988229144) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953542185) (lf 8265096208204882935862) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 8707908112678497615880) (lf 1007709) (lf 1007709)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 10469572636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187618913452080) (lf 1071941932861472780) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925315) (lf 129753378816036) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 13087506460) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055131661) (lf 819747495990444072) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 16510050422) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 747687701318516772) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235077) (lf 954868685058244672) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 140751448268880) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753864851644) (lf 1153052359644790852) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 828746454143238280) (lf 6420241640352802766872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 12885540928) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 6789149493632830849036) (lf 1728667) (lf 1728667)) (lf 3440941))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 774706002426953758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 1071941932995690510) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 15972810800) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593105864873598982) (lf 783720896249823267) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1062952877763674252) (lf 963862685006004264) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100948774286038799349235726) (lf 882796796832153638) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709713) (lf 1153029267886997542) (lf 15906709713) (lf 15906709713))) (node (node (lf 47832447049751) (lf 589891) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 7822239241346715402292) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 8707908152260916215888) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020038606868) (lf 8265006119719660945432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 1008922871206674508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 6125057700878335901710) (lf 1826911) (lf 1826911)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 864777994974527518) (lf 57728185999397) (lf 57728185999397)) (node (lf 98530627489893313900199942) (lf 10067337238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 130855037943876) (lf 7986798663) (lf 7986798663))) (node (node (lf 13959807116) (lf 11544059948) (lf 13959807116) (lf 13959807116)) (node (lf 1071952929991475342) (lf 7896017206044386557996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 130852286480432) (lf 16309182611) (lf 16309182611)) (node (lf 16443547861) (lf 972891874627551280) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532423) (lf 963886881576763476) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 7896161325630509187124) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241)) (lf 3178773)) (node (node (lf 999886538786652302) (lf 711654508132024348) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 114359612170320) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 7674674278363839266836) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 98966515908636) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 698140415009931276) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 7969822184643240591382) (lf 942147) (lf 942147))) (node (node (lf 756688309476966532) (lf 963853888912908312) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044936279962468488) (lf 7084324435803647606824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 13154607172) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 135254426697816) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 963864884029276204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1044943975603830854) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597305) (lf 8560181070686570725444) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573028832560988168) (lf 6420178589958019465240) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 105558217130048) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 1153055654153191432) (lf 778267) (lf 778267)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 954848888547295260) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 698139315632504846) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 101166210285606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246853) (lf 107212987498526) (lf 10537246853) (lf 10537246853)) (node (lf 33538393350181) (lf 864783492264230952) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551661581) (lf 90170355744804) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493627318318) (lf 1153029267752779812) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 117110136348821) (lf 1008913531800387648) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 963865983540854830) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1071984265065775208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105569) (lf 8560226107782356140102) (lf 2105569) (lf 2105569))) (node (node (lf 972878684850651272) (lf 7895981166252251250712) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 123158187999296) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321749) (lf 7305739392490930634764) (lf 6510321749) (lf 6510321749)) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 783713201681711134) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 738675560972320788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 114361557975096) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 810742501865848876) (lf 11745222791) (lf 11745222791)) (node (lf 26941189316623) (lf 8265096200508301541416) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1044926383417786406) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723298000) (lf 9076770953051996094502) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 100615582834835) (lf 123156241842252) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 864790089333997620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 127552476479496) (lf 5973401685) (lf 5973401685)) (node (lf 3211529) (lf 1153056758496673872) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 10201137176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548443) (lf 963886874261880910) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 1153029266276384782) (lf 6376054863) (lf 6376054863)) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 126458200121538) (lf 828744803063103510) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577798375) (lf 114362497499206) (lf 16577798375) (lf 16577798375))) (node (node (lf 82814444134824463330082835) (lf 95668450951214) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189365801) (lf 819749695416352812) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327403610181) (lf 891813891691561016) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 140751984590896) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 14362001475) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 1153029265873731592) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 698139315229851656) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490649) (lf 1153040261795479572) (lf 141302345490649) (lf 141302345490649)) (lf 3342661))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 92369446043676) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 85221278351368) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 101165136543766) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9740205152082650513412) (lf 3383707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168335497) (lf 963857187447865374) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 1044920335768289302) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 135253218738246) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 107214061273134) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430828) (lf 7896071249239915102252) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762089264516544363790356) (lf 140749837656120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259798) (lf 1153029269094957112) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 13745439023113) (lf 5829873772398985314328) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 12214403126) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687700) (lf 7969930263337716285448) (lf 123159866687700) (lf 123159866687700)) (lf 3490073))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 100066027552796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 864796144030826654) (lf 828747552983023628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 1153049058022850582) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 783718699239850024) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 14496235547) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071986469458493610) (lf 135255768875116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235091) (lf 1008906383028650038) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 140750777180230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693417238545760312) (lf 1153035866970128452) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094462601) (lf 7895918115857467949080) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 12885491776) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 107761535320076) (lf 1827037) (lf 1827037)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 116558702215196) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 85221681004558) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 135251071254566) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 105564391079976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028331806791) (lf 1044925283906158628) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960233) (lf 1044926379994775590) (lf 16040960233) (lf 16040960233))) (node (node (lf 7822230220957683957892) (lf 10939383880) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 963865983540903982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1099009161364930670) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 1153040265150922822) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 95667712540696) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 1008922871206674504) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 9529851918) (lf 6241755165) (lf 6241755165)) (lf 3326257))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 810734799445983262) (lf 31338833174537) (lf 31338833174537)) (node (lf 125357547602052) (lf 891797948303196180) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449944167) (lf 135252279214136) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722761) (lf 94568939356204) (lf 9597722761) (lf 9597722761)) (node (lf 61026049777679) (lf 783720898263105580) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 140748629696550) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 936849882931986480) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834823) (lf 1597516) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 954862082686779444) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 747672308155727880) (lf 5973401673) (lf 5973401673)) (node (lf 3195149) (lf 1153052360986968152) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 10201186328) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 117661971955796) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 134150351650836) (lf 14967038111) (lf 14967038111)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 94568469331996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 936833943771676680) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 17181098006) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10268778631) (lf 819744752580083736) (lf 10268778631) (lf 10268778631)) (node (lf 128105521160357) (lf 10603839518) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 11007123492) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 129756331606096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 11678277678) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 963864884029227052) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1044942876092203076) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805122822326) (lf 1153035866164822072) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48932092846103) (lf 7084252369413516525592) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543159) (lf 963870381587415094) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671256) (lf 8560262102494514708488) (lf 123159866671256) (lf 123159866671256)) (lf 3473693))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 972862741059141644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 101166076067876) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888517) (lf 954870333855924252) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 810740296735686696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 15838961772) (lf 5302231115) (lf 5302231115)) (node (lf 1941739) (lf 135256305746036) (lf 1941739) (lf 1941739))) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 819750794927980590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 1071971070926241872) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985309) (lf 1153040265016705092) (lf 17248985309) (lf 17248985309))) (node (node (lf 119307280490633) (lf 756688305382555672) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 1008911876090331200) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 135249326424076) (lf 1827027) (lf 1827027)) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 7895963155152276619294) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 972862741193359374) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 14496235568) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794823) (lf 11274616867) (lf 43432789794823) (lf 43432789794823)) (node (lf 846771849111306380) (lf 1008898681950765096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 140748495478820) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040927441) (lf 7674674288259443916838) (lf 16040927441) (lf 16040927441))) (node (node (lf 47830836387863) (lf 117653516124227) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 91268592222216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 8560262142076933308496) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 8264961083723387158552) (lf 1286173) (lf 1286173)) (node (lf 516123) (lf 117653516173388) (lf 516123) (lf 516123)) (node (lf 1810645) (lf 118756785979406) (lf 1810645) (lf 1810645)) (lf 3473717))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 8264961087021922041886) (lf 26940786647049) (lf 26940786647049)) (node (lf 47834058006599) (lf 1062934734143586324) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986864231) (lf 118760409858116) (lf 7986864231) (lf 7986864231))) (node (node (lf 9530605704) (lf 1008900885470511148) (lf 9530605704) (lf 9530605704)) (node (lf 131403384938639) (lf 810742496027377708) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 114359611818032) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1107993268392067120) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 639043) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 12080218164) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 7674674271766769500168) (lf 6510288981) (lf 6510288981)) (lf 3244303)) (node (node (lf 10551960982613777399822) (lf 117657945423896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 90170356359204) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 1107966880112836628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 810733699665920028) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 140747891343368) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 828744798566744086) (lf 876647) (lf 876647))) (node (node (lf 11342520453) (lf 89620398833688) (lf 11342520453) (lf 11342520453)) (node (lf 1044936279962468516) (lf 117658348077086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 1007664) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 127557845188696) (lf 15638257833) (lf 15638257833))) (node (node (lf 29138736029701) (lf 98966985867316) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388627) (lf 963864884029259820) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 140750642962500) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986815065) (lf 1153051259327840312) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846089) (lf 7895909108658213191704) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 116560447045686) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 1153049057083326472) (lf 778323) (lf 778323)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 954848888547278876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 1098963530625744908) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 135250937036836) (lf 1925283) (lf 1925283))) (node (node (lf 10537246859) (lf 774708756708950046) (lf 10537246859) (lf 10537246859)) (node (lf 59926672416811) (lf 819747496393097256) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 16509788278) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941677) (lf 828752495148138532) (lf 1941677) (lf 1941677))) (node (node (lf 117110136316053) (lf 963875879145439267) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1044953871208480856) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864720572) (lf 1153055658179723332) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 972861642219094152) (lf 6641602569237720039448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973658265) (lf 8265096213702441074752) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 1107962482066325516) (lf 1663131) (lf 1663131)) (lf 3457325))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 7822194193255813709854) (lf 1384489) (lf 1384489)) (node (lf 42336097181701) (lf 1107970730014720014) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 16509747248) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 783720904101576748) (lf 10671480971) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 11274911784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 891803996086911014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248919761) (lf 8707800042780114944038) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832446984199) (lf 1597512) (lf 47832446984199) (lf 47832446984199)) (node (lf 65424767508503) (lf 7896026217641687826484) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 9076843033735778336848) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606860) (lf 105563317338136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564861) (lf 14227767372) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 8781388847497343172622) (lf 6510338135) (lf 6510338135)) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 7822284265248361283614) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 738675561106538518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 134153572876356) (lf 7986798631) (lf 7986798631))) (node (node (lf 13959807112) (lf 11543273516) (lf 13959807112) (lf 13959807112)) (node (lf 1071961176664260750) (lf 98967589650476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 135248185573424) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 1044949469739221040) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 1008922871206674499) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 8265096207105371308084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 7969876220142187741192) (lf 6510288969) (lf 6510288969)) (lf 3195157)) (node (node (lf 999903581552459926) (lf 7822131141761518780444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094009373) (lf 129752774959212) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 1153029266679037972) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 7084369465202851627036) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 10403020812) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 9076626829067826954262) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 1044936279962452104) (lf 774711499716657192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 13154345028) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 17181638744) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 11543363628) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1062958374113345606) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852466233) (lf 1153030369411907652) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330573028832560971784) (lf 6641539518842936737816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 105558351347776) (lf 35737953443865) (lf 35737953443865)) (node (lf 680011) (lf 1153056753664835592) (lf 680011) (lf 680011)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 963856087936253980) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 698140415144149006) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 114360350015526) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 89620801503262) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 864783492532666408) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 828752501791981604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 8560262117887677497380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 1008901980485648430) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 1099005862830047336) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105537) (lf 9076734941847163109446) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 622664) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321741) (lf 8781478918390379118604) (lf 6510321741) (lf 6510321741)) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3342701) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 783713201815928862) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 127555697705016) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 878307491996762156) (lf 11745353871) (lf 11745353871)) (node (lf 61026184060967) (lf 117659019165736) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 1062940781927301158) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753462198480) (lf 1153040263003439142) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 118207768879251) (lf 123151745384515) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 864790089602433076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 129751499767816) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 8707908156658962727000) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 954846689524023320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 1008922871206674510) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 8560262105793049591822) (lf 6376054815) (lf 6376054815)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 86866519457822) (lf 57728185999369) (lf 57728185999369)) (node (lf 117661100425350) (lf 882790749182656534) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638257863) (lf 118760544075846) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 107214061240366) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 7896026213243641315372) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 936849887965347896) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 140753461166128) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 864791188845625398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 7674737322161552801800) (lf 123709622509781) (lf 123709622509781)) (lf 3293463)) (node (node (lf 319523) (lf 6420223628153316507676) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 10402988040) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 1153049057888632852) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p27786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c4432886b10de1f9440187a90ee211ec11c815501a942c626890af8d3a1afa42cc88310b142b64378864a1570b0c32384bd21151eae02e818701f61eaa854c7a506091eae1ad85370f5641ca811c1ff2045429e0d790a580820272851c6bf0f5e1f9443550758caa219e28c90748fbf221c3ef83d48efb1df44338760a0df07fc131906ea1431a74355509f8ce2134423b509d880a0d0a84dc35320e542663738708a12f080c7dd509583420272294c51b0b1d149629285a90a5111a62258468a12711dc069876f100542462e881dea04708d418487a5a0461e92847c69b0c4a1c1a046c681051602323fac03b09fe03ec22f81590fea1de64408778a103112c840508d867a146c37d508b8d3a1ab2844c0fb02b1421e33f8ff4a10b18bc31880268ceb11141ad867520e6419e8338804a107113432890818096119a7f8c44d0cfa3fc283fc6810d3521ce3f2887284a7080c129408d8caa1a6a045c51d067a1bea000c08b0002023283ec37104a541ee221803108bd41d62259074a0f31e2c3ca5029855a0faa3fbd0290fed154e01885528cef07fc33b835b046d41de3738706a0eb013c234507383fe19e411b4ff98d023fe2838c44b0caa11a2818c1ff031a0d4c818808aa0df0b7411a506d85b60392835c00b0036197c28b8468a0d33ef44005067907e1eb22a3c6330d8915062a385410b71419616f82348aa7110c32584fd08bd15462a885af0aa5418e03d8fcca0c313b42a7505f89fe117a82ec65f0a2e40727bfc44b1efd41561ad90548ceb19d429b8478a0b702243b1c83f0ec5120e0d4806b01390dfe344806f09050df61be83df06fd4166329869aa02307f4808505583fe41523b7c86f0edd415e007800b02f141563368065046d11f6226847c8f5705643d5905390ce1df21a6c07509010d261a683d906913eee03d8fbaa0a305942f3854e8a4704c42e885228303152423e417d8302005c0be504f84020124112504d8826176c800504b81fe04fa824c73d0c1d1ede43687b6a08f198c116436d86da0da41f5504588420dda821c0ff02f521563f28854842307f401a82c5042140fe07f81448e1f04f41a3470b8e1618b438741078392041c2dc412b825640fa309c20304ab1a2c12a46118c26169c30847d990f61f62820c6ff13a111ae225865f08d6174428e8434a07f174421a41e3838e078a81ec205054e009a810c05d204140ee20e8436a07319e423bc44508ed40de222806708f140d618883eaa067080c343863ca06308dc817c7f10eb540b6143868700da0942815c0870f3b1e74814c8830eb91f0e43787c2a04f1a5411a90258fe2213a811c8810f7d40862228477203f021c3ffc7ff11021d6a410c87b10414076225804508d1406e208842ca033210c2f9487987e210ba3aac75510f11176221845ca02f1e6c719c8810ffd38ae80b8e2b1c8609647194e2b84e2099471550179c5a394412f8e3aa02b07f41084717996a32a438b8caca027110c321849d08b9404619186450072084a807c6f90e6d403607f8140a01712bc2df84c09f03108c7c05001a00217ca804c1c3082e05340f650078386106406881eea00b1bd4378863ca00717d4800c4311fff211c42487ee83ef07240fb4ffd8a7a05267da87968287050c007814888830804021866106760a34115443f88820f5c21f474b809e11923a4c0090e961d223c2c87b0f093fee32a84629ff3080c1b7828904a53fde32282109feb11347ec4ff38a3616227f8c54909053fbe18c83ea9fdb113433f84829fd70c441bc447f889a11fa7f4c44b040201440134fe78cb6118a3bbc8830eed218644088609fcb31542dc4fe38cc6014423347fb907e1fea7f0c8830f393f7e373870c9fbb0c7c1de447f8a9611fa7edc67f1fa53f662a584829faf04041f547a3809a0d040a247538ea61e8a054c1cd01513f56226847e9fa711342404fd18d1a0bca7e6c44d1fa11d663cc85f50eb2212a3c9cfcd0f253f4634684809f9f080c12a4fcd910e210209dc13b0256009a09ac127026a009a7e5c2a505ed07862e881e0890b11342424fc9889a1a342424fc784061a3412a4fc587fa10f27e1c7f90ed321bc3b44fc187fe10f27d9c1c71f65203e443880e90b721bc42d47d38eb21f4a7dfc5cb080a1ce27dec8830fed3eee34682529f732104414c8871051204e3c588428eaf1d5c4094fb790861ece44287b29f6b1d544164831906221243ed4fab838e3eaa7d9c3fd03c53ec63fd883f0f413ebe3e6887b0f193eae2e98faa9f5b1fdc44188509f57102c0f14fa9841638ba7d3c3b9086d3e961da8f709f47081410383ea9f430a9416a4f9f881e3e127cec7e90f1722143c54f9b842e10041674107820e07da3e5c8850f953e6622784510b713e5e1c48f95861e0cb27c9c55d09d214227c8c4e90a793e3e1988f8a9f1b0c447c5c2a508020faa7c4c403025e10d27c3c1e303be100c0a24f85861e0d827c1c3b103753e060e4816303ed3dfe32f8468909b1e6c3f8c8810f491d1e3ac87f08c3f1d1c426861e8f73221c3dc4f7d81fe009a0fcc1c903f13dee27685229ef31f9c7bbc8870f253dd605582d49ee70ecc7b8c3f9086d3dbe20082d083c3071c09881e0886b071c0f04433886a0f142194f6d838217041f881d48bf3070c2ed841303d917de2fc85910bed1a9e35383e90b71) (q (ReplayFast.packedGroup 6 0x1cc43d42e38c8a00bc33680570eba1d6c7f087f11076084c4238fad046e0c3c1f982e305ca1f7c3d882caa2cb00b42519108a2c701241145161864608328afc26f0c9a0c9c041879d042544f6026913ca2bb179c0fc515b80ee0dbc1295159809a19841a0822aa2af012c23251458c8a449a331c663228945563358499005e454e3229142a2a30abc1f5514f80620222319c6330c461bea8a6c6450cce4444893514b8056452602b8086a28f0a047dd514580a211a28a1c855010d45062a1853f0b711d2e28c874aa10319548404f7f809e3dfa89fc37508ba170c27484c3101a1f8a882c285220941963399064a27b0a3c32b9137867208aa192c325226d44ee03c8fdaa273193c22e51378c9a084a837c64f20dd44d6188837aa26719fc1a65131810e40bc11a512f8cae1a6a896c67f0d3544ae3468250a253124434a4ac989722b22893c035057e4052892c03b0646084a241c0430522120a891c661045544863409058a23f0c44210837aa23b18847e94f7b826e3dea88dc15f0211446613282dd1549445e03581a701394456148804300da4412889c657045144467f088510d29443e15f84b91615182e2d7860aa21b00f432791090646442e3fe87530425442627f8374a20f09c4250864f202a3ec41ba51058d02195c881c25304a208ac7c68228a203198c11450ff80860892812c66d20493eb6336826b04691ebe33c806705be131c3d7445b8076116a16cc0ff05b2410a43dc2ef10f521967d6851e8a2b145443250fd875e10da87dc41b0871205e01b84b9102d417e2f987731085205e2718819102e3ef4719905ea1f30c441a150f78d16094287ac2ad0c7941a6834909ea1e7107c21e481b9036147a7e1c647014200dc16180b51f861172878c4b72025116e27f845aa1df1e2c7b650ed87b6078a6ebc0611bad409681290268a3f00dc28f50eb8c960dd2874c9ad159a053c52650e785ba08d2872c3d707011d363a680d28cfb19f434d50e38cf61a6a870c1f30846109412650df87fa10d286ec41f03e5436e21181f2a1b30c4c084508f8cfa423a86bcb4702aa2cba86ac67d20ed1d363b7874ca1a741a423c481b90361fe2868c0fb006602843a44f7f8a3a3dfa867c06f1fa943360378feca197011485bc65508cd426e66185b8a0df12e422e505f88ba185423b4fad9f5a402a812d025201540c68058643007621447de837493b3158c2bd89d8a04f018416e866d0469402e32186949fef1a14242451f8972404a19fc33f0a3d1ebe3d790389f3f196c2334f87816e009a6ebd0cb0cf20b743d748878e8610fa442c5e503f1220e2e681de910313242638dd68f5f201c3d7823490f71a1c12847f583161fd206ac06101a921ce133903090df071c7c3486d8cda21ca424c63f204d211e02b90b6907f016c837467580ce19d241ec067213520ee0fe8ff69073137480541d5838207520f4c1c303d107be0e181ee841f07f4107421583fa0852106c1fd0419084e0fe821283af07040eb41d9838207620e8c1c103a1074e0e081d288b7110c22d44618886118241bc3851f3d07c60e181f083db070c0f641eb838607aa11cc1ff047108ce0ff823288f3111423c423583fe08d223ac44508e911ee222847a8fe7128482f40fd8fe603f23eec7f30fb91e663f987988f231fcc3c848259092211a3f2c84910491e1e42487868ea31f943a847c78fca1f1a3b2c7e50ec9201641f88048eff20fc3bf476b907e1daa406c86d10191f3643d87cc8ee722143b9474f910a1d3a404c88510111f8644387e08fab221c3ea481b90de206a3b3c8830ecd1d1644087448b4b20f42d24835907216923f1c83b0b491f8641a85a48ee720dc2d243d58fc60f523a7c7e107a903f63b980fc80131d3c004474d8e9a00223a2c74500111d463a88008a19719e403384c908ed42460e39090a13f018c84f507380ce41ca1a6c44d0699411e1009046a05b080c81642118c92084281cc0672071401e2f09006a02309d4808474b88961d2a23fc07908fd3f9e2258fe69ff7112c7fd4ff580f23fd2084c1cb02110abe10282ae84a3080c128424f8406093a259c44f096507760e381dc83bf071c0ef41e5838e0792116c201045908ae100822a844f08041134229840208a2126c203049911962258464863b081c18e4225840208920fac1c903e907ee0e481fa83e707240f944678896119a231c44b08c53fe603b8ff89f8f01ec7e34fe388963f8a6eac06300ce3752864c15b004d0b6606b802685a70b4c1ed82d8a0bf00ec82f487384ca21ca863c06f218b1a147e9437f889a15241bf50c38cb642027c6c4211f191ebe3f287aea04f09ec34a436786ce0faa341c6830e0d21ce0ff82df204d1e064398780a183080c1b8868b049d41f6101907c83031a240c050bf9086207e442881ea17b0c7c090505f8886190c82f50bb9f3a10aa7efc68b06e23f7a85cc0791f91117e03d8fc886eb110c22f423783fe08da12ac07704060dd412a4fbb84063eea832c1ff20c920b62d2882d10f620e27ddc36f1f7542de336906ea16b01d424250b38c86199c34a408b8dce197c045507d8d1641f27ecc44d0d1a3f6242ac76510aa1a52858c8550ec942960d690a4a10f40bc041486b80f2421a432c5110b71120633f844d00de12023b8c67f089a01ec24040d585ba19e40ff844509a2) (ReplayFast.packedGroup 6 0x331c12c8cdc97ef07340e588db8896009c314846690230f741f482d524d6072c0e68811004e18a446d84671a21236e66f820119920964619863122e61e6c3f888db1fa6347a46dc1cd039219e403388da90230f741f482d524d6337c61986bb039a0724225844d1a22347c01b867900ce204466482bf0c9e096480a8bf70f35204666f844d1a3e019c33c844b1a2200dc31381cd039208a41168257102234ec1488c13091a021c3ad8bf78fe2236e873823520da314a408c25719be113468f80670cf2112c688803717ee0fa40df81c707c6122c3218c6f1a8a1fec402837508ba147c23b84790b8612d427485dd0ee6204426b80c705ba0bc445380b111b5351633c87ad10a6409c8948c5301d634b2637c44b1a22113468f848b0d22095c66f8067006e304c14e83390676021c6378d450eba3ef43d8526b83960734101802708961134313926b1866344468f803724de3324114825705060a146098d3b094a017433592738c86450a937c44b1a220afc47484b91a5a49743678d3aa4db112c688864f057e00dc2268d1f11960a2c609848d24d949762268d1f08964974688526b8896113493482c10c9223a49358c29185600f49378c310cd6122c938c271222220ea937c44b058223a49358c29096e1b3c616526b889612f425d926b1a1549b602e9166a4d7112c3688d16a4d3189c226844b24d20b0c47484bd198234241148283050a302c687849911c549a60e581c7185230ac61086470452095c1408283050a309c5fd8c310062129402e866b0d2a21444298fbd0ec60dd404484f7030a06440a08c1aa4bf0f741f482d51866309461a925f24cf30d4619863f07ba0fa416a8c2503960f8c0e68c2305e60b7c93282c1184208047f48027185211346158067091621b2932c1cb039a236c46b8026a4bf18fc0e581cd0406009c2258c2924c2497c931c2c11841498610181cb039a498412b827d17f6010c0138627045149860e681cb1fd230a433382032062009c2268627185608a424582830d2a2fec429803100ba1d8c0435031839a072c7f48c29008601345fd8c1b094a40c434a850310a630dc3b1866100020644613828124b1497e2268c2b24bb122c471525b829e07aa807c5cf080a403a92cc33b044d495e05881d6a4ab08ec1d8829ca4a71b0c7e9518f89ba16fc05881d7231e47a2352c6a50b714946102820305e1493e2e091a6a49b3eac023920c82eb05bc0ba8026a4970d04910524985560bda8f4c5bf23d1491e35986af0c79491637986f70c79490e21185e702ee07da920c5d7177548fe31686210df511ae7d585d3081610d4023846908d61acc39d523d8846058c0f9523b8bce05940fa523989aa1d5c41752378bce05940fb5235884605cc0f95233902617ca918c1ef245f1e4c2f952138b02484a79ec5db14f936267918d89091a3cf2916c23b05e948ae11d83c2a453024407b522788161cda912c4e90abe14228f7c5d323dd48362e9920ca42f0fbc17f9216a447026c07c52218cc208b290fc5d31f11487611e8294973f0ec4120829485f313745cf42f585f20f8417a521b82624242097c403025d486617e921785460b2a90ac4e90fc12d4e1cc838f16a5484e0988520a423195c11651bb873246ea907c5cd1f1148362058434a3f7172c8fd520b8d16093a904c4f30211481e20e8fa688770ffc3a0843aa40b0ffc39c520380e60932900c3f304160e6c197412f825e07728ffc65d045147f620e8fa4a3f71d0439c51f985660ca21aec3c706b947de32e8226a32717248c951f58e7e10fa8f9c5bd0ade17ba8f8c2270f93198432e873a8b470cb43e487d10fbe1f942d18508a3df102c39c51ed881607823dac7cd0f6947ae0858506a3d312bc26151e789d2157429e51e58bc6183a3e9c7d310fd478e1239044a3c31ad4358c6b10c79477e1ca901aa1fb106c87e51dd875a10da43ec82510f9472e20491caa3b702fc05c8026a3b3085c14a51d786220d1a8eac65b08d1209e3e98826a3a712bc25f51d18fb21e5a8e5c5cb2395473e32f8466a39b01cc17b51c7880e471a8d0c209234113be27781089d8f097476347918f22209a8e5c73d2365472639e84e50c21471e2e6918483e3178406881f0a38b197411551c38e5a0b428e0c217068946fe276854ca37b03047d551bb8dde1c8a8dcc23106bd46de06081dca36b04dc1a351b38d6e1ce28d8c8250bdd4636146918ca35f17947c051ad87fe3d128cbc425232d46ae2b185f6a3531d0421e51a7822607528d2c34b23470f9416851a181560b4a8cfc13d08693d1620e843c8acf159c7a2450f8a1e16e28cec15106c1464e2f19192a3370fcc2e180b12333047c0ec519781be22128cac3b9087d464e2bf860ca323037c17b518f901a1e3a8c6c0430139462e04d80eea31319841135187896616e28c2c0c103c5460e3c58782a2ff1d048bf5181809e3e7a7b8c41b074e3dc28bfc41b1f8145f60268224a2f7052c37e837aa2f308ec17851778cae089a7d9c5cd1f6545d62e681e28877106c1d7843aa2e7193c89350438342410a8b8c043045145be866816b013945b602b8082a2d70644892879d00013df60388f7ca2d319e411a5167a056449a875c51b0f4521ee32286948fc701d486247b18a0643aa258cfbd00b607fc01886430e920dd422e84b10b86135c3ab87e285cb))) (q (q (ReplayFast.packedGroup 6 0x1e2c3b984fb03a921a61ee83e905aa135c1f1832305ee32c40228043180e03ac6378b130dba3f6c65284c719411996281832715e50a061f4832305b6135c1ee82d5050200a43328afb17f601140218c29180e3084323886897fb3f843e04afb85860c143e088591fc242ac10888db91b601440228c0291b7302c0218cc08ccb30d460a82c3008a236c689428187d20f8c19182f305ee0b6c26b80290502301c332864910d340543e2c79f0f860c12140c3e907c60c8c17982f709ae0f7416a82808ebf20144344281809a07340e58fe905b600a40e48bfd05021d7c57d82c3060a1f043e288590ec642ac0418c65030a061c0c88c7f19f630161b7905695f730a42468c048ebf07340e58fe9010e1d743af8fbd0f860c141618c291836191c3d88c3724c230c41429120850330d468982c3097a2a8410e823b05022bbc57d83891a052ff60e681cb1fd201746028bfd10b63482602c85b18552ff616183050f8221648558d0910b71a341a64665805216dc2d985ad0b6a301c6108ccb0cca0c143e087c510b21d8c8558cc1009e31743d2808300ba216a3d2c1cb039206140c88187197e31dc1b7817886471e941918c8e9197176c918485b869a426a332c6650d1a1a046618cc700ba18fc24c91428cdf42c4043432390b61e941918257180a09bc13882510d023042191c3230f4a32c460382110f3e1f0c54f81cd03920394620432390b60f741f482d509ae1e946588c070b5a16cc2db85b50d4e00a46108bfb0c9209bc80a879b0fe2232c1918c2300b64192191c69d18421924014826f202a3f8442887a10ec61e6c3bc81fd0022004c5fe8c310d020a2461383231852110c337861f0dca1a6431e466f8cde19c461c8c2b1fe244cc6178c19032e45b2191cc2718420f741f3804f18360d0c1918af697fb199c34a84a5093212b46148c2b185e013c7ec8fc91f8e306c60e852b069e23fe02c81872111232e1ee83e905aa07340e48cf31535216e60f84d7008a0f741f482d50f4a32c434e8c07119623fc32482110f3e216c3e190ab0d5a31bc54f80eb18912a7e170830491ff011466088db897a025c55048cb808a236c4658cc091b7095c022827104b22c6425e8d0f10923352453c4bd15411e963d28cb090931a0412847a5839a072c7f484d7009a010c01483dd07d20b5434e87a5109230a45fd8c1b0c8e229c61182510cca1a04618827d2061229e13188a690930b0c42488cb897a2c62424c2c31816212466a82510d1a1a046848d0f093209f454f484985be098c54d47a5809a010c0e681cb1fd200a412b821d11960b0c46d8c0b18ca212466a82df0ce6016c18287a50469212612b81cd03963fa4140828519f6343c0c8866711fe2124858800091ff0f8c1f38499095a34246868fc71f921a347fa854906f5236e16181c7097a191c8558ae714162bbc42e82df0ff61174230811f18be2ff414284a518d9232e12b869d009a010c0e681cb1fd200a46148bfb1836191c4538c23050a30c43339030914f07340e482df0ce6016c11a87a70f521eb47de90ad0ec6459435f8c2f01ca3064268916d1856061c23f8c1c89af0f741f482d503960f8c0e684d711b608041048fe90f32232c013844d1876229c1619269186a30a46158c2324ce0bcc16f8c3105222fec24688fe914f11341f481c707c630cc6a18d111a3e304c1798cdf05be241c05888a6982719c401b825705060a146098d3b091a01749394c3b995e0f741f482d5039a072c46d8201004e232c10484d707c649a41798d4491b7135c1ee83e905aa072c1f181cd11b6301c473906d05ee0bcc1018027089633246378d2d24be30c436c8c3a9a5b112c25e8c9c9993301c2258c331992344425c925d1a5a34ec075926d04de304a836cc0703960734932906d1a8a350c66482df19be080c013862f24ba094469d825724d9351693281cd039203940e581cd17ee080c013844b1a8941b693281cd039230d4679c2e101ca3062603cc0724c630ca603c2bf058633225fbcbf705c20b746704bf78b6e16cc2d685b5188a0b7c7f248df839a072407248db87ba0fa416a8cf311b6309226bc3dd07d20b5426b8cf3184a232c46dccbd058a072c0e688e7097a236c67548cb984a33cc1ee83e905aa072c0e682011fd21e640138ceb089a12f46768945091612346788291180d22e666a82dd18911e660e581cd0f31204612b8c2304b2099461091131861135e40881cb039a135c16082c3184208047f480271852113461588b918de30b4464c487128922e61ee85ad0da21ce245bc1cd0392039416d9130902b40bc04344d790220f741f482d524d6072c0e68bf7116e239c63784d701d6095c602879984520804313802689af0f741f482d524d620445fb88b711ce31bc26c80c70d76072c1f181cd039223ac4648201004e189c47688b9119608b42f084af1ee6135c46f881508261e640f748c983960734464802720da232a464c8c920db1b3c14c48e9882610ba473c1cb039a239c474802698df31bc25d84b7185131be61684bd1a1523ae0e581cd01d623ac01388ed11d231bc47148eb91d6239c4708c6f89b6329245bc3e903960f8c0e681c905e249946a2802711d622dc63788e69a8b072447688e9117231be0688c49097a3062602cc6f04b209bc6024c6f9976098c6014c5398a609c41328cba98a7) (ReplayFast.packedGroup 6 0x2ce07c866f192a028c1f483dd180e0b3c46d84ad094a12640598c2f184230a4615802f0cb646042318c031836145c60c8c3700ae457c0c2818711c902ce12a8cb1180609f448080b3198a235462749019982235462440b3980609f41ee83e70cb63e7c02784630a2e0d2c0598c5d187a235615f914517fa2a7a059c3e907c6300c17b802b04fa1a440e380b3057e310c050805705c223640588b2b11aa044c5fd48d9965227fa46ac0b1021e24044828748816700ac13e8c090ece3f844538c430142015c17080b311aa2364571810f0e913026015875d0f82084454f8305187e3f645fb4255805609f42db85b30b5a16d484d8d091a42346c15f91450cb63e7c02784630f3e1e8463385170f861d8c691830504221c4416d82df1902349412a8cd691b7236c0514c078cde028c46d81cd03963fa405184a50dae345a601c3e907c607340e480e51fa20d325fdc75d01052fce62a8c711912211c07d818719c205641a78fce97db34e48598d0c967f015c02c8c4f1fea30fa59cd0c51a112ca67e68298960b145c2314afb8b021212572c17b18fd2a866848a55198119be33780f891cb05ec60e466f97fe239405186d70d96325413e85b70b6616b42da866f15422b9484d914d1a412b9613e8a55199d2a866108c2b14ab01748aa466f81461b2c64a827d039607347f48a55185230d46158031216601743374a55839a072c7f4827d1542344c690866b14a92a860e681cb1fd209f43338c9d14ab00ac80588530ec626ee043805d1941239664a8bff04fa1a4405186cb192a1aa40e483e9038e0f8c0e684e51fa613ec34682f301ca2fdc5088aa5167e2ce459d8299043a08645948ae507ea463a46dc6d7182d2326033886c914f09c48a248698a923f7a42fc05d08f1215634f90328ed3097c65e417b839607242a5817a8dcb017402d805919da33447dd8c7a8d4f095c13f827719d244dc65e46658972232231fc267032e022227dc1cb039a421226bc6d319f10c1e32a907e85031e7404140a3992a028c657421180b2061c041410d814202d2051c3dd07d20b5426b80a3021a2ffc1088045193a010402182c3097a0a0462e830718d2025c5508b0b04b2121c62f8c670d0e494c1284307897a43145858c6709161b3c6364281a18a2c2c14082ef9942122c6564281808a010c02082ef0cf60a0482c42ef838e282c1ee85ad07ce16d41a5852715de047c58a4281838e282c020804307ba0f9c04c829313760d0c0898aee842300a41ee83e717f6011402180411852301c6108211186219ec14086cf18de416404c82931376309c1a1839d15dd0a0660d8c2118520f742d683e70b6a30dc1a585270cc90846323827110763f8442890c51856122c3358694821b307c05184d700520f741f482d5050213ec02e810d060e314446f82db05de33741318679046a22dc3d3848d1fc2343c1088051198d0c1e02e863f04fa12643359142821b017422282c30052028435383071a1e01440278cc718da07f413782110f361e7c3d087450ed21d8c059810d01050c1e24683068d4f18fc13e84990cd621548a544fb805243141618d1d04fa13ec3ae87a70f820c1416d86a7009e319c46f8c4b204e45b466b818703221a1c7e78c8106de33f2353cd09097a129458544fb8c7e16dc0e585b30b5a16d40e68fbd1fc2084484d8fe91a1212f4252845c85030a0405184d70dca09bc32491270f3e1da4161802909f602d400191670d9e01fc07987e30d9a34d42498d2689f700a442f804f097609bc32491270f421d8c7fd85170d9e31a46948193000245b424b8c4d0fc63462140c0a30586135c1ee83e905aa072c0e6828109f63fa410e828f0d4e217e3678c6e8d4f2bbc1ee83e30d9a10e458283991a0d13ee161807f07ba0fa416a84fb0d9e38c407987e31616124c66144fb89761b3c71842818502028c35384fa8dcb0f742d6873a8d4f028c1ee83e905aa072c2d681cd1fd2195c35386e524b21cea372c2c319a633ec13188a68d4f0b0c13c8aa10d9a12f468b44fb8d9a333a140c0a305020c8e0e681c905de0392140c28101450c1e25e8fc2850301fc36780f28147135c008801307ba0fa416a85b70b660f8c2d683e70b6a1a9c19182f30502095c183826f04fa09e437280a3199634f427d8d028dcb0f9c2da8c211862309c27dc6570d0241f446d40a38b5a16dc26b85b30b6a1a9c1f483e306460bcc1408257060e09bc13e827909f60bdc014801100260f7416a86e5195a028c25e91331a11028e34080a3198234243e3c6572259028e16181c914aa071c50581bf0c8e42ac42e885f0ed61fec3e3846101463f4c5f946e58dca343c32390ab097a123442bc85d0ff61172372c671088a0b0c34e868110d232fc67d86570c8e42ac25e863d10ae2394372861e90d31a041f385b51ff241f4434865711b718f492c86e890d316cc23685b50aaa330463b8ccd097a14dc58b44fb8022004c1f385b500a2331c27d8cbe860f0a0412b83e907c60c8c17985ad0b6616dc2da86a709ae004400983e710d20c1c22988db04e209b46088c0909f71a0432a907d0c7a4164374430790d22fec1618bed07ba0fa416a84d707c60c8c17b8cb1005206fc0e381c91816191c85584bd10ba217c5058a550ed61fec3e384610147171406382db016a0c1c58980a308260fc42f081ef0f2a)) (q (ReplayFast.packedGroup 6 0x307c12b865d04520b34051806901e9307e07680a300da1b5438c4c19851e44b2119c26305ba06341a9916d205e08ca60bc48d08ed2ff60e581cd040601ec0134b2b808e0312594c64f007a40ac80a4ae984ba021a3b3c1cb039a1d9a565c58308f92b2612e84ab0cda454a554c4c91941237e03a88de954f23549398d0a954733e41318ce6927b3de4217490b99e212646764909894a12b4686490795962a940688a4c91e323ac26584c91a4123b603d912a8fdb1edc3f648eb8b6e16cc2d685b5189a3f942638c4a8e3332546568265192119963328cd104fa3372332c26304d633c228fc7c5114d138e16f90a920c90bbe2688b46816700f432788eb22e5028e05180b30dae32e205ac2ef193902ce05980b509c6028a059c0b30cca080c5548c950396073460f871904ae0a2c141851f089a241a28fc51f1a1e331c68e84b9006e0afc3279015090e23ae7d8845c8a3f16dc2d985ad0b6a206c475851f10ca1ff43358753114e426a475cd09198219ac473c8a70c8a444240dc491093a342238cc665016a0b9407a40b5816619941018aa9192a072c0e388eb016a095c14382830e32206c6108c31186a30a4613803d0c8a127485988511f7a3f841ba8213202213dc18f8c1b0082051a40dcc95016619941018aa911d602d412b828705061c641ee83e9059e3f3447688e71216206424e881a91cf3254059866504062aa447580b507ba0fa414182cf04ae0a1c38c809711cd23b668e8cc71a7a343c26382bf09722c4a38ccc2d1a1634bc6958cff1c624534250848b1a5234641bf87191a6102d66528c9501661994475893d04062aa40e581cd016a010c013844d121102d664a80b30cca23ac49e820315520fa41ee82cf1f9a02d45898aa311da12e46108271186123b66878271198102d605a88ed09722c2c243849d1a3923b668484c71a25239e0e581cd004e239c47686e109ba1cf4478493d85621e64553893c8f33010c3cc4aa784062aa44858aa7093a30c415f8cc6954f080c5538fcd10312a9e554890b08da206c6108c31016a09c4565481b857e12e46638ccb1036305a49ecc2d057e38c2485c90b185122e634088b89213329460f8ca119623274001c4c70972000a475c6650d0202cc14580a31173194434d4817991e09b464c4665902e23ac40b86650fc6328240cc5b70b6616b42da8c2b057e426a40bc819194a02cc64a80a31212205c5fb86c7110224f445387a10ff6204428f88b8927b314416e8cdc910332ec16e8c42902f325448483e307d20bc433283dd10320b3c40b863111ae0afc7e98cc2902f329464a890907c60fa4178866507ba206416780b303960734554893d102e009c4408c53154e0afc660849d198d2a9e04b8a9a910316dc2d985ad0b6a22047ed8aa69553072c0e6844b008a009a49ecc9512120f8c1f482f10cca0f7440c82cf0166072c0e68817004e2aa449e4aa7954e335a554cc530b6e16cc2d685b51fb62ff4553c259213524f604b8aa492130f8c1f482f10cca206465280b3192a30ac6118c191842096416e888111c313ec7e94881812e2aa455284db154d199640c8ca5016632541f481cb07c6073433288e105e222046118c191842096426482dd15522424483c097004d22061f183e911c20bc433283dd10320b3c65280b3192a028c440893d120e12e45958cbb1baa310c33c84c901420b74849493d87c60fa417888810396073402284fb004e18dc47e86c517ed22060e581cd090e241c0228027127a1b1c5fb88d712120afc44049079982312466a82bf09920b7457448e18cca0f741f48819059e32940598c950146307c47589071652238424884871a1d238662988e1012e2b2464e48e18396073447080269653072c0e68045004e24f4470c8e1057e323a49ec3dd07ce124424791d5198e34dc28b8519057e34fc636834b064e2372483c6c7014523ae1f483e31651204632d804508cd19961ee83e910320b3c6528c95014616cc1f185ad0896004c3328c2918463084408848700ce19e401e87af186a1b1c3648c31201621444278fbd1fc21fc47199013107608d481c82ff09ba10f4307893c8ccb241c1ee83e910320b3c2258013194a02cc64a88eb0cca242e15f8cc0920f0fa440c80a30896329464a83e305e230cc4838bf70d8e314c4858cdd19aa19ac2488864921719e416e8c49090e31441328864920f241c48584b909923122619cc231832132416e890a903332940e681cb040202cc0218027102e307c0e681cb0402010c0138fe90cca327240bc44d19411d9e1008043004d138e3648d3485030a048b040b5986630aa001c487006e138c40b881900061d9c05a4c3b8d8e3482619c4c71869305e26384e2816702cc07c4c15982a343424f8d28982b128c2548d0a982731ac0cb8c62982319f42a74c0f8da6305a606c087205e4192605ccd9093e3352604c05b210e4192603cd2f093e344a5feccd919aa443c65d4b2b857e2c2a059c0b3165632b25fdc2791a012cae36a80a296530bcc46f4ae3805600c461449ff993a123465049058ce24082480c84d20c92396017802b184119be026924a8167028c05986cb0cdd236e86288db094a126459c48db981a122c605466f816619bc4728c0f0922236c60648e58cde02cc25584991a32236e3f180f291ab235425284ab1a152356607849d1815) (ReplayFast.packedGroup 6 0x11c03f83e9038e0f8c1b882f711da3f1c14f83b106de12c465e8213023e2642258c68d167e01ec8598bf30a563f221b8c0c706e10c8e2268bfd008e012432187990d1a01ec043800100ae064c59f832306e342cc184c5b70b6616b42da8fe501d234ba11bc1fd0116034c25882370016012c02380490c82325437383230e56190c3cc90b32016332c638866922d6352468183710c260b6c3d287f90ffa1f0c3b28753061200041098429030a3f723d2d0b30f621fcc6a3886917d91e6600581c910a2214c7de8fe10ec60dd4043800100b206143b48c59180a05ec60947698cea1e92395c1c9198231943228d130cce1a5442888531fc21d8c8088001042233ec0c28c0518fd1b9e26c869f80fe03da33ac119042519060458237008e002c25881fd01a61904043800100b601640c28c5f18f205ec0c98cda8c83022c11b8049008e012c00884b103fa034c3b188530c8219d402d8ac88ceb1d8c429875d1f7a11340698caf19aa186c62f869f0d0a1ec48058ce30cd2196467286e70c7919066608cbb0c8619b434a423783fa11345fe84b10116034c0e381cd018a0ac411b883b0f421d8c043861f80b6324211bccaf039a071c06282cd089a2ff40698cbd1976016c043875b0fe2211c11b8fac896307f4226808b00fe32bc177c029006200bc0168bfd21860bba11bc23705b6237a177ccc118ca197417d82cd045a0ce414e41fd811632bc0fe8029006200bc0e381cd018a0b34127d0c3198107f612780d303fa1d744dd41fd8156034c65785b7038e16cc2d685b5039a3ef47f082ef193a031415882cd107607f484d42efa18632ba127c049008e012c05580d30392093c3ae80870002017402d8059030a34246338cc319ae3204321916b180a33f2127c0d315423f847de80d3195e190c1ba84f703fa319c66187b10426348c18f81190cb2000437d87630dce214c6928669201507f6321844301a606fc02e866b010e40843ad87631c66214c23c824f0e521cac5f781fd0c3d095615880c4849f1774335864322521174257913e846f071c0e68c4302a70b34062408b81a632bc051800b00aa0bbc1278073100609540458c230056021c3b188531f3e186a045c0d30146093c0398803195e0bbc12a876900e20154336815315c600ac0168c251856307433a8c35183623244398641184e022c61b41538cda028c02a800b01a632bc043875b0ec61fc44298fad02a60b7c7cf900b19d5054e051805501a619b4043875b0fe208dc719875d00e2031c005807f195e06fc6908c8917f2111481084790bba14d40a980f909b23e7c2588d128ed3028c02a8cf11862337469e802b18190956051800b04aa1da43cc8d1c8ceb30c460e8c231872126433a4803995e1b2c03f80f88f3312947f18d088edf190c22e476d8cf220fa12ac0a30016242c3b48d1d185612ac25284ad1a321b2c12a4769893212347cf8d0e8ecf310c84f8cca8e2f134481046e58d9632ba353ccf1094a33aa332c2e7188d186e66e8ce12166335226bc07501e50bbe0518075049f01fc07740d3995e095c12782ef0cca186c17d80a300f6095c12782ef0c360bec05184d70cca01cc03b83e90b660f8c2da86a704fa34746438c510dca034c38b82f71a7a15546a082e1168d1b9668e84d1099234f43658d2a8d4f093c177866504ae186c17d80a300e601dc6768c470d4e13442648cf50d631b2c677461b8c3633c413b8cbc8c3709f41378cc685df0bbc5ff40d38d3e093c12b83e70b6a199434384d722b61a9c13e826f1a3a31446438cc7088a017432e82fb014630c400d800b00560284819822b06720cec63686e901f6430416d80d30eda1dbc3a488030c36305c7f18d0e8d4f093c26b8257121631ec6768cf10dca09dc3358cbd08ee197417d8807014630943b2800b00560214353818718c1135e26b827f04fa33a226bcbfb19e1093e12782570ca219f2127c24f05de095c26b82fb014601c4077424f8da60bbc5ff824f0d022a8a127c4d704ae0bec051800b22261944115801b05de2ffc1f183e70d620dec12786d31545093e1f483e300e6093c36382f68d63080432883e70b6a0cec37486b085f7012417d44d785de303c26b86d3199d135e13784d68e2f0fa41f190c1239a41f2078c04701e10bee32e82cd04510bbe17d8c9100da0bbc12b8c9501461e6440b42fb85de32641308c9485df095c5a281b305f60bbc83e88b90e2d0bbe5a281a70366095c2d985b505de1d9c3288c1121991d9e17d82ef089a1d9c3b442ef85f60bbc38cc0e701450bbe5a282570e3219440d385b30b6a06cc2a683e907c60f9c17742fb968a069c0d9825700d201b403787190b6616d42a683e907c60f9c32882ef8d8e19f417d838105de324460f8c4b1a4a348468d82e706b614c45984c1f9962072452f8c4f18ae14bc1ad8b9894bf0b9c26890d714bd0bbe2d983e907c60bec2da854d190a30fc63c8c811912323429682e705dd2d161f483e30b5a16d460f8c3300d201b4037806b05e231e463d8c3f1902099412c82dd190e31dc363913d088232248658c591916149c2688c7f0a062d12619c257014630a601f809c8f330b343cc4c1f983e3086005803f0145307e60f814b04ae0f741f183e7184201b43b486510cfa0e04369843d0781308612b809c968f14dc5a3476998a633c43b48cd0983f)))) (q (q (q (ReplayFast.packedGroup 6 0x13ee2ac8f9089af10848bc44cf895e170c2d244b182c6108c1bb43e787ca0f6410b82d087c710048d1834486cb0124166822c86c7196442a43238062190c335832301121d743ad8fbd1c660dd42ae885e864719ac01886430aea15ac869837485df0d941e6836285c71a7435e428d8bba13a491c853a84ab016c7d642378396073411b424f864e084a041d06b1fa50156041805517fd06fe1dc829480ab0154069c0690e310156657805501a606fc037881102a506fe61080a309f603b48618fd3037e346c68c849b1a1106fe0df8d0d091e342a0dfc489090e34a20a9cc9d1952122465040d39842015406981cb039a054c05180ed188232940df8027089a2aa414641bf992a31041f1820324a223f416e8c9082a70fa42d983e30b6a0724037806d00d6024404782f10a9a2a948748c7b18f20b7461f408b8c9e00f40df405582a601540378c2111c101560418bff049e32bc610808b00aa028c86182551942329414684c90e323102146c1cb039a251c4a4802684ab206c68c848b1a1501560458c21049e034c65783e907ba0f8c1f381c900da01a417882e300aa335c68c8c4b204e0b743d482550f86206c182865b20ba407486182b110321464114822d051a0d1a02ac0691882034c127808b05c60f8c03683e900d20bc403580550392095422280d3195e122c2488d0b19b2320c32d901d218607fc8138519185a1e9c8688c6885c70f8c03683e900d20bc40e48ced19de311c24882558122241a045c24f011632bc1f483e3102203b4051806d00d20bc4171825519290b8e0348c4084ab01b405a8c9101224462127c08b195906fe3d883272215054e0418bfe828f00f43279014811732bc3698cb8810732bc045814701063e7c4ff408380fe020c05180750c2603ca041c083226632bc04186c7010644ec226808b17fa32545fb83e307d20bc40a38caf21860f9c3098c0b182a301c0c08381194a127c6248c7f1a2a132c1ad8b2e828f32bc04186d5028e32840df8c950116020c0698caf089a2ff48418153049e187c64e844d17fa07340e580270402095401880870eb61fc483287e305c5095612a8cd4849f11340458bfd049e016c02b8c44849f11340458bfd192a07340e58153004e08040df8083195e420c06986c7049d09560e381cd04aa32ea0a9c1bf010632bc841844d01162ff464a80d3038e073402a86c702a6093e12782e3838e07346658d1304ab0954594424f838e073412a84e319762ca466a41bf80fe028c26b80d3192a051c0518055195e020c03f8c2b0056021c3ad87f101e601cc66b90651875051e04580830396071c0df802b005a093c57188e5183641d489e8c2f184e0bbc0a3834105c50bbe041824f037e00ac0168c1b15c641d461788e5227a309c28e82e38e3e30da127ccaf037e00bc018824f195e022c0e381cd02a506fe02e808b01a632bc0e381cd0b6e0bbc0df8f9f01d2031415882cd010e1d6c71987671652312484f8d12837f0bbc2db805d08da3254045808301a632bc258861b037e021c3ad8e3305c623ac478909f1a5d0b8e02e80d3010e071c0e6825505c506fe657861b040602ac06981cb039a01cc013844b0646017406980870eb638cc3ae8fbd037e34bc5fa8d0b1c6219c489c864f204211e425784cf227d186e14282fa89630174043875b0fe212c22dbc05d01a6021c3ad87f101463254041807f195e1b1c30985b701e5184e65786d5010516de03984b19962419464844778ce21c5a1b8c1fd0322416c3d042e38eba1d6c7f08e3308ee185433890151995022e657808301160bbc171802901a61b546508ca5064732c4184c4c712090bbe04186c7195d0b8e00580a300961b54171848d093e3462171cd090926342a0fec64f2249022e0058fdb010701fc0698caf07d2071c1f1808b03fa430c3538cad0932129446a89091a120b8c0058029008e012446d8c651982344c60182f70c8a312402b82e111b20bbc0418c090eba1d6c66a8fe10ef21a347e48fc704263fd4295834f021e056463f42ef830a061c57242e3889a034c65781c7039a2ff40628cd501d20ac4166866d1892330441f802f109a20ea11bc2010092009a0feccad011601fc65781fd089a0bbc11b81fd011632bc18482e3064616dc171844d08da2ff40258b388647022c0fe8309089a034c1918bfd0096011c024872a8647022c11b830901a632bc8618cd506e2016c0438ceb17ee12c2171ccaf0156034c0df81c7039a002c02a807b00ea03141668f9f1982021c5f88cd505c63122184c23703fa022c0698caf038e073422983230612002c02a80750c261b2c06282b1059a021c5948cbd110212c2309ccef0c263362184c323046e32bc18485b78d96336402d85b701a619b437288b70c27313440a88468b6f1ac465743098646190c229823703fa1134045807f01a60fa41f182f30612334467a805b0b6e012414c8c030cca2a922dbc0d30396071c0e68027018a08041588b2919790c261b88bf70612015c04384b18eb61d8c3f888531f5a186a184cc450612016c436437180fe031c18480e90cce336402d8aa68647022c0fe844d17fa01240238643046e034c6578799064631a485986cb18e10c8e06981fd089a2ff404580470092190c3cc807b046e0c8c3ae875b1f7a3f843f8877906ea1fcc862807b089a2ff402486430ed2) (ReplayFast.packedGroup 6 0x18b2681c3b923e9340620b8b9a984b0a8c1f9874e8c5b0c3c1c38c248a8f18b42a34cffa41a49340a24cfd881643ca190c7b30e9e0c8416449cb99ba0e8c4e54cfb88120faa61ac699186933d61fa8cf499f3155c0db4cf599623302679c6ff0aba1c8a1b0c38706c13236348807f05312fde2b58bf6945b3ebc44049d5945a275464681131c0e33cc6f14b5999ea2d645b04cf587320e245c14cf3a0ae412a678c10b065133be187832a8f5736346fd8ed91eba3d043d58e2299db106c8ee4a4582322912675c39718962202674c20104060a5a658c11f1961339e20f8fa699cb0c5c1bd4ce3883e33861fd843c99bf103c5cd4cdd87320e744ea4cdb8e1632447754cd988360eb421c4cd7823e3356377832c99871bac6614cd38aba46ea5acc38f16b105de211817699a3107c2d94ccf89ae0f943344c6598ca1e323c3c399085d1d4618b866882371e1c3e8410f821e046c3a84c33a47a058c61984b0999b091c1784ccb862e0faa664c049198f195c1154cc582ba13ba661c209065533061fa85c5023e075265fc40f085d276620b89d8997b1e343e68328997705542ef836123a207b2658cfaf065932b616a82d1195301248914c958092011c1a14c918dfe2faa647d0790e2d323653d89d5029a2e0a645c41d0b6532261f782c8990f1bfc77d4c8580160502641c405002649141a3804d0689305e10e8c169903101437c85cf0e7527ae63d80430685276e4ed857d0aea2f1a4edc9eb0ae6276a602cc81180a2e0a640cbbd071a27c263fc3f9207521fe3ee887e85e7081410182f298f70d0c630822898f308fc17a41e98e9e07a20b9c17302da009a63bcc7100ee0bc2638c2f705e21a1c1294c6f97362b841188b50989b31343a94c6d8dfe4672635d0c30a4d31a61f784308e1f1be43874c678f2e31963c2819892c325744b0802698c731848b1834298c30d0c330834695430c445504c5f83323176085920c98b33ddc8038be498af179c0fd4c558b8a315240cc4b71031315608a85750a1905de2f3817703f5314e37f84e90aba055429e4c51883e3e92619cc3306f509a61348d531c7a09ac72f4c4f8d6e1cea626c33d2419312e7ce842e989313a430fc5df0c3d31168c1819e958b171462249cf8ba6483419e873a84bf097c75c8ec71ad9097e12f826b04ee3ad21cfc39f139e2b12623c5c507e2311608a81d49887059c8f1433787ca0cdc1684bf997f22b141d289d48663100419882d10b5a0cec39d425f9aca097c6b34c4188d2198c02582ce984f100410f8c26939f0e441d289ce987f100437b86b90e6930f600a824c8db71cfc35b86da9877122c6bf4c3986220dda61bce3b1b8e0b9c72a4c358d2e18f2619c68b00e60942134cc3304d2099c6ae4c339c8609fc6a74c318f224892617c7d50f1130b603682529857042c1a5430d861a0d2a35ac4251f15088635a8220984f030c167455f8abe3e42612c14d06c107962e881e49847002c1264c21a4163f1c12680770aa126c6207838d085d0e7e4d8839f071a2ae24d8c9cf071626c260fc2a5080a1adc39d833b05a1307610b82d285971aa41654c1b87e21b9c5ed4c1782660d0a0f4c79503d130561038bee9827031c17b4c1185520faa607c161219130360ad84ee8a47160427685229817072c1898f8a81c7155c0dd40e181c60382604d2170f6e1e3a603c1290272009a602c3a3071e273a601cf9d086124f620983a3127a16d25fec3490ed21492387c4030e1d2fee7bc81ee97f30e841d189b097ef05440cc4bf587ca0f6c1f48b9e97e70f941ed834481c3038401346e9824a009a18ac3150dd12fc63c387ee97df0c4c0134bed85f60d2a5cfcfa321ea0faa5a3c413081e29ba59fc411167d2d160398252967f103c5994b39862a0faa386c6250c421c3216bc2d706950cc62008330965f24f48044ae5809611a2571c01d02fd2b266a88e3b00da0932554c2a5080201547c782ce954f087c169433185a20cc41f541e5827a0792358c5d10d612a961d18e689547104c0f74aa188460faa52ac21707ce0d0a4ffc3a3085d1fe620187f893b305544ddc5df03d926461cf843285af0f9416b4949880610d24a3c217053d0886200822112170a9416849098d821b0c31e490784de459a482c03922bd0c8e245832291e3098c604423380b608ca31fc05b0c7d23ae01e910691cb19ac8944865893a2192470c49d2049237e32f846289f7175c27d424f8c9a093a46dc093173d2366276921291ab037491448b989ba47a245bc5df24b50846016821091030fd48d3487388024702434c27714a9211e01a906e907f00ec884481b8aee27620e2c06121cd03f60e280fc8e2f0fdc38b4819807a44e240bc06722d105ee03c817a902b198492c45538946154a3d8c03b0f61201e03590429007101c8c247f98ba2467a3d4c265204d060622681808f4b107c442479989a219c417090ae8ef30ff40f043658cba0d923b4c05122011d9e1ff91fa8ea7174c913472b80a2411a38cc41f246d1c5e2e392568dcf171c85d92568dcb171c2178f9d24ad1af62e083f50af617cc409924e8d6310d40f180a502751a9e20281370df20d1a334c23b208919960a685f88cb3175c2e085f28c830e8c219461f9ffa07b2309c3e107ae0b422dbc40303c116d62ef814f03d916ce39f8fc08b4b179428ec7430c1d)) (q (ReplayFast.packedGroup 6 0x36042438d868bf7113422585fb0926127c78d45fb889a112c790848d1e7514b621281f882a7255c226844b0f3a14b40a98ca1090e17ea296c96d0f3a113c22885ff0a5a17f430185b88a5b113478689010a5917fe22784510bfe18142dc496d8f3a11347448cb9091217ec74f479d8f3a11342258e7b1cd63274247896d1cdd240622689011cfa1b6474449019f32123471f8e951ac6189c3178e590d361b5412b829305220a2c3678ea91cd238e47248ead0c8e240271fcf99091a18bc313869b0d9a095c36c86d31d2235647268e8f05260a4414586471cba38c471f8901807a019c48090149f33112c73d86d91cd93c3624d84871cfd3ba603382df214641926bfc44d089635fc73584911ce135fe243849d1d0132e6226844b1cf6121c74446ad8d5a11342258cb89877129461d4cb9997235cc2478d749973126c2448d7e8d5b128c3564ca587563ba22fdc5fb194a25b474a479d99721e7422585ff0c0a32747cc4cb9889639b24b6c6030bfa3e6221ec3f9087912ee25d8e728c0317642eb896c8bf7181c65c85fb0c023e623cec44b1cf51ab6226844b0952125c78c44618a0611821b5c6490f390d9e1b583668c2f071430b86ac9cef01b48524e0980ae12ac0434de780b200bc0c68273011114c61fe8f448a5f1be480e40b3897202ca01bc647006d14b67868e971d16124473f45018a0238242988e868a0314bc2968e0c89fb14046f284fd1bcd140628084ff1ced09d61388274a137192480a4f0d9e1a3a3424a8e7c9e1b129c2478e80886f0ffc21b42759dee09d47734ef79e1a09b477b50958c8a09c44725045807a0dd2812c5cb20494056160826d202909ae135866d2089424e0d9809ca10b0b7c12a4037806e4212844c05d005a064404447ff80b2063484144758ffe11d2843c643094a41ea822c695216241125a9cb5316fe0e245ae402b8056021a842c4bd08b9420e252914ea0ff1a241a6484d8cf209640e2884d028d40961ff9024a0fb0b0480a40f1808203c283cc11518ca2b12837c38f197d41b62f2841f03ed41860a69009070e319a82dc0310c8e0dd210ac0390c9a08523cec2c104de1e72654c33b1951412e03580412129411e823904b1b0940ce8198f411e3e126c7a3504b9e3e128c7a35047a08e364c2468f2ea08f122424b8d7ca06740cc79784871ea540ce236848f2065410e015904295d300bc574504580b6410e1318086a06f19e481b503b85220bea42bc4bd006e215c855475f8ebe1e62819cf2709123d02642c01719092b3e22a8acea063074c40985f0a0570ffc39a5027829a105c6a450258e821cda810c3ff2351407618883ab2369404e2178fff0bed3ff633f847c9fe30fb43c34fe58bae158c2f94c5380e62122606c5df18a50c8e02e832291c30994470475187621d421f4c1271819093e01c824e87bb0fd492742d987d2015435483dd05a901c603882d88feb110c3fa46e787ee1b9a7eec3f11fb93f7e208840f166925461fb81d68ac315844a88559129925d600a800b018915862b0856d12e93f7662581d68a2704942894fd98bb6175c54b45b5882616d243cc41310f13f462bd857713b90b5e16b84649f230fc48014d8f9aee3e446c74fcd87ee07527e4c4050e753f0e2fb8fff08653f0625e8da89f77040c0a04f9d84023e72728c5d30e75079620181e49aa33544728826b1c752a860e48aa08dcb0fdc3724fb18d6e32027d6cc0708693e9e2bb8ad08aab114431c862f0e1215527d1c0ab1f1f0fc40eb4f439f1e3ca42468f429f3b08141684f91891636027c7c499094a3c6a7c5c5bf0b7a2eaa289c4f30a253c4e2bb8a309dd305ac61c4d6b9ad6099c7624ed18ca6195c1a24ecb880a273a763cf7918d1387670e8f1506b63b4275cc5c1146f16fc2de8a3685af014416b4a918ac615bc548433788020cda72fc3f706061b9a72ac5631c8b15bc5f34dd5880a491439d490387c207da47ecc371c9a240c27088fc9acf08046b347598bb61d640f54ba38aee2e8a6e7c65d22e1144e189911a8a1f144c2874dc7903e14126b6ce4f1d16390474b8dcf11c239ba4a5c5770ade252a374c0470dd1359e10182949acb1e2c38b4d5388024692572c65b15c927a62bd89e89a93176c91781ec9a8f104c5fd49e98ac615bc4f442d78802012c02782d69a8b0f941ed834a9a8701c40398c3897df3e8c5f783ea9a8301bc07b4d3f8a96161a69ec2e105ba39124d2c57b0ade2692349c6930e4d34ee2ed84130f2717d43c981ee9a73103c1af459d871e294a2cdc7e70b3616743ef4d379dd23b4416f8f12974315dc2b78ba09a6b10548dc4d318b520422697c5db082648c2696c57b0e4934ae2eb853895c700545714d298e2e3e746344d278c72189c37d4d25813603da691c41315312d860a7856b08322d82690c3af087d347e2e790050e6d33d63778cf499bb15ac0a78b6198ce16d24e5c1e10df518b620b862c91b3174446c437180620dc23cec0890f3a4052312c0c3025a077218eccdd13962d82115c22b002e189418e4b77822a2dda68ec3b7043a026414a4cbb882e32ea68dc5cf0e7134661fa85c5233134560e081c313f51d460ae8750948b044c5224d138bce4182688c20b1c71343e71c8d0da31247dc39a4d0b841638b2684c2e71d95272e21489ca9a0f0fb419647d982324892316c7970fb2) (ReplayFast.packedGroup 6 0x22d444d84cc8ac31d1c2aac3f120dd1336454850f02a626142aa844d099a158473f44cd8a1e15544bf8153130a22a44bd850f0aaa180431385bd0ab213a474d8cab194e417c26689709153054c28785550b0d229606f923c90172084405489ba3da143a44ace9112da39f2431d0ef10851e5e1f68397085d18e61f788e88c6b10948c8462f8bce14b2287c9570a1e32e46bb450f82a6115c79489850b9e234c287840b241a14a439d89010dae35fa287c153130a234c7948863115a24046bf86d719022292009c01312850dc613983708043031c010401b8836006a0c1cddb1a123bfa012c3fb240d008669e8c3680270084009873f1e1a363c77640218026054c4c28f210d6e1cfc90288ad1a36173c6d98f2919c622a444a889b117a1e5c491401391f2054c4c281830b82008401280131e42143c421878b07ee07540858d871c9a155c26c88a48a1f009426c8153130a17dc1d3c557113d060e79088b48043054c009818300423ca44a6418382a6004c79488948043054c4c28f21115e009426c86350026226c2f888430f163ca445488e307ee2b1200dc3a72269004e0c1873f0e3218bc226801b002618e40108d21087e1c247908c8b018a039407781b3034e15420c1c62f0c721c1c1ff873f191643f4879850f030525b62688dcc928b18d42f947ab8af617ca227c3fd21f900960a9898511a636e474791f502a618bc31c83ff1ae61b4c4b68cd90e12095c790894508ae36e402a844d004a004c227829307720a241d98f290b1a04fc2e785410f5525b64b68d72928b004c01080c5128a37026dcc6a90c4e1cfc36f48578c8e215a6b9c6270e7e1b8252fc491095635ca0c1c0250036060c3178fcf00420394313844d1c1a3a1c7558dd114be391a64ec4cb1d0920b62f2842303ed157e416855e8c4f189c0a989848f3b039407b46278c4e1e743668c9c91a7234c4b34c9d9afe255a3cec9670f3a234e26e89708f3b3a54313c6270c6b17644b846278c6a250c31386d10d963274367879d1086212c3c587471b72234c2098411081e231c489892f03923e32469c94323de22d41f881d7085e02ac1d08c1d11a536e64b388f90e2e47bc45a479d89b217bc3ce89568c6b189c1fc86349b670fe475f46278da21b2c4b38627002600848f78d1b018a22d411688f9016236e46e182c11b6532768f788ac8c6b1b4431a862f1e8a1b124adc95b07b922964b888b5114a247c2ec89688ae315c464e4ce787f6339a296c0df0a593d4625c84b71b5938fe3a9851b241914567368fc11d1d143e49786ff12fd1146227844b08a214542878e3e9bfb04546fe4f4f8b8225a27a1c5b51ef223a26bfcd7f089a112c7368e7d09163a326bbc44b1aee39ea457c5c10b7a22ba6bac4991ae93116562811518893cee23784d29e5b48347f98e9e9e53163c22b4d659ffe10ba693cd651085346e2048f0d0d6e346c6934ef789ba17d244dc57b0ade226a13ac2751ded3c8e7bb89d8918317642ed88c092d317c440983dc9133044c0cc47978bb605341c990090f2e3ddc3c28841033217c408a889909ba25a2456c5c10b7e22b2790c73f0ea6189c31c920d087e423444f4555889a179c0b292430aa93c6e2e28f118dde3e4a786c4090d6e1cd277ec40923653ade10583031d6d3be66608ef58f221422776c6270c721bec774c5cf1db71cfc35b92049da71adc4854ec18e7e403a75fc3a721f536061fc8d809d1710141a34e4d8896114437c8e3f8b9e149a6efc48d1ab932ee18783890dfe32ea6c7c3b5087d361e22584510b9e14821f3c3e710e5360618883a7068d35de2268e891202122c752495b902617da4a2c8a9128a02c4471489992b6045444c4c9d822a40c244fc45712ad218e2bb857d113d1e6620f915c8bf70f84167445788ae327424788630f3224042fd479988ae327424a88630f32112c36c8e70993b112c431844d1cd5218e22b84890942126c22689011d011e76225879d09121254799479d889a112c78f84a11e911e6622b844d1d12112c2448e7a8d7f192483e45fb889a112c2fd8f1d094e3c622fdc495091e3c8a22bc5fb089a112c6bb82571b0e115c64e828b1b021afc76990331e42327436686d30f3a3cac263869d1dd11afe6c38457090e3a2a22bc6bf1aee17ec22b82911d82361c43180670f321afc6bb84571c7e095c2258f2f1eca051c3cd87f120ca1b3c7b348638d7e17ec6bb845705163b7a3cccefd0d7f1b6422b41478582051a22bce3f1b0e35dc12b85fb08963bb47268f291bbe3d7c3238d8f0da23d8477c86710d3a134417087991dd21afc4318edb08ae3f8414382831e22405475f4ca1884a48da35fcf5f0d3a095c77486bf1db6218c14188591942422a776c0eb0bf53ba63388ee89c9b361c245844b1cdd38fe36a86d71b1f3d8c6c3848b08963cba6c3c44d1cfd35de2268d771cfd360677a84871dd935de31786270d36112c74b848b1cdd328675f82c11ebd327664e8f2109163d3a64ec491090e3ca24b6c62f0c4e1a6a3cecf51090e3cb2356d0bf0a0d17ee225844d0d5a17ec3ce86d9208d1e767a18497095a128c78e46ad8bf61e7436c8c9d089a112c4b68489092a35e22fdc6ad0bf53276226844b1b1d11ee833847a92db35cc2508d828f3b113422590468c0b0d0416945ff9cde39fc2468d5a8bf7113422585fb1aee))) (q (q (ReplayFast.packedGroup 6 0x2b8456f89b307ba204c6714ccb88424944665427584ea38c265cc42107b20c5c18c89131971332e21082a505e2091c2048e111226072c6654e118812108415282d91fde32e2701c3f1200137861cc8d649b8b0fc43f387e91eee1e2c2fc818b03a937062c08dc08a1f0fb428741d38b8a074a6d6c11f1e351ad60e486b488c300ec23047ff84fe1ffa61dc49d1875368e02d90428afb17242be4bf580b62fd2297c4050a5d0c9e1438e76842b0c9c10a494387c2250a47ec20311f90c861f9832085af3f9c16b497f880625fa636c39318d92fde1c98bf6990700446414907806a241a60bc3b7182d368620d85b29a8f0e646a34d87a2b20b4a6b2cd650be531d62048c748307060c6f082dd1dc1273e47a89cf08123e724e7c6b711e9258600880190046007c7ee8c8d0b8225824e5c5d30e7618a431d89cf13960ef26b3c06520ca3aac82a8ea0991b171c7ee4c7d870a0c3c6834c758d6e3e72633c4091da530562e08fdc980f081c100909c93770cf41de490f8822243a4a9c3a11cbd22361d18399111924ae36582f48a9f069c0d9854e92370fc42e381d4911f0e8c1c7888e922f3ddc4dd48ef8752361a161cdc31b5a0b0c6d18da091d739247528e591cf63a544708dd291bb0afc4754727885e1fac3aa8203040215ec5f88c8d0e4d231e1f88c14918723bc17f890c915715bc4c248a18bb617042178fdd0fce1fbc0558f77104a07bc2fa80c709b203ca44bc2ff0dcd15f62f1857f0c110f562b58c6686ab15d483c41e98406081421288c6837f0fb41f788dc833722ac44b83dd122d05e62e981de8147246c0f480a3083a106c20f840d07ae18c400c80230c761c2447a88c3121e066c0df8179057b0ed48fa41bf84060d541d983b511a2301c450419b9186070c1518203040e080417e88d10766359c0df834300fe24ac4508953021605341c9857d1c2a384470f8c7d03360d6415e878507a9301e118814d1c250d5663a8c0706aa385a603c35b180e3b0a63aceeb180e3862495c019004606840bc491b8146106c49541e98146107c46180a3083a106c48d88f51256243c0f48c75037e234263ac20304020bf4118820b1d6907a6051841d121e23d4151891b07e6106c495830f0386107c2068019004605e4450814d1d0a37140638c7503d1371620e890f083624ac450814d0046006420f81790406380c16e8dc49d0b106c49588a1029a008c00c841f02f238120dfc09b037d376610582fd1d75060e35d818305c20b7c6ec40a39bb6004400f8019040a081c1ff83eb018a028a463c0df05e106fe1018201037d17fe46385fe9c9b026c6b34e438dd60cb271ac4131185319e2ef814f18cd33ae1fa8cea9b470b046d14ddb838e0814103840b07d537562ed85e117c9351e6a384329b870b0c71a82bf1ca50b0e16282c31c591c1e0b1870707010d8618783608133026410c82949b831be47bd4db98cfe42d26c3c23b1fd5215617b885505e10bce17b82f301c135fe20f90209aef05541c486ff082e3e126b9c2831859354618883ab068d159e23785668b3f13042cf85069a9f10446a1c2ff1a5130d661a87889a7b053c2b28d489a43109406f81f29a3f0bfc80d4d1b8aca17ca666c3fd0b9a45d466684349a13175c4c245098dde1422671c5650cb133368368bef0f491136152844c99730a947e5844d85e23e8422682ce97e3067c5f8842e994f3ddc2fc4c678826319c0f64c959dea0752625c4050e6d30d67bb9006984b0fc41d18c1598962b12607c5c5023e3be2603c35706a63b221aace1906aa384a5fac26320c92fbe052804700252e7e0fc81e387ae078a1b1c6f106c519d601c8fbd1fc219d48224ae980ea3f524c2c5bd0be51a860258ae508d2197c39d40a78d42029c259401380263df24bfc0131f5925ee0098dd492e3004c60a496d80262fba4b3c0131a3d1ba600986e892af004c6034173802605ca4a6c013181d038600980e0928b004c5cf494380262fd2358c0130d612156009885486c7004c1b1492f80264782484c013121105d60098174826b004c09a49238026491a48fc013248904ee009813a9227004c8ed4071802601c2480c013207923e600990048c7b004c31e40278026009a40cc49f103118ae7e9862b0965238e00590b691a7013488248c7918e355c2448d54918f128c24b8e6a91831cf471f91c8917b011423248b5a1ee0dec12648af8e8e0e1465f48ad8026359c61a484780da0a2c85347f78d020a2c616402b908e1fdc01548a980b62ba244fc6070b19226e61287e88c4f0a1c84946018c42119a28fc66b10f500f6323803d058249c2083c103020e0f5c21a450f872e3d0a0e9c11503a513360098421054a0c447c68c0b039a0b6464a80271a86333222bc3e507b60d0a228c271057e147a09fc013017a3e1a078c01301e2009c05b813e889b004c32e8854846f004c11b80a2889735442258d5d04c6390a225c27d04ca353a1d3c395060610ca0a9c3ab223d02d61cc8d648027255c22b855700260e9c463841302a62614460850f089a112c4b884df0bee240442080b512ce3ddc0f784cd08aa25ec2c085e908a11336313844d089639ac2688e74874f143c26683a7130a161444f43a7899a004c30083a70b822514421878b1eda042c72683f110961d1c837850f123e24bc1cc923d085e037c20889128c03) (ReplayFast.packedGroup 6 0x45647338eaf031a192c042875d1f7a117425b84b91d4e186c6d74193849e0bb4749802b1c1a01640168e79093e00c4043875d1f7a206475386d31d6500ae046852b0d0201dc01584851d0d00ae65a807711a638dc7fc8e67032600b473c82ed1d26127c101805d00560a046e84307913e3aca046c2ed0119051e0168e790daa395c753826f028d0bb636c8eb2811b00b473c808d227a38dc1768c53109223b40368e871ac21234127830685db023417683271ac10bb6749802d1cf2023489e8e370c9e3fe47068681196a016424f82811ba22d141768e5706ce09bc4838b291b5e0ac4052804703b60312140c0c70d3d0236140845101ee11446e882811ac2399c0c9808d005a39e4246803122921d6c719909f11cd11461408d611cce00b473c8cb500e60b944698e571d56064c71b836f1d2644cc36a8e871d4e123402e8671028e405c23c436f85ca3aac0168e790062127c184808c86c71cb475943079ba2358402e802d1cf200c474984c908ea021a140d04b00da21243408c2d0842447c1bd8041040601b43408c2d062e009c4248cb5222a38dc4238e9d005a39e406c8cb9011a11b42448551159a2da41058b0e84ab0a44059419384f2395a027c71f1d5d00b601681931d46013c85b424f84de395a059c0b31c6d065e7068bef1ba1064e016874b005a3dfc757871b1d3901e60598e46805b00b472b4051a0c6391a01ac25704f60a02016c03504a9000613e802d09560c2410880011d0e38340c891471ccd00d601a8dd100a23a8c6f48039005e19141388e4700f235841838ea7032e21447f088a7049e36bc7578ae501d20d8c74981931d55065e6b08ea304e20dbc0cb8e8686df00bc42d8e46860f35840178e471d4609c401c86bf1fc221440cb885b1d0d065e24c851e80f300bc7238ea300f23f84428885b1d0e425412c4079914e213201acfe31c6e00bc72380511d4609c46f4803900f20b6c1708eab032e3a9c35f8fe110a200d41838d60806b0144751902d1cce0234335887b092a00d2183c0511d463f8c71b82711bd200e435f87a10ec600bc7239149042221a42568e0d0e663a1a0cbcfe31c6e00bc72380511d4637a401c807905c23aac34382db04e2196c8618daf114e1e843b18467001601141288fcf1ac20a7c108836f1c1901e622880791b5d02368318e8680f309c48618ea70d7e0b043e240519bd2065c6e88e57011a3a1c2408d61005a1dc4723802f04c638dc0288fdb0cc601e427b8e0d030e03ec11982111cce1d741478777217a331a046ce571bd242046d783071c8e3f8c0468e36860f00bc12a4281a126399a0cbc19704ab3f8c71b41979bd202cc7238e57210244cc6d78e87011b0afc01c808d1ac209bc02e83070512399c140819703223a7483a8de8816700bc72b40359d3a417438e8eae805f00bc6b080351d0e02cc73c84811d46191486388111d563a9c160869d04aa37443d487a710b21aaa12ac02f1ac200d474380b31cf20114300834c816700bc6b082551ba202cc12cc0eb1d2502ce12a8dd1005e358412c87af016621323d7c0351d0e00bc6b0806f093a1eba12ac02f1ac200d4743806f04aa3a4c47087af9fb63a8a12ac02f1ac20954135c0ed1b5d0956030802f1ac200d4743825922e61e6c3f89065038b431c755402f84d63a8c0e28e79005e00d474382550ca909ae0e28e790c9e00bc252826a846b1b2c74941c580b600d47438259038a3a8c11a90650f523aac3f18dd0846b00bc3d38fe1114e1afc6d790c31d4d0716017805b04b207143d78dd105ba45243ae875b1fc21fc435f82351d4e185486191271b5d1ebe01a876da2663a1a32ad1331ba107160e28e9d09521db474941c5806a3a1c32a867f005e09644338ff51bd2383410881870eba23c47f081c51d55095616e82590f5e1afc75382551d461b1c36a8eab1d26127c70c425584b219b425282550fe239da3d7c05b0f361e843f8876320ca1ea48a48eab1d46127c3678e928edb00d474391331ba209648408daf057e239c03084e2806b0964033876d0f5e00d46b08493091a3a4c73c90811b5e0afc36784e31d5500d63d7883b1cf2121c01a48a98daa3a9a41dd0cb0ed91ebe3d78d61107600d23d7c76d00ce1ebc7498e851b5e241c3248e191d4e1b1c75547af805e1db412c87af1d5622a43ae8fe103893a16017876d04b23a143ad91491d213a1603387f120ca239e3678eaa8edb3a8c3228e850eda3584017826a8edb3a8c742867910763a4c473876c9d0b3a8c24c84911ac200d601a8e928edb3a8c3b68499006a35823b6cdaf0cf209647428d611cee1fc43b68e9181d2374273bc6451ced3a16322867904b2375c73bc84f0d29394610986ef0e5a3aba6ebc7f101ce1ea46e8483b8cf209646eb8dd110763a8c473884d81ce36ba41dc2590f5e3aac3668eb2838b1afc3638ea6806b19e412c80ed01d636bc6e882bf006a071442687a71cf23f84865883b1d45387e2a8850115993866454902f17e9064e333820309560c248a186951d0e01644298e0d0ec62fbc0008de903261cce85c854b1d390dc63908e66805700ac1b88daf17de37a2329c40b1ca1194632986510e65078e0fa81f30b4e078a70bc33b2245003e007800b02fd385607d835703120562473c27111cd331605c8913026a3312709c1cb12260b62708cab3140e)) (q (ReplayFast.packedGroup 6 0x15c143837080af395c74e8057006a000c751804f1c3e445c1b8403580063a8c01a8e3704e2395a01ac257009e004c723806d00063a8c01680431cae09ec01a8e671d3a110488b83270a02149427e85511789016e1388035008638da02bc0031d4600b473c803f0082010c6d78de91c6e13fc46e404f80260142015c3172411004e0018ea30026099472b4013805a39e40018ea30c86004c7538e5700563a1c4648eab046a000c751866d005a39e432188e5109e21946eb8dae8057395c0018ea30cda00b473c80571ba200ac0274057805a39e40018ea30c86018443681c4809f36bc43282588057000c751802d1cf203b40738e931cae23846e84013805a39e40018ea30cda190c34a88511f7a00dc6d7884f1bae395a001c0031c8e02cc0158057002635840168e790cae010c2408e87009e3a740388de900b606cc220809d0d363abc034867b0f6237448348eaa80b7004c6b0804f1d3a120c706802b00ae000c02d8e4680e3004c6b0804f1d3a120c706802b00ae000c723913d00b7399c1be835300e22ad2027c05b1bd244f4027405b80b619ec75580131ac21204743802b00f23a4c0758dd11cae1b5484f875f1d4d01e602d867b1d56004c6b084811d0e00ac0018e47005a39e4263903910023ef422d84b709723a9c81d8dae809f399c02b9159009d016e02b912e8057015c0098d61005a39e40158e9d0912120474340578026358400182551c8d00ae0158e370cae015c8968e8680af000c72380571cce004c6b0802b1c6e00b473c84871d261b3c0758eab1ba2134402d807184c2395a02dc003002635847238e67090638341a9837d156d015e0018e470166004c6b082930366000c723802d1cf2195c0218483225a1a6c04e8e0d1d0e19ec0348e57090e3aac6e88e9301aa22a2009c0031c8e00b473c80131cce015c2468e871cae00bc71b86571831015e0098e670006391c02b802b1c6e195c1478e5717ea438c75540578006391c05987ad0ec61e9c7de80031c8e004c733802d1cf244f41478de90f623abc6548daf1b46395a009c0031c8e016c0168e79006232cc65b8267005638dc02b80130f4e1eb47de8763100a18fc0448e9d030a06440c68de91c1a03fc43590eb1d0e3abc81b90390c96177422e907b095e170c27c855e80af00b473c80310006391c24684a31d0e3a74435913300e23832009c0031c8e099c02d802d1cf200c400980570ff9004e0098e8700f244ec706407980263a1c0018e47005a39e4018913300e3395c1198dd08027000c723826700b600b473c8031203e004a02bc765010d004e0018e4704ce41cc1a88817107a00ac71b90372072004c75386c71d562fd472b40138bba016c0168e79006207fc6598cb70c8e416c22e84e90b8612bc00988350eba3ed431f853c802712bc2ee8e0d040200b473c8443196632dc27484590b8620d47da853d107e37a402b804d0e92027c06680131ba1015e27580fd099d00ae03c8003805a39e4001825705160a141448d611c6e399c018802b091a128c24f8e871d3a3a4c43591331c1a37440c6916d0eba3f840a3402b805637a40168e7900060a1471b864f0516358401882891cce395c12b820300ae3a1c02e89071b5e01ec3ae8fe1213601c47538e930d8e0c24755407b805a39e401891491bce065a038c02d1cf2000c1428e370c9e395c1458d6100ae3a1c02e89071b5e00c41448e6704ae426c75386c701d23aac23b8dd080af00b473c80030516358401882891cce395c1428e3704ae015c3ae8fe121360c94753805986c63aba02bc02d1cf2000c1458d610062095c8a48654805700b473c80030516358401882891cce0a1471b8257032200ac3d0876322da37443b6848d211100ae13981fc800701c40018d61005a39e40158de90076395c0458dd100ae01643fe876522da0214137848d1c6e1f1c74340599cae016445480031ac2022c6e8805700e200ac6f48681005a39e465a864720b23abc23087b1120a12f42468e371b5e3a1c024807b2209022e03880031ac200b473c802b1bd200ec65a807305ca44cc7558e87091a01740458ea706d6215c71b8daf00924412045c6d500b3000c6b08e9300b2399c72b827906de000c07b4059800635847fc8e0d00b200b473c849f00e200ac6f4803b0d0202143ae8fbd0f620232038c0031ac200ac6f48191030e399c7fc8e0c800700ac6f48681196a445471b80711b5e000c6e880f50daa3a9c162802d1cf212f401d810d0ed61e8482c82151d5d000e0388daf005a39e465a91151c6e193c0368681005637a41728e571d56000c74986d51d4e12f4855885d0ff641642308eae80070afc0168e79000603c2038c0ed01ce374401f806d1d26022c03880f19fb63a1a038ce0d00be00b473c8cb5222a38dc3278681185a0d3c036802b1bd211b424380f11d3a189c03840f18a021fd2038ccb5222a38dc0158de90d02399c038808da0b23aba045c03f005a39e465a91151c6e1a04616806d005637a47fc8e6722de3a1c2438c290352395c74e826d221901c60168e79090e022c1368e5680571a04101802d196a023429582ed00563584423806d185a01048668e9d1092108428080ff0342201c1b9802700e207e415585af0b4e16c41f580a903b603c419f900c80570bb4749802d1cf200c424f802b1c1a01640c98e37227a) (ReplayFast.packedGroup 6 0x3eac02c920d0216376c206803d0406080436986c70ea61bac4dd829501ce39640c1807111f5006646880371f5600640738c75006e234401187f9007a018c2e980590032007c67483bd1bb6102c21080210e721cf449f920d0ca61bac08586370c621b140384021881608140e3805900461fe401e8ce9077a0db40008ddb08420e0c00c807f241a042c0318fab18ea039c46080ed127e430c0df80210d9201c403d871317e1008610188ea803f234401b8059241a042c01e80631f5631d410182931182039c00f86d30d8e1d4c6e98e591c923ab417a86eb00c2008433980712045007e46087f900b24834085840b0ba631d401e82030ca61ce4375851b0d9a0bd40388915112224c447d893b073a15e469b401980461fe402c920d021600f4031840b1bb6174c63a82030032080400f829505320ef4210806d0ca61ce4375873d0d9a24fc072807080db006400f86d50f39008e02c82030046080467f806d052a0a6476586d3189901b6011805919fe48340858fab081631d401e8203040e08040368297068a1bac7bf80e7010e47bc36382f501122a9403d4089840624d4499893111f611540108dc8810f080c100829700c631d439e86cd05ea021649f807180f601c446b890d07de0e8c3934071840601c461b407b8406222c44482ff186d01b67d58ddb007a080c7658c4d07521b2421380e705e9016631482030c7608048f6921f0df6194c3a986d301360a6201bc037007b31d40514037916224fc468806d00b202244e7803700f600f43728962807b080c1008383111e0a5c369803c806f22344e783f1085e1b943f4878b006d01664688059010a021a044c73d00f5021e04d84e501f1021663a8011003e031202cc93f00b201b44688e4d116226041c183f1085e1fbc41285c11fba02ac04d80f9114213642fa85d9117d016603688d1127e22c4318863b00b21c240008c7511ea01ec1f881c1040608040448085010e38b464b8e3b1ca610c415d87e70fd21f7c3c5835912a21704493408780f6022463a8086811308040558dc30dae488a043ce4d03d20e0c60a88c2810b1b4c4b0838319d101ee63a80110402007c72c8e39139e0afc0628db080f31bfc000407185fe273a036cc750146018e49f8e3503d2243a02ec5e500b7172c272904880b318c4101863b040e108c91b870680af3d446d34051872a397a027c0b118121c5a01ec011004632041d48141180d00ee28a8f51097500de0cd895c806b109467d402f8436242a016c769009a1492009c7290e01000e02f80a10e99000672b801300063a8c0168e79000212946b0848b1d0e01bc250805b1d39004e0018ea3005a39e400084a51ac21274749848b1d0e431c755802f1cce395c00987a710b21c747598eaf0e5a3a9c855826a8027000c751802d1cf200042528d6109163a1c0098e371cae010c863806f09423a7401a854b1c1a359c723868d05060d346b988ed013a054c66590fe806b000c751802d1cf200042528d610916433c7434013800200b473c80031d46127474984a51ac203b46d78e5700063a8c0168e79000212946b0848b1d0e431c7558643002500be0018ea3005a39e400084a51ac21274749848b1d0e431c755806f09423a7432181b301da395c6d7918d1c6e004e893802f057e1e7c72387c30d1a2a7c1a68dd08003004c6b0802d1cf2000c7518643006a3ef484384f7009e3a1c000803b00ae3abc02c8ea7006e36bc02e869510a61d8c01e8e670e421ffc74e8eb31c1a181c69f403d809e3a1c01d802d1cf2000c75180591d4e014471b803d1cad01460278e87007600b473c80031d46190c0098d6100ae3abc01a8fbd00b23a9c01b8daf00ba1a544298763210e13dc018833b247e014202ec0031d46095c13f82771cce32a471b405980b2015e00080031d46004c6b0802d1cf200d47de908709ee154c38e87b11d3a399c7598de90c0e06c42c74051869a45246e8403b800600ec751400180023aca01dc66d00a100060098d61005a39e40018ea3006200d47de876f1d2612e46d790f11d4e00ec0278e87210e190c02b8eab0cce1a5442788530fe21d8c7048dd100ea029402e8e3704020d9402482cd018a395c4ab90851bd20004723405d9fc200b473c80031d46190c728403b80063a8c12b803a80af00b473c80131ac200c401a8fbd00063a8c74990f10d923a9a027ce5700063a8c335802d1cf2004c6b080351f7a421c27b827d06463a74805866b00ba213c4298e330ec6217c841852b030a162a01dc27705f638da01ace5710a220043ae802d1cf2004c6b0803100063a8c321827d216645247558dd10fc63a1c191805d0cd6239474e847921063a4c2958185060d004e0168e7900063a8c32184430026391c036804f1d0e19ac01a805700e223348538de9007601e4400885111ca42cc7498eab01da1a1c1728eb31b5e094c1288dd10c0e018c05084790a56161c2c684f7243606cc0d483751406447c3fe810f155d01e60168e7900ae004c723806d00e2429c6f4803500063a8c32188591f7a3f843d88eaf00f2399c0d98441135a19d471b407980da00b473c80031d46190c65a90111c6e3acc02186610452440c15886871d561cb48508ea680e3004c723804f1d0e395c0018ea30cd600b473c82831c6e00f475382871cce1c7402c405780063a8c0098e471d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x76c2ed80e50b820cfc1a9893906b209642bb894e86b30e3c1cc89250a5e24621a9c33f03b6176c2b1814901ca170415d83d107963f94425874706a32504496878706a10cfe0ed85db12fa158c0a4833f12590d46297891c867f0ffc87e428d851a076a101c0e503b6170422184470d521adc47b80b10e2e080c3c7432781ca112410d432589e20c52191c113073a3e52072c1cf01ca260a184c10b02f10c1e2f3806503f5039607288b285df0fb483740e5860e0bbc072430781ca47b417dc57b0aee224a177c56f12f10bb62b182ec851b175c14641e183c2486c1ec83d7017a02dc14542ed8ade25ca00cc019247604b4091828085cb101c8db401982ca48dc91d801907be0f5c06d84351a620332166c5e7050207d41728b9e84fb0a040fa4235888611242de86ad130907a627685d10df2320409e8c6b03c903960e78983046a07a44598449088e09f407288c50386176c82f8443241a32ac3a58c9e81cb179c3cc841f1f56483407281f684fb250445982cd0ba60bb41d1827c859b0b34176c28504b10b9605b8064859b0e6448e41e983d225f215dc449088e070c2ed905e851b17644b542858bb225ba0b7c4f302de04a486c41e9916607a48f6828482cf05740b380cc85170fa4140808703e50a1614281db12f2483408584430892141c411880d1f5602ac221896f10722592142c1cf050a25dc2e1895e83c70a040f142858b7a16fc4ac428181b60a02141d23d04ee0a0606b8020829311242228148845325e42eb8443089216f4455822904b2210c38a8dc683d307a4451427b84ee108c2e881f303f205b42d880cd00ae08ca13bc0db246907a60f488b284b3112422385f304f621041e583c90fc107a612c814f03d225e44628151029624b486d840b241a01ec03a827684f711242238d65079e0f4482f42778886111473585191cfd09660ed85d7088a112429d8fb5108a17cc11ac5bf12c908ce01e909083d307a44594229889211146958fb91a1107fe11882ee83d3110c22485d30816076c2eb85bd0452207c80c41db9306073e0ff81db03d209dc0e788b30b9a3ecc86f80ab021625942218449088e0a020ffc259039d076e11a81ff0bbe08cc0ed827b029e228a13dc27703fe08cc2ef81db02aa10ec49641db839e171413b84430892111429d882b103e076a119c55d039d07fe0e78233117615740ff4233839e156c46281ff83d209dc0e78445088e1e9483680c702960a344b741e992aa25bc26d8964839f08cc4a081cf12f222cc22184e503d216144518741204a403c28d8517123a044c6f241e98e8218420e7c23512f21d043bc83fd0b9a073c22284471c7e183430881ff114625542ea84d90ad207a44b7882f0eae13540688f45122108d64be827b0afe25e414189650bc6172c11a84d90c1d0a0e3a082768503170c13fc4c11016141a11ac5c304ee09ec2ab84430892111c3b390250d521bac11a41db83b6141213dc23304f6250213ecf89114509ee2f185cb0e82183213bc2331281081e103897c846708cc4b242738e7a403a0a4c15513b2052429d426d88fa3f54310800b08cd08ce11991c884d741fc2a6426788ca118c005911c84b725e412cc57312a908ce2218449088e155c128897d04b222cc12d89790b86099c46282331146483c48e86ef0a0a1cf48f78fab10461aa4055820284cf096c12c88b304a217944be84430b16483c7c0920d08d62474496870b03620e6437f8f0484b7096446088b284b309444be855704b21614451823300ba231212cc95509ca110c8e588f712de02c426d8e6d22ae36a212ac411112d094e31184b284a3178c02d424f814e041a11ac4bf10161412119c5df03d205242da4229a3d610d210dc6ef181d08561e38c6c840f24b4102c70b00f1080e40684c483ff07fc46242018bca173430741ff81c222ca0fec6a90ca507a62248445029e14ea0edc6eb204907162f391be837f142c2c9850c83430e8c0cc917b0e45066e2ec8d64810b02140fd41978af63f0a0c9cc810df22fb20c8c31123ae0d2c1d4916283070a941ec831705a23e84024802082eb174401e852682e70c447454147910230bc1b04057819a43b4054403b8076015a09fc123019904ee12d826d1d8904d62f2808903ed043e0b1923d036a035c06d8062821b300c0eb4107838e041c2dc40ff9dbe0d6c71240fd81be0bd2008c011198903c60088e1281cb00445f740e18022333206ac01109990336008813e816700444bf40a3802225ea04fc01112cd023600886e8811700444ab4089802205ca043c0111299021600880e080f700443584071802224ba036c01112110196008817480c7004409a40618022248a02cc011123d00f6008813a806f00444894027802223e2011c0110c7900860088026803f019433b401983ba077c1eb85a703ed004600882570c6218a410182010d3638aa008c01911a200dc01e8203040231d46ed840b1f5648342068423084a042c02c801123de272c329873d052e0a5437586cd01ce00f4042401191a200dc02c80191bb61094211920d1f5600f4101820100ba007c674829913760ef407680e70ea61fe436480110b1e393c47e89da8023234463a80371f56004410082030032376c211842500ba00f400f829900b233a41de87f90b1e18a423380e701da00844a58d6c8043230c49d401f98ea) (q (ReplayFast.packedGroup 6 0x33ac5b98c251f622f82130c5bf033e176477b88430f1609844e386b7142a10242f381c91f1e311c05582d5054e0aa425986371699098635b85bf0bb23bdc425874710861e2c204826108221e5c2f384bb143a05fc1808a07183a085c05f80b90c2605ba25dc3f113fd0986208899907e23db47c79003021602ac18082d305aa26cc10c83e507c20a9c183806524120a020eec3f1197d067e00e8bb1145e275c921857b0b7e2ed42ec85f112d2210c422878b103e1e1438b819f0e2e2e145b18b0907263ec435b8f0d17721bac08a81d30a1a02ac25e8c1d07823c5a0cfcb8516c62c241c984051f621adc5dc811503a6067c055807f183a0b5456383c107c2189c130416f80ca07da09cc3ef1a3d04a601b8f9a814f179c0b780a7017a02dc140806503e9029e2f3816f014e078c03282810975041e01b82d4814f100c09c81dc803b179c0e385d308163eac906924d059a04a40958107003a029c27e44bb83f20f8425d8b9e84d3022c0bc404d845a0134024817883070a940c1422b845631c2130c26904c1189e90186268c7b031c0a587588c77393c72082631ab5189e0bb8c3d0c4d0fee6c68e23030e37ea147c3fb0d6e0a3c36d443987f61adc78682d505a60f8470b8438851f0a3c168463789da173c2dc43698e061c141b446318d32008a316c7111eb5189639c87350b9e48fa0c1c247030608dc1f5461d849218920c1c3190492060a1b4c3690c3915c62e085708c530f9408489008c4f05dc61183068c4b1c141be462388ae3e6a282c68921310d262bd89a884f3085c1a4402b82e200aa130c5051ad609e413042cf9d2e39041328e4e8397072c7eb426184c235a205dc2d50cba0b3a054c021017602a230ecc110045186e2bd89d68c330344280460d8b9e3702300d057201917962008a548ba315ec4f14579881e29c22b9c597115515a62088b488abf2f5c08a89e28aa715bc51e44d58bb212bc26e84d48aa315bc6b2454f871e3f722a6c56f148d14ee2bb8a808a472ee45b18cc1145d147e1f0923684d705942f3826b20a100d615280348a2f145c28f848b1bbd147e74084a51aad145e7358e710932355228ac7151eb9142e54a85f9177114262098ff08a0b35bc76782631dcd09a636c82688a03176c3c944fd8c66194a27cc2171edd13ce1d08301086513ae46c91cf0a45133e188838085af237c16b44cd9b1230ec6ba8f18810b109404244c9871a0e5c5ad44c58c5616e225fc6d705a512ee2d580a8803b0074279918682d315bc5eb4093876e085c049921c82bf212c3a38ff0818705a40af40bb8176030a25cc6b71f41120e2bd89e688bb16f422e40b587da02d42fa447987da378223bc455174d11d618b8cfa88cb1adc32944618b7a16fc542445d8b7e2f5a0afc15f0041116e2ec84dd23e50d2622b91c30691116612482f488a301b417a4449802e002c0a24447803a04048a84445a4420d94329444393d22faa220c10505e110c62b78b20821b0fc408644078b7a16fc5e940c3818600821fcc3f107da2862004c15920a60022101c57504050f262e085bf14710dd637781191a0d0dce42583ed115d0dc6187838919e90dbe60981ee86db0fd40eb436b88aa13021b3c4070c490a362ed828c86c715dc59e4361881e2e621acc109004100162098a96800700140014009800a00221abc0050e890d4e002874886a30fe47a2403b8076145219fc411169d0bce1528407084a07241108b39184e01b460582f2864f324400042fb8bb22792176c5d917c50aee1c68b2e851b17645464285862230ca12dc3d918650966901824d00ee437209ac5cd22ea10d40238423026a0294442418380e2060a11ac5d31db508a6626843e840f18b48044203823214220edc5891d3d065e15f8e3882ff0e8c0cb4105820a05fa0e7c3a31ac905fe03b817e81cb01b417b402d88260bfc7639006803708948c4802c800f02ac7ee400583b60a14003825b000a25044bc8327123a03940ed85c108861124455823504b2210c0858383071e207c49682290a09001e0ed800700360394002894107e2076c2e081c10892111c82f85f304b2212c1e883a3071e1d1c1a888a280370a140ed40138ac2212a002c013000a231438c897d051a03940ed85c10382112422284470ac6081c82f923d15d2328a009c01301ca076c451801b12f2045414282348037076c14280e503b61af448e8c8104062592009c2fb03b500160ed85db01ca170400d800500260aec2f983d1079621044218d491eee1e2c0ea810b039e160445188812012062448e892d04b21be46c08940839f03940ed85c1002632ac15d414988261b92009c1db000f15dc4aa400581ca076c2e08013000a0f2c003401381ca076c2e083d1000f096c15d400584b6006c0ed85db01ca17040e78445057617cc6a488430f1607546558ca30a86152429f858f0a5632dc0098c9b088a328c0038005030a153c600814902b20d6c8318c9282931114651861d0c321dfc82988710ec21c04108834f06b6095c84b8c928027001430c83571c2a1e04009401b867e006c0a442298dd605ca0a4c1db05da2504114897c8037076c2ed833f01ca170417682bb07a235240a585f3108220a4224844512fa052469586fd12f224b4193801b12390cfe07281db0b820cfc1a982bb039e1634655435383b615ec2b1889c867f) (ReplayFast.packedGroup 6 0x29f20b8c40b0ba610840e38311032240a40b880a300c213c4381831482e30c4421086c30e0a0bd4267837901ba0e0c0b842698396007418484510bb616fc13487ab0826176c2df88411eee40243358b0084d3176c2df87ab0842114420585d30826176c0e3884110963ddc3a385f903de052c06384c1062240a40c882f507021b0c3818061014506460e3840b08420c441f582ab2052174c124824701460164134808b0d660642260c4130f2e176c3358af6817702ec42a430983961984184447788420bd492482470079114606084b8861300742ed85bf0906186c421902710122e145da920d1f5612bc26e80ab016e130426186a90ca6065423b8bb8832b00f437a86f101ba091c228418f87e2065435f88e90f12063c65341959eda0fc435f819511d1072e0e586610cee1ccc0e583088e67072c33087330cef29c44fe8a7d081e19da399c5db039619842df801d097202ac241884110863ddc3c59009144e3e3c5c243098bb61ccc24141cb803a072c0158a8f0a521c720e5c01d0cc200ac2ed85bf0f562104421884b1eee1e2c3a386270bf20c2450783a30395189e3138a2e8c731c5c5848c471645072e38b8639145d00ae21082a5081212e466580bf0172037401081cb00551cd636882f48e6721044218f770f164024394433198160cc435486b900aa2aa459c803701ba215238dc6b706611986645801c890716fc2f986b1090515c67b884b68a8f16fc3d544b791021c5c57b433b91022d6a01fc0f501ee00fc062428f8e7e0ffc78686b71dd20b541688ca90cc20cec2a3828e887315dc2f7432f89ba2a3a137c5d9163d08d666889a907fe08d47748f0d0d6e27f454a86eb04de2a3c2ec84dd0ae202ac21c426f93fa26a454a811514d6050c44083f506e20e74607878d188a29c42cb87cd104233647a7832f18aa294413784b71bd9091617e8d0a825747bc3598235009a1d4c357802707fa3f1420d843f1f5604ac1df80cd0d2e091404882988ce30f842d9443985a6307410f84388447170451d401d84462d0c00e82230e363344338471b8e7e17042e8845d147638fc74f467184462f4454584190ce11c260688bd08a53176425fc8130d610dee32385f48633025c10c84bf01f1041e1bd837d07ca0c5c18c8243048201c408342239fa2007411184e10e7e17ac2948cd10e7e16fc51a89dd1506409c2ed8b870d7a36cc5b54223803a1cfc11185eb0a51088e111801d0bee210c3c588411eee1cfc2df85eb19a23a7c2c78ee90e3a401c38d4223803a1cfc2f582230a53174c3a990df0a523a7a111c01d0e7e16fc6688708804700dc03882d505a60aa4480822300451ca6513871716011c9e4ee845513d91c86520900713f91c7e1ce88988e3b296c38b89fc8e131c244e3431580b20c5238dc9e7151e15ec2ed90270be62e4c421841b1b661e2c7e28b7311022902384c701142a36cc4ad8b2c8e0f17643584701966a409c53146fb938e279c80389a88313062443146e98bb63592054c90101510dd61d18374832710140c946bf8b823712358c5bf1ded0c8e1fa8322888b012422246ad8ab234222bcc4130af112e620484b88d3f0a9426b44e3884223ba167c2cf1ad9035620080d484cb0994271417f88ba05fa34ac409189d05fe0e783ef07da2c640bf8b6e8d1b10442098a5c8cf710442098a628cef0e8c2df8c2519d61b9454a8a6b1f62296a33ac3ef1ac919ce1f783ed07e226fc4e6817f133100763398bd10ce6007426f8bbe8ce7007427084dd178519c65a185d101a2232a336c5bf039d19ae1f781ce8a8f151c37d466787e2073e2bd81ce8cbb10445a146058b820fc46b241dd871a077225dc4dd13cd0be617c8ba909be2e7217cc4e105f10bae17584cb05d10d0620280590e6d06864cc8717137d05fe06084650d6e181200ec3410816197400e841302fe2d0c4e3857b097616fc2fb902707de0fb44228b3515d62cb43c287550341190e2e085bf14250d060bf865d003a104c321401d82fe007453141a18622030423281790dd6042c19e83410bf6068232ec17f166d191e2ec8a8e86130fc47b6818911d105fe3238309082205fc2df85c108ba28ec25d81e907da2dba325c4570dd6042c0d0417f8612191c00e865d08222a3c0bf857b09760c0417f90271a920fb456d8b1f1726052c3258b728cbb10442ec85f51082212c7bb8747200e09840cf879714b629ac52884bb0d6e0fc460e80c113f90c2618485bf17611816302817886130c2400e8f3d0bea21047bb900717690c2600e8a7c82e3052c0b88199019a0c22323c6470cab16fc4f1464b8d6e0c4427c821707520f8415483e306f61c1402c464793ae00744d48d3b01a2279a322c2a7055212ca30cc4190c31190e4e3850d142918fe208899913c6225c4df46378b7e16f44ef46278e2e2c222f8c3ef136115a6421878b0ad114361f884bb8af60e8c809419f8602264200ec01d033d098620885f0833f067c1308b43097628ec5e883f10b8210442ec900305fe2c6225dca3b13c610442e08ceb0a1a17042ec85f510861e2c7b68b6f1f62157a130c19f04c216fc25d8b490bb23bdc421878b142a15a638b8aea897712ec5208d4f163d12ee20885bf0bb23bdc42587470ad212ec50785f185fe31a225dc411097515a64df8d4f133109862df819f04c215a44f38a410a1b))) (q (q (ReplayFast.packedGroup 6 0xb642df8aeb165a2d241f783970f2e3eac90684af09ba10cc1e680ab02160dec26142d9882209843cb8af6855f296c1308a62833f46f459282ed022e067c00280df1a4209ec0b68cfe833f0bb41f7866c822f0fbc2df833f039d022e06083a9042e3e6c22b82a70116024412091d881e71ac45f140bb80f216fc00e80bb01e6045c5248a27141e175c2b2838d081e19d208bc3f1022e338c421884b0f161d1c4d88728822f0d845cc832f164903ce00e8079017616fc0cf85d70aca17cc420884310963ddc3c587470b6a1c740798a0f04c2285406f81170c82101455082ab0622072421190290606281c0cec3a904d2333c6418088822f16fc05d819f0bae15942f9884b0e8e283c1308a1510823ddc2da88430f161c7442287550f0a203c2f58a1d072e1e5c1d383cf07a2384411d80fd14821aec25784dd09a6417c299847308de11c429a87231a5a06740cc86ed022e450a079c079003a02ec0cf85bf0bae15942f988411eee16d4421878b0e3a10a41f884b70c723db40eb8311021602ac20286f91902403c8eb834b15420ea48ff86a30dae373c00680f301be0aba0cfca49164a0bb438b878b1086151a05dc5bf033e0b6419d85d70aca17cc420884b1eee1f543a385b5078e02ec4fe8a15144e0a9421280df071a103c0a882f1197e08bc1ae40bb8be6210c3c5840107e2075c56280ab0cce10342078fdf0af22e5c15280df0392320459c80ba878f175c2b285f310821f5420883dd078e0fc46368a2687bb10440e7433b8b7e0b64524836117320e344638fb117cd0b6626482d90bae15942f988430f160f74207833b144d0f762f9884b0e8e1e5c6b283f114390b661b08482833f16fc1ee8311096a175c2b285f31082210c7bb878b0b6a067c16c89fd0d6a285216cc31107e2075c56280ab05b21ad47d88b4c85b3298c16c8f8c833f17cc4258747108a1d543c28311080210440cf866713fa281c2118aa1042e0ea43258872896b0c445248189152e12d435a8b4e896b12d426e8be2896b104428643dd8b7e12d426085d70aca17cc42088431eee1e2c2da83dd09e2037c66544f193fa220453543dd965a0f7450a44c18b7e2dec52488810f16210c3838be2896b16fc20884830bae15942f9884b0e8e1e5c3338a1c89072dec6758a4881ab3e3406a85ad183d076e80781da88ef1b5c6404145a07e33940a244478b1a3a7a1e2c6ff15750d0639f8f2d0ea5010606f804084430814538418f9f56493411a80b701123482020c42303f207cc2d3804082e3037c63b8d20808309dc13d816d019a21bc077804103bd01e60c785bf003a05c464592410af617cc4208843108a20a440f8785068234840a58bbb04421c2c03c8b84868316fc00e818f02e2322c920857b0be621047bb81c71776114453e8d3d204e22dc2068b85018e174c20583c50622064481482f50d860d021e2c5bf0be6053c422878516c60e7462f4221832a48345dc810b23ce489438a819882e3063c2df801d044249042bd85f3108a1e140b88bbb237a483411a810b17ee2e1211acfab016e483420585d3038e108c13b80cd007a02cc22386af09f905c62df801d02e2088600e8cd10b7e08842b28da10e16120c38042219fb2151c4208f77152e40246d08b98831f063c1108c8b145d08860c785bf003a08d40e4842501be0f14920857b0be6210c3c588810c4e2d8c1528fcb0442100459c806c878b334411ac18f0b7e00747ec8c8b0af617cc42088431eee1e2c4408a7d1776189c5b18d3d029e3ec41e28ac50a1505c653e8b3702e22eea0c7c5bf003a08d40c783cb99a228ba11ac5bf003a070411a8cd1248215ec2f988430f16207c440862716c62eec35b8c81177213a408a8ac503a6141c1e584b520bd08d62df8fd9098215ec2f988430f161c0423b81710cee1c7439f823489833f642df85eb0af61af42f988430f161c5c26084f1166e05c453e44f18af616fc39f85711b6608d40b88b2c89832eec592873f1dd236cc2c48b75028637f2241c17100f229c223bcb99204e2a5a1f5c5d705d9063e5248a1513fa05c620c8d3c803b05c400e89e282ff104c545402b87de0fb4577401d803a18bc0b8818f02fe0fac015801d08a22c6454583ef0bb60aec5c643eb881e104c536417f803a00ac0c781711516176c209817f032b48347d580b70329063e3308171176106261f885c10bb6104c0c785f31aca06246a4402b803a18bc0b8802b14762a2c2e88b8d0b82409a015c01d02e219840158bb114762a2c2e88b1908260fbc1d185c10dd10dee160832886f30e4c1f9830f023233521a0c34106e71b24051421d843a0a7a1a4c5d9176905c60b885e70a5a0072197c38d0dc90cae01b84b8857f0dcc3584171857e05c44d44195807a065406e87530ca61b2423b43098cb6197c81542bf803a19842ed817113ae120c33984131082212c7bb87470bf207bc474906f0296031c1c183a113a2333c4d942698d8631e20f4c4212069072e2df832f06f505c6184817104d2072c00e84510c8e15e42df866b14b505c60b88269065e0d242fb41718612212c3a388450f0a210c40487cb04d2072c00e837907de05c41d18433085e0f340f48a6b151e22e405582bf19e205e20f4c3ef074610bc1e684330d52194c3758a6b05820caa0b8d1bd03d226940b84379a37a296a184c66104d2) (ReplayFast.packedGroup 6 0x32421c8cb2708e6013c25b8411063e0bfc1c8453d99221c2c67b44b794962e6c2e991ed081610d41c28be9021612dc286c7cb0b3511ce027853d08e62c9c5be83110756143454c827702c648f42118c330b4b035c04d850b036914362868be488e711cc593459b8fd204e22b8c423186511ce20882ff08e5159604d83b1021d14f6027853d009e157e525921f16f914f65938a4b063e174c20584351f5602ac222813f11b60a8c17f83ed073204e43f487b3058e082c570439196b21b9a19dc33b200d078e152853c8153030414081e302c202a2096c12d03bd04362e3810c8127144c04941258762102410b831110e60d0c3798125004507fe37f839102aa303441881fe8ab70fd466b454787ea34643778cb08a7b3484452842501be056c0b08171006e462a04cc23b0ea21a7c1d880988a6b023c010409981ba036404c80208a67143c7d78d1883fb10240fe451d8dfe334c3e9850e81270a9404941b98b0e06e2287c11f096d143664790068a170494099802085370df486a829a896f1bbc63e4129860212da049c0930251141e1d88cce89fb085c1db862289e30e3c37244d391d210bc2088a60899313a42ae821a898736b43c8919a8983172c28e44b7874210b225ac5dd24290f463a3813886d7170c25784db06d506fe1cc813882df177425784db1e7505162f3816e8203037446a823d0e690386906924d084233fc81f8145020248ac1c0404f93e2472c02789f107a2278c8bf888709ca12d41d981bf01c227344d489d113320dc42d285c913d912d64df89c71366274417e8231159238ec03f920301ed06fe0f388870e860ecc0df8999137e323c37d41bf89ca17344e689d10c1e32ec2f189ee809f27c48e589f1037e013a241c6f300c106fe4f189d7037e26fa1a0c34108f911d67f38ffb0dc506fe23889990e2e1cf43c48f77232e26a420984e50b96279c2f081ef018e11d40df89cc88eb101439b87390dee1bcc03680610dc21a0417a41bf8e2e1e247bb91971352104c39e85cb13ce17840f780c70f1a208427283991cbe26cc23a89ef0bc615f430489ed0aae047c3778727037d11d61348dad13b227b44e8922d09ae1b041ed809e88e70e64373404f93e201744f889e308ea172c39e8471090612d44e38473080a1ce43548999009e26fa25ac9c9136e27044c684131a8511d62388475090726844cd89871a9e267223ac4750732275a23ac475138626d40a4898a88eb18fc239c9b9131e1c5c3c48f77200e274a238c73d09ca230402d86110bc6162a22bc411070a0c3c44d813887bb110467d43d18e8246b21e7c5c71f1d0f1e204873b190232b21bdc337195900be204802e86eb3f4c1a68d40805f1ae4017434195d20d021aec2a5084211d21a0c68520c60bd2164c3a11365038607089a88467156c62441e5846622020edc40f0c0905ce1f7893c82a319746b2403d80f205cc0ed801d17b215942c98591059206245d8803d171a054437f853d10661d1c3ee81e4807b05cc0ed845d007a0b2603c817303b6117400e8bd90aca164c2f58a8b029e0b641648b8c85b3105c37f861e85932f6409e8b6f0a1e0d045d8412b8e7e04aa0edc01d00f22f640b982d91082212c7bb87d50e8e076c5d885b5151607941118b8c83b7007403c8bd90aca17ac39f81db02e6174c39f840b0e6e1bac03c801d17b20b64421881f16de1f640958bd6844746f4020823483131cfc67e417380f2088c03c8a3b003a01e41ae83f103122f6416c884310961e2c3d987471eda22044d8810b15162dbc2af8b8d080a32047d886f906222a843548b1902e60d2c15083a904120b241818ad686bb01e4111807906ba0dd45d8801d0bd615941bd43a7855600821c6c01d17b10dee39f81da86eb0b64421878b147622045b7435d803a01e45ec433b9ef204e213dc397113108ce0898c6480f72c0c38b8a28807b09dc13d80d700f608cc01e83d9017a033404484ee85b3175c68d4215875230e20fec2d119861cea0b6c5cf0d521cb40b691d283cb103c10a906e833f1bac0fe88b882db114c293413d862204f40f2870f0752064a08bc4dd0c3102ee15581e880f302ec03c85bf003a05b48de819f022e175c2b285f3108221144258f770f0a1d1c2da82d9067610942b280df03e607e40a585a71292042c1d181988677296c2f88a7085b3175c2b285f310961d1c7ef82ed071a0b62176cb0104c22cd216cc5d70aca17cc42287851aca0fbc580815118bd045e5cc8b25071a0fbc16c82ed022d067e0cf81cf099216fc16c85d70aca35942f98579108a1e14690814b18bd0b661b08b99085e1f9c3f78f77104a199454b852d17c61754358419f839e13242df8fdf033e175c2b28d64839f0fbc1f68af6833f3f7c5cc8b2516f62d3c18783ef022e0bbc151859a82db02ec03c85bf003a46f40cf82d9039e175c2b285f31082212c7bb88290e8e16d40b68a5b06220e8c219830314a20ea427186690e1e1bf40a591e71529073e59282ed039e05b606f852d04ee34842d385b102da015c05941cf87de16fc00281ce85b346f42df82d90bae15942f9884110963ddc3a385b5055e09dc2e9832f9f5602dc05942d98b7e2c9419f82ed0cd5067e00e8079017646f42df819f0bae15942f988411086212c7bb87cb10121d1c2da82d900820b645358797079a0dd40ca8a9485b3)) (q (ReplayFast.packedGroup 6 0xdc45f4412b8b0e0cb208dc0270ba6102c9068fab021602ac070873f087e340c9028f4521fa1d4c1c186a90dd62df45a883f302360c3c15d87cf0f6e4864570411b87e62ae490087b524310386013809f830a00a65de802917b5009e593811b013e0ffc39f8027025603842e787370dd62df40278a4b02ee3ebc19140e1809e3344070414987ee0ca2070cb7d070e0382095c04f0e7e3f142e990df0a621d4c095843f081a042c375838316fa2d445f48bdb07e60c3c15183790b8615d4101411b804e2e6a04fcb2716fa2ef408d809f004e27c41de83971736065406f8a4b03a2044c0e08425081e0fcc0a48c5702960c642174149861e1c2c6488beb1a0a2fdc0a48782832b0e5c52581d105fe2d420a4c3f30f9647e43a7411b813e009c60283bd13aa009c04f8c05077a326c7258149168e34541f9811b061e1f7c3c4817794961c5c5ed4149856a0adc1598da51cc20d94717411b944a1b945c540fd828629146f1409f964e2df4013804d180a0ef44f8809f07e609ac5de40e197d22a645cd81190aea05341bc811b0331027e2e98fab249a38bc72582b90582179c166824f1cc1009e6d0809f004e0f0c5fc8b2715c227c45be82df1495027e013804d07862fe45708b271f522df2013cbbd01c2052411d8b7d1496065406f80fd04d2135c0bb86c107b62fac2648be90b9e027c01386c90e750656070831d1a46040e5258b270dca2f6a070c149084208ec0e385d3081601040268195241a3eac0708cff016e1a8418b8103205212cc2dc85e90a8a1c1438189450d320a6407680e7039f276c1674149977a27c45a88b27039e2df41cb814915320bfc20882351836292a0a4c2ff0822052421542038fa2168c3f285a104050cb604d8f828643171418890f9068a042c3758c94840f402410390610f2a1c4c1904329829a0e4c1aa43278ad6110a190c7cb06450c663f387e90fd61f543e587850631074620783ef085607443f44319864620dc389827a83a30704089830f03a10b7e089820b05be378a162cdad104e156a15cc70b064e2e6a124c24920ed0026088800883a31f2c3c581d503a20ca41968595058a0ae419042dfa2fa38ba15dc32d0652082c3778adc85430e8c1ea4285854609843f68c8884d7337c54c8b9b1baa0aea026c40b0ba61f24026425f8b8e33aa092cb7d024a2a62119c3ab09f2085c2f288db054e142a094c0290022047c0278b5116fa104c1f88be5200e1e547bb878b0fce246c1e78129021602ac27e8ae083fb2df47d88be883b3251c15486f31159049613b83110756108c1428125048612c20e2c26b2475004618f804f0052102435b801116b2071477e85cf023e07645cd8be904662a6429987d101561f9416a8dad07c248dc5f541d99e1a1bac77e85cf0d6e07645a58371166507661f681d9172a2f7c80387950f161f2c1e791a119dd07661b88cc1186a2e420e2c31f00222d640278029237a097c52581c1167e0fb420486b715322e6c5a8830f07222fa42e781c5078e2b8415083e1060212dc91b853c838b1adc2048b9b07222fa42e7869501362f9418c80ab017e02e404381d90b0207142828d1283b3173c34a86eb17360c3c2e381c107da1adc5f58c9103fa0b7c3c4887503b21c8c0858cf885bf203c3ea835f05be05bc5e641fd861e0fb480d853d0fce1fa43ef87cb054207f218cc2d506320f941f082a705150e46299851d01562fac28f82d484bf2cfc1f686b703ce292c64684d301561fa4169878b0f9608246608b9b17d233bc2e786eb0d2900460278029023e097c008410788123e0408385a70d2900461f6831f08121adc5a88a99082209dc7c08163248648f421183990b5e169c5f580c701ae1a54375810715c232b418082a107ca406c3f387e90fd61ee440f875505d236b41178be90702004403183e90dfa0b4c7f487230aae1482083c4232486058c1d88565020e48fc83b425f83ce0fb45a8839902e3134c0a4cc590fcd047e8de8a4a80a3466c08f8cbc80532c9c0278391005201442af814902e1091e36b86d101460ab431a417196fa2e6c1c78b9b0162091c54c8ae119423484212817106061c2c648815b02c20f941558eeb1b6e142c01081ab032637bc0258efb17d213fc777424797360edc1234149809e157c5cd838f029108b62cd8be480a32c9c116831f16b2097c1dd805117362a645708ca10606336a028c1e700a1097e116831f16b2097c0a48b9b1532328469080df17ca2fac648870b02c206ac13484850ace2f3212fc1491736091e54c8ca11a42037c5f28beb19221c2c0b08269090a3c242378bcc8467143c5cd422d863e2d64525822d077647b42358e4b1cb60c0c5678adc845b174c20584351f5604fc06e810111aa08f449591ee80a3348c0288ae08053013c1c88247114a348c5938a9900522df42978be9045a254c570422d87560c44210823b09c619a45e68ca50dfa052c1198bea8053229459380b11a460c7c1cc80510dce2b8404d83b1047649545e682950d321cac116800b005201246dd8d4b1b6a12344788dbd218a36fa123cb271496174c20584351f56487c222813f011e037412388db01ee0bd457086cf0606097a1c8cb51009e11cc1c885ac8b6b0edc77545ad96fa2c9c90f8a4b05fe2e6c208838f0dcd166e1b58bcc896f08c43a787bb0fae0ba469a80c72476) (ReplayFast.packedGroup 6 0x3c52082c007028a06140824125804e00e48de81c900da001c0c2840905a20b4c1a18645017e05047dd900d002e16e412685e7020b1c2c2c480fd1c3903a60038027007203040c28bf900da2d4404583c10d6e102434a83e30b4e087c074834707be0f9418982d5050202e40fd830718de04145de8ec306022b82074c06d004e001c0c280c1237a3ec404583c10d6e0f8c10f8141002e09346378007030a2fe471e408b807207240368007030a009c204831108462a8460882a701160164074821f1c2e022489a868b06ed03a603680390846009c0e484090622304400381850116016437b86f315420a9c7d886b7237a0b4c05f808901e2049487c84cf06d21a0c86a86dd01d207ca092c68104961a1c36e80e921c103c6188833d028244d40bb83768117102455082a708460c447d886b7237a1a542d485a70116087c04481fb01b618a419c88b506ed022e1698d53017e022a060c02700da085c01c8007030a014435b84f9183a184c15380bf028a0ae2045d00d03ed01565c18b3f00a901468de8170807301b40138409007201441528c7f083a0cc2028c0390022009a01cc08b000e0614602806d011600e40288007004e12e47d880ab029203c46ea90090f2a3ddc3c587e71496074c43c8bb68073001c0c2808b00720e7c036802700a23ec40604055944a231c5ca4039811601b40038185004e30140bc900f237a0524003802700da022c0bc91bd081200e439c8c1d0b7602ac6808185180a2ef47ee8a4a8073001c0c2802700da022c0bc91bd0572109c8078c3f180a085c12b831f05621aa402a8e591cd238e40928731066626ec67d8deb007208343cd87a10fe21fec0c18e0f20ae11a473d818b1d4a0a4c14486c71ac639245fa8eac83171fcc74f86450a81060e0a6818703162e0c5128b9507e23112092c185201e30fc602821708123ac4092834b1bd60f946208e7b0a062fa2092c1850c02383c0a68b83024a28920bcc08b000e0614602802700da085c12b831f081201440ca8d010d6e3ec427c8c1d055202ac078814d02f206746a9872f00b21a8434b81831f8e0a1c28b8a4b178e231c5d2419d830a301415889bb0c02382c7028e010c9a083c3cf87c3061604945254195842e102453d89fb151229bc5a381dd118e32343f48a9301561e2c37c8f9b12360f9461540f197062d1c0784183804e01b410b8007030a0a6407380ed05ae163c0e74179881209e43008e06811701b401380d51ee2022a0bbc01721ed05c635b817709f1049669188c717d1022e0038185004e01b40458fb1062205c40bb8bf90183292c0928179015603045de417980da009c7d886b7000e061416986630b1e276c74c8e6f097a36aa0bbc2a907c23ec435b8c1d042e0ea405f85e517e6403402c8243042905c6003818500da009c7d886b7081213e416a8bf90156292c0928171081a32345de41718e36326467d414994f627ec5498d23118d03066918c8c81171adc06081790116361c2324125975e1a34092406d80da05245be80271dd246f40ca4149804e01b420d873f19c104a639f8f0d20b21b6a07ec185064d01b60138129054a0b6c003818505621adc22880a7063a0ef407e8e611c9601840148257005e0c1403687c10f7e398c42c88610d3a1aac30a82e282532ef45ed8b5116fa1044003805104be292a092c8c717a903f60c2814301fa378c5bb8a1a823f0b4c16a821f07c20a9c04381f703e616bc06d850b0c51040e35b84f901360edc0ec83e681e328946468b8a814f332c06e832b01e20d72030c5cf0de21a52014c5cf078d001e0038027177a322c008c73f087e19c41474007804e001c0308429009e1adc5ed8b9b03c600441c78b7d03fa00a405c80bf011a029c070d23b0a260a02053cb9b014e2faa046c0870b52169c0fb81f507be036c140808d0211029e01380ab17b61a543758cf310ee20241164029804e078c5a88b9b08120b4c16a8c1d043e0f841538ae118de021c91b830103e61c2c64892031d91001e0308b470852009c0148a9917b62e6c2e38129071e001c25c4061804e029c0f38429009e22940308bda814f013c5ed80e1085204a405340e1804e10246338ccb097203542108099199203640738ae10306112a053c04f0852009c544806180220492028d1bd004d00a608f8027964e009c014873f0452363c0278db319a23b0454c8be9173605245254029977a01440148185014e0e8c03040a7804e088c05382b880c30724013840500c205dc2068cdf08221e2c1888aa116a21fa481482ab01be10cc181819d15c101460288bbc813f06d404d89ea80a3027c028406197b61b94525405180a2013c1f7826a80a3013c0288d230746040a028c051004e05c43a991ef0dee1bcc03080e117f2009c69183ef15322d44570819100da0c0c17a842b1baa031c5fd417180a2013c1f785d3038e009c6918311080a2a645a883a3127a10840c89029085e2fac3f38f771baa07b40f7814b018e0e0417a870506e503861d482430d2e0a5c337920c80a3013c16d83ef15320e8c0b84027964e2df402885cf004e038439f83ff1e8a46548f881c483a302547cf41c596a2091457041998b0213b40e2412781b2492208dc317024e13ba028c0270236038439f83ff087e43f48ca838316fa292c1f98b9b17d22f6c570830f041601420caca4b1736)))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc42091ab1fca164c2f682d880a30234004803d01d2022c4d485630caa10442eb85f31a92212c0aa874713a2098427989bf00a226ca004c009057a033c08fc03d13dd03869198716819f002415e801c80f3025429a40098012023404580cf023e01e409785bf022e487c0a481031f6228fc56c80e107e204920a4d21f0b7e045c51f8d4f163904be20885bf243e27e41f88d4f14b2040c7d88a4f15220c04146900080f316fc03c89a7022e279208fc009011a033c0458a790b7e045c5d940cf801202340458a87175a033c51c83f10792032c08f8b171f62040c5e98ad50ade0496180904c823f00b45e740cfa43e032e01e89e08013032c08f808d003a049400480cf020618342df811702ca176c2f9884b0e8e13cc56d40cf8c1a16fc08b8171019e353c2b78b1a824b032c0468009003a183475c816908321c24465411f803a183404680cb1f162e840a440cb81160234065801d0c1a0024230811f025e1adc2088124825f1044097856f05fe2a1469489f6823f0074306800908c2104432385f310961d1c15786b7023d05de2b78b2282e3176c2f9884b0e8e0984697816d81a22c7a0b2c56f17c1052620c8145919603445da406981f203d4034809c825f15bc52b41258c8e047e4fe8a9511560fc42b7884b1aca1d1c1d0838f055e29441198a70823b17042de89f68223025401040e18ade2f72067c5530c1a15ec4ca407b80f62e72065c08b14f9002690f801c80070fc42e084130bb615bc45580031a5e35946a48843019e032c1c7878b0012075a056c4130b82176c2b788ab1a5e18146a4884300be0e3c3c580ac811b022459640038b82104c2ed884110863ddc3c585f903de3db47c7811d0222000a044c089057a0224070811f0c1a0232070c08b14c60224070921f0c85038659b84130bb602242f9884b0e8e487c092812f0d6e2cd411980e0825f176c2f988430f16285457587171685038650a80e1155504962aa8a14815b0fdc4a880ad001307540198008823f158c1b140e187421812046c56f1699022e045808d01c22cb46288b36821b21f439240e181120236668808c817f096c87e408d811a022c5b1408d81160234628812f170a02fc5dd870b176a0d240608a2f01c2137c5d340e1970a1bfc2b185c1038217bc4208843101e20240708bb9026e2ec4257810d1a663d743b984e702da3202086cb850dfe2e9c237816f09aa0b9c23b8ee31f8e3d32070c8290ac613a4695846f174d02fe5da8415018228bc070923724760f7c1eb80c7174e305c5638231021a02fc584410d8b820a8c17e82e90f7a209405441078ac62e8a078c03d133103a601e89d6811b022c01e808d13ad02a62ec84df0871023620f8f730bd626cc7b889d104b208c400e89ef0e16158c37f858d1db9022e046808b1659023604580f1011a2dcc2ec80e9143a2dbc5bd80a9031e16fc26e856315ee2d6c2f7838f07a2212a046cb73011a0bfc1808af716de2acc3838107109615845ad40f1811600f44e640e980322872054c2e510060d9c09185ab015102362ec85c108223e4426e8b6e81170234045808901822852045c089025e3f7c0748165011603842ab809502662d240da85d907061812074c70b00022cd437f8b4e81b71c5c4de408d81e204bc060810d1476289c2df838f024a29242eb85630dfe03a45078401148213742f788450eaa1c8c37586b70d2a047c06d808c81d303c409780c1021a289c51d85bf024a29242eb80e91481049606080e1246e022c05f810514820f7c1eb8557141e305c09241418ac615bc521410d882205043858001028a353c0a484010d6e040c08f80ab021a3234180838f1575052659286ff160105165ec86ff1719050620880e102ca022c05f80950266155c0da83830c0a17641378d4f17a104be2118311247a0eac0b18c3304ee1692074ca490ac60bfc513870b071e1bfc07485b5140d04960748a0681e303c48de803d13323ec400e89e9237a00f420889ef0bae18141c782c902e22742078c5eb003a00f407889bf133227bc17f818f0ff2158c38589d10b12321a084c4dd0bdd04162ec8a408173175c17d408d8172023207ec4e1146503c64f18d4f137d02fe20080e1246e02fc10f85fa81d30a8c17f8411071608c409c87e70fde1ee441282eb0bdd03067c4812f017a02dc046408b81c204cc0708165012a06da044c03d138d02162bb856f179101c62f5881b088d01b62e08e0280cb03140774055883207c201ccd7710fe33ca01bc095035a0d62013c3d921c9001e013840900da00e40e48007054a18d406f8425006a2ce422682f1181602fc01b8687047a01dc038808506f6169c7e44007807233440608027007246f40368007030a10245fc8055201e1adc7868efd066e16a42d380db01120f0404580f101d20f8416a80b900ca042413e40e9839233ec07482a700c903c607e8b9a81d3042414081fa81174564806890305a1022606d8aa1054e022c04440db817e2a9a044c2a70846169c2d480890c52036c0fd408b8846456416980bf011203c202ac0c1000e06145fc8027237a01b435b8fb101160f0402a80e90e5e0cdc092821f22b203f4082858f1841041601c800701fa179c0368027066e102408283e105aa02e4032920904f9041600380fd007207240138cfb054e019408240fd830a1c2c648858901fa) (ReplayFast.packedGroup 6 0xa8c13082ff07de0a143f387df04120c3202fc0cf1411004e18f800f00b216dc050852f0006022420c84f70012175c2958185119617cc6a480c91082210c42581551eee1e2c3a3801304c2287c0488951015e017a009c00f00b216dc2978013141102860078059076a1a9c1ef843680b3000c02c800f243e28dc18f8009011214ac0a085d7011617cc4208f770e41016618f8003001214ac045805915221964421878b02a60c7c001808b14b5016618f80030012158c18f800f00b2170400180090cb2210c3c58fcd021617ac2958089083235240a580a110961d1c130814481430ed40dc4059863e000c004852b0066022420c85c102da232a009c31f0006002404484190b8235240aa88cb01a22bf2001c013001e000c02c85b713fa016400980a1001e000c297860d027a29642ce8a530ac6175c0ed40a1825e004e00180a1002502b61818a06814314bc00740658aee28d2009c0ad01420fbc009800f000616dc2ed8137080a1be48078c810c1a019436480bb0aae036c2df83c9019e288205dc41317fa14941c1876911d235141a587e707be3ddc1b740a18026003c00185b7141d004e00780030a5e000c05680a1002602ec1f88413001e04dc37c8c8101f60352009c0d9015a0fc4209800f000604dc37c8c81002603ee2ab8bfd0a4a0e0c0e888a081b3028400180bb80ca003a056c00f000614bc00780030b6e47f4517800f23fa176c05080ad0b82003c8fe80bb05f217d205dc8430f161c5c5d840658176026c1db8405201e320435386c90da61acc38583df024e0192060ca1f019e28aa02fc1ef03da017c07d81210eea0d5c4908155126d02ee1db831104761d446218d1d0042036415584d6815b2be40678b068143003c306800280f715dc5884003801e487c02c807b14b601ec0568003018100ce2b18430800701ec056856305b6003c0c280ff164623cc00140138bb617042f9884b0e8e210c3c588411eee003c8fe840500662c242fc8f6d10f2004c0a5810b07060402019c5db0b8217cc421878b10823ddc00791fd030a14ac5848d2f0bf23db47c7801300be03ec01980a1017502b603d8a0f00f6101405683f10bb617042f9884b0e8e23a41c188430f163db47c780331a5e02844208f770bf203ec085814b00be003c0c28013017614ac080c11f160102ee0ac877b11e60d4a056c07b01762c2203dc0ad02660164056811d020205c402c8101152201ec09e417180b204f403d8fd90be6210c0b5c78b02a71c5c545407b801e10141d5807b1aa21bcc1888c6121f2310c210816b0c3a08dc4a2413d8af229c42788a8a826701644fe412f80b2040600791fd14f9036e2ed85f3108229247918a26815b02b42a680ad148e02b406d841307de176c2de8985209a34bc6b28d4910860c0c063814b0f160e0c5038a3b071e333c39440ad815a02142e085db0be6210c3c5871717ad03562e085db0be621044218f770f161c5c5c689d917b102b606a856f08260fdc2e085db080a003c0c285f3209a34bc6b28d4910860c0c063838302961e2c7e6871702160e3c08080ad0a562e3408fc311084235440a9824906ed0406467812f125103fe06a80db801e47f451740d581aa003c8fe8bb881ab15bc2e085db0be6210c3c5800f23fa028a065c4bf0e2d03062b78a0c817747f4007407b8622310c03d850a8167176c323407d9da21a6a03dc1cd01750166007805900ef34840b0815b114a037c2128095013605e202cc405001e348402c81a303560edc4528425246e058429685a707d6037c060807718ee03dc07783e509b202ac0c986a11faa3ae42ff85f510861e2c03d8f8f14690166007852d0b4e037c20280b31a4a09a403e824700b21abc39c40b3801e34840b0815b114a037c21280b3037a04cc0bc40b3880a003c69088a5084a037c0d28c7702e203ba051c627176101f639b86d70e7501de2128fa5001f003c18f805101aa01f2007cfd1001e02cc09e80a2801f003c05987f900ed02ce00e800f1fb200f431b831f00a227a405989d70be621044258f770e8e26a44f789bf082634bc6a489d907de031c0a589d111d204bc16440b3803a27a418f805101461cfc29840a3803a003c7ec803d00d617cc421878b0342278a04bc70d0cf9024650f814915f101f601e801d007f00fc4f74077807a01ac00e8fd90be600f442088431eee1e2c03b807d13c62764394407d803a032c06d899680ef268c4c387171335019614e829f047a08dc032829d004225c44b6823f2052250c27a831480e3024411e807c80d717042df899280cb025c10e400f81fe14ac0078070807f14ac38590410001003e18f805101be0c7c02881c9001e3e3421281f900ca169c20281e9055600fc36884590145019620181c9084a0c4481482f30ba6064417a86c306e5003e01e80ff0a560c7c02884250bd6003c3fc858913d2037c0f9852d15c6169c059810100ee01ac31d89b2801f03fc295831f00a2109406f8d210a5a047c0078ae30b4e1ad401f8065014601ac134809c82f30e9c63840a38dae1b4405182ad05ed05c61f28c6282cb26244d78717135505261fb85c103a904be1d48cce824b0d0473e411f87ca110207fc01d023d01460288f71007a0144004808b0a561c2c0be85eb1d821cfc2c489e91c4a3da429b8f471f8e03fc4e840e982aa2742067c9d902aa)) (q (ReplayFast.packedGroup 6 0x15bc8268d6506062d4c46d8aae819700649068fab0156042c8f680b100262a5454180c98b7e138422a856d0192210c2f785990b2e09fa064c809103e167a051c413014502c600c91ed0192000c1f78b6f02d2117405840c980262a2a050c5d7014102c620980ca80db00648f6806c8143158c6f0406d8032004c1f7800300da02c4203801900263f649068fab027e023c72280a08163000c22e8013003201b47ec920d1f5604fc04783ef0ac6028620985eb1a9235940a583830b0e06ea036cfd908c22a442f98843103e48340858a9714d63c4454a401980320282031c077177100660318019016201b2060cb1315ce035c58540b18bb6031c20981ef1eee1f9c3ca85c11a76000c0588ff115de137457840b188261e2c00187171fe22db426f8b6480db018c06c8013000601b40588a8a817f057408d40638032018c06385db082607bc7bb87e700063fc450e40a38bb6032200cc0190143028c5d885291769024659b8ba701ae2ed2010c15f0e0d006600c80130cf602442e080210bb6028405f815f0bea1c1c2708b3b1a9e2c3205fc5c1177e2f4406b8b428143000c07d808c8123000c08280f313f901ee2df811680db036c4fe8f8f0f161fa4421806d039605fc7f8406d94ce1c1c5344019820201b404880a100f60062050c413017e15dc0508bbe817f0fc42e084130bb617cc82686051a92210c181838502961e2c38b80cc8123000c57b80910aee2daa048c5c10bb617cc421878b012101b6080806d0b7e28ea036c0c10bb601b478980bf0bea1c1c07e41018026036c0318647020217d42f9853b09ba137c53f4101908605ac52d40198826006207fc577142d03ee5b9802d15ed00662ed801881e7283c50a8a1d14820bfc0688d468043191c52d8a63150615dc01040db8b8216fc4fa40d98026296a06bc41901a2137c28040d5872a3ada066cad70a0e2e32065c5db1bc102fe209815e81231c5c5b740898bb20422036c4130bb611e2031c01313f9014e02991770a2d00ce0018af680431044019401380260664036808900422e640488bba8043004c0f0819901120f24036800307f202fc91e88a504ee058c1f580d7067e046c0318021012a043c0db83830aae359205fc00317122d5c57f8a2306c202861cc86e4811333440444091a47a09dc0b183af01ae046c088810e81130224009806d0122028404583f50b82175c5c28b0917622cdc2b2856301620a8c5da8ac709ba0bf410585ef1f6e0b1a050c8a519a22e12048c0890bae01b40098091247a229413b816301ae046c0318021012a043c0db83830aae181432c84110ad21972048c5c1171a2c046938fe48113175c036801303c2000c51d8a1d144e02842df88a50ac610a4044406d8122004c0cc806d19a22eea036c0910026000c03682ef0fde20940cc83eb01e62f62057c1e103322922050c01303c20f2a048c34f0a560812043d1b10fb501b6045862f16f500ce17f806c80330e643024013802600cc05740138066004c02b808b003248349268fab0216048c05b8281010e43742de8bbb1762032c5da40338026015c0198b4d011648347d5810b0156063c5918091172d00ce0098019017e00cc2de805701160fac9068fab021602ac0c78b01163e028458c40bf817e004c02b808b003248347d5810b0156063c0488b990b7a2e4c5c680cb88b642fc78840bf8026015c045801907d648347d5810b0156063c5a785bd0ab22d245a18b35014313742f788430f9620240cf8c7c81230a8c17f83ed070a143409c8c7d0fd21bac3d982cb0ca5015e2968d2101be169c2d8816102b6033402b812d004101de660878b108615bc2b9821a80bf104450a401380ee022c04885c107ea032c7c081630846175402f83af0026155c2f988430f16075408581b5013602fa009c4230025017e0658f810baa490c048807700be2d345918bb905fe104405040cb812201dc02f8cd11772022c0e08b4d16462e5c17f8c9708ad028672a806c8123017c523407780be000c650807701be0fac52385c116f203dc07784d9015617d4409836c80bf16f402f808b012233041fa878b0fd2210c06580a10e320fac45540cb8d5a022c2de80d9067e032c2178f8102c60e542ea85f30aae15b406a40d9a486022c17782ec81ab0cb456640cb85de2cc41308afe812333440488a49145e48dc206805f01160fb408285bd01930e642a8409180be000c356884310961e2c3a38a0f0a46098450a405f99a2017c65083eb114a037c03b85bd0142032404880cb19821e2c3f4884305de1ac45c740cb80062bd40658b7081932f64048c5bd0d5a210c3c58fa301dd017e2de809119420fac45280df00ee000c50e805f1456288c51c82bf147d03060018a1c817702c418783890a8d02be6688bb88143000c5d88b0916c6466c1a48bb50f1613744218ba10bdd0246082871900ee348406f88a5029603dc26c8a490ab217bc420882909f61bfc51340899476283c5178a41142a13742f7884b0e8e06fa02fc1051d72156407b80ef09b202ac2f788431012016651d8a4106d628d2009c163065a06ec6198095062e0a0a004c03d1351000e18f80030116004c00780590a5e0024295822080270c7c001800900be158c009405f863e003c02c85b701423204354852f0df2101400180890832070c09b80090a5616542e080c100be) (ReplayFast.packedGroup 6 0x2f3200cc70b0001004e340837c8023413c8be81de801f48fc82c40098dfe2e12001c0111916000c004801d0056004c001800f0056006c00c89cc8037004439f80090006007401581e702fa410438580e91c510066001800f00221cfc1ff841b19b23f1400c800f1a1a00f40158fe510861e2c0b289c71bb226fa00cc73f07fe336477486b71e1a189431986c50251004e4e2838d00f62792008c0030056275c001802b001200744f7800f139a0fb44f185bf08260282004c003005626a46688003001200640088003003a00ac020803e8023000c01589d7000600ac4f18003005600744f785bf000600ac00983ed000600ac00889c68033000c01589a90046006c001802b003203c400e802b017200f42fa88430f1626fc38b89e28037000c007801d084a037c15282f108be07246338ccb006a008425c8049003600bc02880e506360caa011c0030056004c001801d0056271c4f7803d0056275c4cc83f1002100861528ccb07b9006625d89e2802700cc045899e8023104405040038022322c01180030022078c00985c10972029c0558ba715062e1c209854e8023000c008802300322a0c5a08bc300f62efa00cc023000600645d38b41177e2f0c20880208047008c64580030046078c05980130b820324421878b1012170435b84b901560db47c78b63176a32045d8836b1771008e00180110046000c00c80b3011a004c2e085770be6212c3a380250122035c2798adb02062dca012ca7d14d613cc0818a508047008c00180130022170401480b30aee17cc4258747004a2ec2014c4e1016617042fa884b0e8e00940488a7c804b19ec7f8402399a2004c1fa85c10aee008c0128bb117a20e647ef819a804b000c35b8409002617042f58f8100da169c2ea869500ae15c41c181511761008e00980770aee000c35b840907ea170427085f71086212c3c5874703ae02ac16982d51fc60f941f082a7007648dc012870b0046018c2aa8b96804748dc20485cf00c20a2c1f48efd0016086401186d90da23f54126868e804b3e0491e85a715d203ac77e86d90a2d004e00191bd146a28ec0098029020a000c2df80530132009403289fd144e28bc1c784131aca033c1f68a4901262872029c5bf010e004e51a8a3b0aee17ac014806d000600640f18ce7020a004c2df84e10bde28bc5208a271082210c425805f07da0e6440787d510121d1c21684090d6e014c52480af246e291c1f08f7500b1014e18784e10b7e01ac02986ff02de055c1328d3880db490c0b18565025500a651a8a3b00e216fc001806d054a29040548843101212e401480ab00b2291a014c6b7005101b651d806d0b7e021e50a8a4101ae27f2038ca350796000c0f18019020a28ec2df84e10872212c3a38a15140e0fb418091de80db284451989f300f628c2029c5630dfe0434029406b8dfe158c043883680af0f941bd40538b7e0222028c0dd00e1010602b8040807b00ac0354035839200d2009c2b1002500ce18f80508057061401e401b87ca08aa00cc1e30115000e00c802b00261de400185c10b7e282a001c0131622006400d83ff0056173c0098003191616cc39f80c1081a1ce48ca8e5909c214040368e950d961b547568ea505c209c454d401b81b2004e01985db0032004c2e0801b0772026c02984d92446028c692401b803600cc00985c10032176c00180b5018602ec2f9873f1c72082c7d340c38032000c104806c816b02d4557401b802600ac001801b018503262bb85f2818700cc00c85c10bb615dc2f980bb90861e2c4a8873f032e396205ac73f1916396417e808c80270064681801280db0ffc39f8d0e8027006401587790026000c1ff873f1916343405d80ff00d9028e05580c712a21e243c58f77108607ac2f9814b01c5014e2e085db0bea210c3c5814912a2042c05581b50c7a03ba00dd04f22fa1cac112822721fe006c029800b0c422bea019c01900561de4009800307fe1cfc2e78c8b087e465439b8815006615dc0518a64806701b45318dd914a100ae0158b2300663eac055920d021600ac58c80c9162100ce015803300ee00ac50740b187361a4a042c73f0612118a015c0850055028e6888a4c80570064009800307fe322c39f90fd087e465468680a300da02c405a802b017728546ec8a06816b3444502807715a502c60588a8a80db2dbc0368a6a816327f454a80bb14e1028e90681b11d3d01b650e802b8bb616fc070401980562c24015801900da028c0989091017a13ac08340a380da00ac5d0406d803247b4051802b1f1600640098003009a48347d5810b015604fc03685db0be6210c3e58bb901922d741f986ef24022af446d8b7f16a63e52051c0190056004c0018a7516be2eac2ed83f30dde22ac421804d241a3eac3e5810b027e480455f88db1f2e2e0201cc6ef071200e2036ca77019229ca015c0190162104c2ed806d23da00ac2df80a307da05dc6f040a380da02c400c91ed005648347d580ab021602d2015c00300562bbc58a85bd014502d60018af301922bb2058c0d900db006405885bf00da0fbc001804d23da48349268fab021602ac05b813f0186032c06680db016a138426e8bc0816b104c2ed80b481b716fc05140cd8826176c2df83ef019a2d9c2bb8d2f209a3594063830305fe0e0c1c78ab1011a333c5aa40cd8826176c2df83ef0192))) (q (q (ReplayFast.packedGroup 6 0x2d400d8075008e00bc06b8fd4805f162c0178100808f01d4052803d008e03140e3813f0b16040603c80750c564502017c02f004503fe05580b281033cfc7ab80811e490136866804c80770b4c01d82c3163103f600684c481f73b541318d7c81e7034406340f1807a101463d40039f7e000a008c01100050096012800280b3016400140efa3ca000a076c4c1000503ae100800281d315f400140e5a0da000a071cacb000503868c9800281bf178c00140dd8bfa000a06dc57f000503662c2800281af160c00140d58b92000a068c73d000503363a08002818f184400140c18c1e000a05ec607000502de3018002810f173400140798b96000a019c033003500a602d86e301ee03e4861802880e719fc1ba406791c63fb2022d07100670114019405da38a331c37140138d3619f400940578196015a02dc4e50005015e0438f268093150c23e40399aaa0234735402d8142357a012c0b30c0e0122008c011004a2eec27281850b9a437c3a186110b16146404740298dc200a400d4025804600e47d580bd00ce3eac05b84e50b9a200c0128057242200b407b805b241a019409f81b100e60a5202dc73d001e1d4a02bc0b7005a139407b873d00ad00b603c81232419009627280b48023004402e8a96802300b4008818508e1004627280f70b9a200c592803900462dec69280250022035456f402d805a2dec28480c70fce3ddc55185d500b500b62e68803164a033406e8b4f005a2f8a00ac62104a600547e940b1818202c46aa809f1ab902c603680b0819f35c478380a11e1d02c673880a1016103362e6832e8197032c03b808d1af9032e6c280a11e3d03267aa80a11b29029e04f80a91b15001e0038d911af6029c6ca4007800e3cac0388f30800f02a40038f5e818728045618abf15822a742618aac818302c46ac40bf9ec601b47a9406180c23cbc7a980a11b2501860308f27013235f2030c061000e363205dc8bd017339ec74a80771d1102d68ab88bd01f102ce05980b51ce201dc74040b5813e022c73540b39cfa39b40408e8c810f36340438f4081633a340548e6c806f120c01b40af80ee3722056c37f08be0df2055d0cf15d203da047ce951cf6027c03b8ea500f73ff4744404980923a0474b807b1ce10126024808f014e39aa024ce7f010239ba012c1ad0b9a10d41ec8883036603b405b80490049001e25180068153129400340a78942001a051c4db000d028624f8006813f127400340998952001a049c499000d024624b8006811f1254003408d8926001a045c491000d02262478006810f123400340818916001a03dc489000d01de243800680e312b4003406d8956001a035c4a7000d018e33c806280b7016c00140679182000a032d1c9000500de01b800280bb0174001406380ce11ec11c40618936001a029c113082e05340298591040d014e1ce805303ca1c4c0a3405f8582192416e83050f821efc42c87f10c2d016601185851ff5015e00d87e30dc1015620d83be809b36e407b403da396000a01ac081000d00868cb8002803700f400340198a4e05d45954007803609445e5803513ba008451a8019174e013402a805716d6013400d8007150615ac3c6878504f62fdc0a5882d170d015e026801b0b960fc42028057201e1cdc5e486eb0b8a30c456240578e7a006a02ac91b177d013600d8113022a2dac1398bc88033008451a8bcb006a27742b5801b00322dac08983f5073a0134541814f19ba1c7c1e687830f96390c812404d9afe006a00ccf71003100d601a80190876006a01acba700362f2c0108a35003246bc541841307e2001418883ab080a14bc5e4855d09d20c84202801b0b961cf48e5873716222efc3378717013e1e240a58916804300640108ba7089e006c2e690df0216062454183fd179627746768c8b15a22d041d28b6080432f2c00d840b026a2a0c010803513b9008600d805515a217348e38f8900420ec404d8fab241a01345b58bc902ce04fc1cc86ef04820a6c7324055803617345e5840b026a2a0c01a89dd238e3e24010920d16222dac5e48bbf02161bbc2e18f11104e480201acc5d0541006600c80351795014e5168322804b023c01240518c9e084a027c6970c61012e7138d97030e37fa024c5a90c1500f601e84cd1876297a017c17b005d01063858001007f0f1456f403d899a00f424f84871b0500f66bc84931e3900e69078022806f172c625400980122eea01ac6ff170d00ce02580f8805f316c5ff818718e500ae108877d11fd00960d38036800f0fc449e40038006001a011c003009d008690d8131017e161405b816700f206da00ec1871bd50016001800700ba008400e800516f629241cc86e517b10086001800700ba0074012802b073200848e48585004500862728399099247242c28bc917c211bc19d8bd70042136c092402b93fa1cf48e485570b0a291c37784e9148228d423783990072289c0158a1506823c2c77983b1015900ae23785df08260e6417f82a3027203443f387eb1eee1ee4414875500aa0ba429c80b1029608bc37e8a0707620df2014c0751fed0096535873d16e62dac2378b73005a3a241a08b2c8047070454a8a8f151636b42e282c5095e20741e984b4804328542648b4c803b000c00391cb0e7a13948e48585003a2bb45778af109b63a5200ecb2516461324507401b8006) (ReplayFast.packedGroup 5 0x404e400d81a200340098be1001e2dcc6d98b9300222f8c21f843d06a20ecc20f8b4915b607fc547401181be003402d80ec801f003c18f800d01a200040088055087d00462d9800c801f00040118013001a0194068805b0b16012c520800f030211fc83180e5151e014c5c9802719b1003e007801300020c7c006805b00ca162c025814314822f840118119073a00e41d68b9300a63344547400f801a004c042400d81a2016c00680eb010e000401191bd01de2ed45478b1f02e60042006ca41176a000401183a317a200f458f82550dca2d240108413151d00162c580648007016c017400180b603cc06c80d700b6000403181b3035e026c04a91f5016a0344006803d241a000c02e8005018609d4847800f0085000e02d803d001a02d40788003006e0c448ff870b1c62010413a803e8083016c72e868102760102021cf0f0a2a010a01fc03f0101018e06b80d900b602d4055804d81a2015a01bc0370005012e04380cd01dd01166be806d1e65010e79b8f4b00ee3d6a01ccdf51be201dc6f9402d8026162a014c02d00c600a40468d96805b3d647a080931b1900a60458062802b016c07b80f500de30a2005c00b008600ea009c05b01a200ba006c06f0019002e02d80688013016c03a400180b6035c06c800b005a004c0148045009a47d400a81a901361fdc04b8001001200e43668e7a807300fc1d08ee51c363c047818ecd06020d6c29b804a8053036402d80b501ae016c07f4013807200b401481a90136004c03c80d10ca100a602d80d7009a036402280288073036402d80b5005a035c02d8019035202b4059401980b60062016c1b3002b036402d80b501ae00540268029801600e200ac0d10051003602d90cd1fee1b82005c0d101ae016c00580ab013e01dc7a4400b81a201dc06b807a800f001c0058d5f011a3a3a003c0071d05002e6af800700163a0c0488e98801702f475440078016114c0068007002a02f46cc80a9017a3daa00ac00d0016029c064400d801600340168e8e801b1b6402d8ffd01c2037c295913b1fb6418c33f800b018e03040c080e3010e3a9c6428d9901423b5c7108df906b600ac12b825d0d36195c718400b995e39cc13680df04ce035427685b9002a119c006800b0c5501d606e802e80c73d240368d848097131c0314047808e012c6c280891b19012e04c80911e81011e7a98d93011a3d1a019ce751cd613446e4402f81d202ac74a808f1d1202340458d6321963a9200dc07f07f601b40254019807a01e407c80f7014a00bc019874b0a22146c00d8075003100ce01780db01f203dc052803d241a03144ba8fd5006500be07c80f7014a)) (q (ReplayFast.packedGroup 4 0x22f2003c05b006e001c3488029002e007c6c6809f1afa1a440148001003a162c2a48d9f1fa641ac00d401f815201b479381811eba1c440418f5a803b03a423e4017800e1a4401480370d120074054806d1e4e3d7400b862c803b1a4401486891b1a367c04f8d7d002e006e3888d9c802f18845824007800e36346cb80170cfe032c0098ffa802f001c6cb8d8d002e36141a680071b2e006c3638d9b1b1a00f46a6401b800e365c6c680171b0a1b7c3f180f6802f11b401680390195001e01b80071eb2005c83a83fb00b1005e0008023006e015c0c08f5d1ffa03a48318ed91fb63c9c01880011c1e00d40c683fb003e033c22487a7227a0c7c7f080511c61001e01b8e0f0036007402b80010cfe01240508d17001a028c8318fdb1ffa06041a68ed5002e14ac074853f1e7237741ad84cb1e6a1b1c0038ef101f600ac02f8df71d7a3214224913d0f46021c2018335064a01f4352804e803b000400e8022807b132c006401d9c1e00dc83a801c8037028401b8001008a008c3a5801a806f016c0238061006e00f401f8f590132365a01fc07100d6363201ec04700c200dc05f8d92807303a47fd40379ff603a403340339b9a02bc6e5402d8002004c002402788da016c01286cd001a00cc03b889480430004001c00300090046000802c801f) (ReplayFast.packedGroup 3 0x24003805b0162000402d913301ed0006000805b000e02ca000c0030da60004003805b00220a4401d801100061b34003805b0015000e003801a80030014003805b001e004c00186cd0002002e073800d112a00cc0138c9c8003001400980030da60004003805b0015004e007801180b6001c026400f80b601cc002c0650026000c05b8011000e00140008025002a01bc29f80d301fa003a009c01900c900260688002800f034402d801308e90016032800101be0024002400380b6031c00380170002152c001401780b600bc05d4007800e005c03790c500b61204370401b80b602e200bc05b0172001c02d802101d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27786 : (runProg 6 (evenMask 217) (s27786,get4 s27786 0) p27786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5077,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z5971 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,(R (R Z7293 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z1017,(R (R Z5269 u100 100) u103 103),Z1017,Z1017⟩,⟨(R (R Z1814 u100 100) u103 103),Z6258,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4385 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1206,(R (R Z5453 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2152,Z6510,Z2152,Z2152⟩,⟨(R Z3025 u63 63),Z7688,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z563,(R (R Z4706 u63 63) u127 127),Z563,Z563⟩,⟨Z1412,(R Z5654 u102 102),Z1412,Z1412⟩,⟨Z2272,Z6849,Z2272,Z2272⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,(R Z5129 u102 102),Z927,Z927⟩,⟨(R u93 Z1590 93),Z6046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z7372,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4118 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R Z5318 u102 102),Z1042,Z1042⟩,⟨Z1832,(R (R Z6314 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z4469,Z483,Z483⟩,⟨Z1316,Z5488,Z1316,Z1316⟩,⟨Z2184,Z6586,Z2184,Z2184⟩,⟨(R u60 Z3072 60),Z7741,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z593,Z4926,Z593,Z593⟩,⟨(R u60 Z1431 60),(R Z5710 u100 100),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2307 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R (R (R Z5171 u63 63) u103 103) u127 127),Z970,Z970⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6110 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4224 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1108,Z5366,Z1108,Z1108⟩,⟨Z1946,Z6362,Z1946,Z1946⟩,⟨(R u120 Z2817 120),(R Z7551 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z507,(R (R Z4551 u63 63) u127 127),Z507,Z507⟩,⟨Z1353,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1353,Z1353⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,⟨(R u126 Z3306 126),(R Z7775 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4966,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1464 u124 124),(R (R Z5761 u100 100) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2333 45),(R Z7015 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z994,Z5230,Z994,Z994⟩,⟨Z1737,(R Z6186 u88 88),Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,(R Z4330 u100 100),Z340,Z340⟩,⟨Z1158,(R (R Z5411 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2041,Z6434,Z2041,Z2041⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7629 u64 64),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z543,(R Z4604 u102 102),Z543,Z543⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨Z2247,(R (R Z6791 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3355,Z7819,Z3355,Z3355⟩⟩,⟨⟨(R Z720 u80 80),(R Z5023 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),(R Z7169 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z5090,Z883,Z883⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5986,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2482,(R (R Z7298 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z165,Z4062,Z165,Z165⟩,⟨Z1024,(R Z5280 u102 102),Z1024,Z1024⟩,⟨Z1820,Z6278,Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,(R Z4390 u103 103),Z455,Z455⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5463 u63 63) u127 127),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2159,Z6534,Z2159,Z2159⟩,⟨(R (R Z3047 u124 124) u127 127),Z7703,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4905,Z568,Z568⟩,⟨(R u60 Z1417 60),(R Z5674 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2291 u124 124),Z6857,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z932,(R Z5138 u100 100),Z932,Z932⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z7397 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,(R Z4152 u100 100),Z244,Z244⟩,⟨(R u93 Z1077 93),(R Z5332 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z6322 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2734,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z491,(R (R Z4509 u63 63) u127 127),Z491,Z491⟩,⟨Z1328,(R Z5511 u100 100),Z1328,Z1328⟩,⟨Z2188,Z6602,Z2188,Z2188⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7748,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z600,(R (R Z4936 u63 63) u127 127),Z600,Z600⟩,⟨Z1441,(R (R Z5717 u102 102) u103 103),Z1441,Z1441⟩,⟨(R u109 Z2314 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R (R Z5182 u63 63) u127 127),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6130,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z314,Z4254,Z314,Z314⟩,⟨Z1117,(R (R Z5373 u100 100) u102 102),Z1117,Z1117⟩,⟨Z1984,Z6382,Z1984,Z1984⟩,⟨(R u120 Z2868 120),(R Z7576 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z511,(R (R Z4560 u100 100) u103 103),Z511,Z511⟩,⟨Z1357,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨Z2223,Z6694,Z2223,Z2223⟩,⟨Z3319,(R Z7786 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4980,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,(R Z5239 u103 103),Z998,Z998⟩,⟨(R Z1762 u100 100),Z6202,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2577 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4336 u102 102),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1169,(R Z5423 u103 103),Z1169,Z1169⟩,⟨(R u45 Z2084 45),(R Z6450 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),(R Z7636 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z547,(R Z4624 u103 103),Z547,Z547⟩,⟨Z1390,(R Z5611 u100 100),Z1390,Z1390⟩,⟨Z2251,Z6810,Z2251,Z2251⟩,⟨Z3375,(R Z7832 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z745 u16 16),Z5036,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,(R Z5105 u100 100),Z906,Z906⟩,⟨(R u29 Z1555 29),Z6006,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2486 u80 80),Z7309,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z173 72),Z4078,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1031,Z5292,Z1031,Z1031⟩,⟨Z1824,(R (R Z6298 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2628,(R (R Z7464 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z466,(R (R Z4419 u63 63) u127 127),Z466,Z466⟩,⟨(R u93 Z1281 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,Z6550,Z2166,Z2166⟩,⟨(R u60 Z3054 60),Z7712,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z579,(R Z4911 u100 100),Z579,Z579⟩,⟨(R u60 Z1422 60),(R Z5682 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),Z6864,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z5148 u100 100) u102 102),Z941,Z941⟩,⟨(R (R Z1630 u16 16) u64 64),Z6078,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,(R (R Z4186 u63 63) u127 127),Z267,Z267⟩,⟨Z1095,Z5345,Z1095,Z1095⟩,⟨(R u45 Z1886 45),(R (R Z6334 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2764 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z498,(R Z4514 u100 100),Z498,Z498⟩,⟨Z1335,Z5526,Z1335,Z1335⟩,⟨Z2199,Z6622,Z2199,Z2199⟩,⟨(R u126 Z3201 126),Z7754,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z607,Z4947,Z607,Z607⟩,⟨Z1447,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2319 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,(R (R Z5207 u63 63) u127 127),Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,(R (R Z4310 u63 63) u127 127),Z320,Z320⟩,⟨(R Z1143 u88 88),(R (R (R Z5381 u63 63) u100 100) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R Z6402 u88 88),Z1996,Z1996⟩,⟨(R u120 Z2874 120),Z7581,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z522,(R Z4568 u100 100),Z522,Z522⟩,⟨Z1362,(R (R Z5580 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2239,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2239,Z2239⟩,⟨Z3327,Z7799,Z3327,Z3327⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5001 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1476 29),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,(R (R Z5257 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1782,Z6218,Z1782,Z1782⟩,⟨(R u49 Z2587 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4352,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1195 u88 88),(R Z5435 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6470 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2978 126),(R (R Z7651 u64 64) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z554,(R (R (R Z4648 u63 63) u103 103) u127 127),Z554,Z554⟩,⟨Z1395,(R Z5626 u103 103),Z1395,Z1395⟩,⟨Z2255,(R Z6838 u64 64),Z2255,Z2255⟩,Z3390⟩,⟨⟨Z750,(R (R Z5050 u63 63) u127 127),Z750,Z750⟩,⟨(R u29 Z1503 29),Z5915,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z7238,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z5121,Z921,Z921⟩,⟨(R u29 Z1567 29),Z6030,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),(R Z7341 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z181,(R Z4088 u102 102),Z181,Z181⟩,⟨(R Z1038 u88 88),(R (R Z5306 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R (R Z6306 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u120 Z2667 120),(R (R Z7469 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z475,Z4447,Z475,Z475⟩,⟨(R u93 Z1293 93),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z6570,Z2177,Z2177⟩,⟨(R u60 Z3061 60),Z7733,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4920 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1426 60),(R (R Z5697 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R Z6877 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,(R Z5159 u102 102),Z962,Z962⟩,⟨(R Z1654 u88 88),Z6094,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2518 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4196,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1101,Z5358,Z1101,Z1101⟩,⟨Z1937,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1937,Z1937⟩,⟨(R u126 Z2778 126),(R Z7506 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z502,Z4531,Z502,Z502⟩,⟨Z1347,(R (R Z5542 u100 100) u102 102),Z1347,Z1347⟩,⟨Z2210,Z6638,Z2210,Z2210⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7768 u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z614 u80 80),Z4955,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1456,(R (R Z5737 u63 63) u127 127),Z1456,Z1456⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6981 u64 64) u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,Z5216,Z990,Z990⟩,⟨Z1729,Z6170,Z1729,Z1729⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4315,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1147 u88 88),(R Z5391 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R u120 Z2883 120),(R Z7611 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z536,(R Z4595 u102 102),Z536,Z536⟩,⟨Z1375,Z5593,Z1375,Z1375⟩,⟨Z2243,(R (R Z6785 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3339,(R Z7807 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z5015 u100 100),Z696,Z696⟩,⟨(R u93 Z1485 93),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),(R Z7106 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,Z5262,Z1006,Z1006⟩,⟨Z1789,Z6242,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4368 u63 63) u127 127),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5443,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2144,(R (R Z6490 u64 64) u88 88),Z2144,Z2144⟩,⟨(R u126 Z2991 126),(R Z7667 u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z559,(R (R Z4671 u63 63) u127 127),Z559,Z559⟩,⟨Z1408,(R (R Z5637 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2260,Z6842,Z2260,Z2260⟩,Z3422⟩,⟨⟨(R Z774 u80 80),Z5067,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),Z5939,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7267,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5078 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,(R (R Z7294 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z162 u8 8),Z3868,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1018,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1018,Z1018⟩,⟨(R Z1815 u100 100),Z6262,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2612 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4386 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1212,(R Z5454 u100 100),Z1212,Z1212⟩,⟨Z2156,Z6518,Z2156,Z2156⟩,⟨Z3041,Z7693,Z3041,Z3041⟩⟩,⟨⟨Z564,(R (R Z4707 u63 63) u127 127),Z564,Z564⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨Z2275,Z6850,Z2275,Z2275⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z5132,Z928,Z928⟩,⟨(R u93 Z1591 93),Z6050,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R Z7376 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4119 u63 63) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1044 29),(R Z5319 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z6315 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,(R Z4476 u100 100),Z486,Z486⟩,⟨Z1321,(R (R Z5493 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2185,Z6590,Z2185,Z2185⟩,⟨(R (R u60 Z3075 60) u64 64),Z7742,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z594,(R Z4928 u102 102),Z594,Z594⟩,⟨(R u60 Z1432 60),(R Z5711 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2308 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z5172,Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,(R (R Z4250 u63 63) u127 127),Z290,Z290⟩,⟨Z1111,Z5367,Z1111,Z1111⟩,⟨Z1948,Z6366,Z1948,Z1948⟩,⟨(R u120 Z2820 120),(R Z7567 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z508,(R (R Z4552 u63 63) u127 127),Z508,Z508⟩,⟨Z1354,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1354,Z1354⟩,⟨Z2220,Z6674,Z2220,Z2220⟩,⟨(R u120 Z3310 120),Z7776,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4968,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1465 u124 124),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2334 45),(R Z7030 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z995,(R (R Z5234 u63 63) u127 127),Z995,Z995⟩,⟨(R (R Z1759 u100 100) u102 102),Z6190,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,(R Z4332 u100 100),Z343,Z343⟩,⟨Z1160,Z5418,Z1160,Z1160⟩,⟨(R (R Z2053 u8 8) u56 56),Z6438,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7632 u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z544,(R (R (R Z4618 u63 63) u102 102) u127 127),Z544,Z544⟩,⟨Z1384,(R (R Z5607 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u60 Z2248 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3357,(R Z7822 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R Z5093 u102 102),Z894,Z894⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5990,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2483 u80 80),(R (R Z7304 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z166 u8 8),Z4066,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1025,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1025,Z1025⟩,⟨Z1821,Z6282,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,(R Z4392 u103 103),Z459,Z459⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5464 u100 100) u102 102),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2160,Z6538,Z2160,Z2160⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7704 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z569,Z4907,Z569,Z569⟩,⟨Z1418,(R Z5675 u102 102),Z1418,Z1418⟩,⟨(R (R Z2292 u100 100) u124 124),Z6858,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,Z5142,Z933,Z933⟩,⟨(R Z1627 u16 16),Z6066,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,(R Z4154 u102 102),Z247,Z247⟩,⟨(R u93 Z1082 93),(R (R Z5339 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R (R Z6323 u16 16) u80 80),Z1837,Z1837⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7484 u16 16) u80 80),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z492,(R (R Z4510 u63 63) u127 127),Z492,Z492⟩,⟨Z1329,(R Z5512 u102 102),Z1329,Z1329⟩,⟨Z2189,Z6606,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7749,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z601,Z4937,Z601,Z601⟩,⟨Z1442,(R Z5718 u102 102),Z1442,Z1442⟩,⟨(R u109 Z2315 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z5186 u63 63) u127 127),Z982,Z982⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,Z4256,Z315,Z315⟩,⟨Z1119,(R (R Z5374 u100 100) u103 103),Z1119,Z1119⟩,⟨Z1987,Z6386,Z1987,Z1987⟩,⟨(R u120 Z2869 120),(R (R Z7577 u64 64) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z512,(R Z4562 u100 100),Z512,Z512⟩,⟨Z1358,Z5567,Z1358,Z1358⟩,⟨Z2224,Z6720,Z2224,Z2224⟩,⟨Z3320,(R Z7795 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4986,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7073 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R (R Z5246 u63 63) u127 127),Z999,Z999⟩,⟨(R Z1763 u102 102),Z6206,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2578 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4338 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1170,(R (R Z5430 u63 63) u127 127),Z1170,Z1170⟩,⟨(R u45 Z2090 45),(R Z6454 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2946,(R Z7641 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z548,(R Z4627 u103 103),Z548,Z548⟩,⟨Z1391,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1391,Z1391⟩,⟨(R u60 Z2252 60),(R Z6821 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3378,(R Z7836 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z746 u16 16),Z5037,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5856 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2435,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R Z5106 u102 102),Z907,Z907⟩,⟨(R u29 Z1556 29),Z6010,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2487 u80 80),(R Z7320 u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z175,(R Z4083 u100 100),Z175,Z175⟩,⟨Z1035,Z5293,Z1035,Z1035⟩,⟨Z1825,(R (R Z6299 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u60 Z2648 60),(R (R Z7466 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z471,(R (R Z4420 u63 63) u127 127),Z471,Z471⟩,⟨(R u93 Z1286 93),(R (R Z5473 u102 102) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,Z6554,Z2174,Z2174⟩,⟨(R u60 Z3055 60),Z7714,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z580,(R Z4912 u102 102),Z580,Z580⟩,⟨(R u60 Z1423 60),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),(R Z6868 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z957,(R (R Z5149 u100 100) u103 103),Z957,Z957⟩,⟨(R (R Z1631 u16 16) u64 64),Z6082,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4187 u63 63) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1096,(R (R Z5351 u63 63) u127 127),Z1096,Z1096⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6341 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z499,(R Z4518 u102 102),Z499,Z499⟩,⟨Z1337,Z5527,Z1337,Z1337⟩,⟨Z2203,Z6623,Z2203,Z2203⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7758 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z611,(R (R Z4951 u63 63) u127 127),Z611,Z611⟩,⟨Z1450,(R Z5726 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2321 109),(R Z6958 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3528⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨Z986,Z5210,Z986,Z986⟩,⟨Z1712,Z6150,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4312 u63 63) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1144 u88 88),(R Z5383 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1998,Z6406,Z1998,Z1998⟩,⟨(R u120 Z2877 120),Z7590,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z528,(R (R (R Z4586 u63 63) u100 100) u127 127),Z528,Z528⟩,⟨Z1368,(R Z5588 u100 100),Z1368,Z1368⟩,⟨Z2240,(R (R Z6782 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3328,(R Z7802 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z693 u16 16),(R Z5004 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1479 29),(R Z5796 u102 102),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R Z5258 u100 100),Z1003,Z1003⟩,⟨Z1783,(R (R Z6234 u16 16) u80 80),Z1783,Z1783⟩,⟨(R u49 Z2588 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4365 u63 63) u127 127),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1196 u88 88),Z5436,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6474 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2979 126),(R (R Z7659 u64 64) u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z555,Z4651,Z555,Z555⟩,⟨Z1400,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1400,Z1400⟩,⟨(R u60 Z2256 60),Z6839,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3410⟩,⟨⟨(R Z771 u80 80),(R Z5063 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),Z5919,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7239,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z5122,Z922,Z922⟩,⟨(R u93 Z1580 93),Z6034,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z7343,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z184 72),Z4096,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1039,Z5313,Z1039,Z1039⟩,⟨Z1829,(R (R Z6307 u16 16) u80 80),Z1829,Z1829⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7470 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z476,(R (R Z4466 u63 63) u127 127),Z476,Z476⟩,⟨(R u93 Z1299 93),(R Z5481 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,Z6574,Z2178,Z2178⟩,⟨(R u60 Z3066 60),Z7734,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z589,Z4922,Z589,Z589⟩,⟨(R u60 Z1428 60),(R (R Z5701 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2304 45),(R Z6880 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,(R (R (R Z5164 u63 63) u102 102) u127 127),Z967,Z967⟩,⟨(R Z1655 u80 80),(R Z6098 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,(R Z4215 u100 100),Z281,Z281⟩,⟨Z1102,(R (R Z5362 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1940,Z6350,Z1940,Z1940⟩,⟨Z2787,(R (R Z7511 u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z503,Z4534,Z503,Z503⟩,⟨Z1348,(R (R Z5543 u100 100) u103 103),Z1348,Z1348⟩,⟨Z2211,Z6654,Z2211,Z2211⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7769,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4957 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5742 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2329,Z6982,Z2329,Z2329⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,(R (R Z5221 u63 63) u127 127),Z991,Z991⟩,⟨Z1734,(R (R Z6174 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2554 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4316,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1148,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1148,Z1148⟩,⟨Z2031,Z6422,Z2031,Z2031⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7612,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z539,(R Z4596 u102 102),Z539,Z539⟩,⟨Z1380,(R (R Z5597 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2244,(R (R Z6786 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3351,(R Z7816 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z714,(R Z5016 u100 100),Z714,Z714⟩,⟨(R u93 Z1486 93),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R Z7117 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,Z5263,Z1007,Z1007⟩,⟨Z1791,(R Z6246 u88 88),Z1791,Z1791⟩,⟨(R u113 Z2602 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4378,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,(R Z5445 u102 102),Z1200,Z1200⟩,⟨Z2145,Z6494,Z2145,Z2145⟩,⟨(R Z2996 u124 124),(R Z7671 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z560,(R (R Z4672 u63 63) u127 127),Z560,Z560⟩,⟨Z1409,(R (R Z5642 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u60 Z2261 60),Z6843,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3424⟩,⟨⟨Z776,Z5068,Z776,Z776⟩,⟨(R u93 Z1528 93),Z5954,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2466,(R Z7271 u64 64),Z2466,Z2466⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5079 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5978,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2475,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2475,Z2475⟩⟩,⟨⟨(R Z163 u8 8),Z3875,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1019,(R Z5278 u102 102),Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z6266,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4387 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5455 u102 102),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2157,Z6527,Z2157,Z2157⟩,⟨Z3045,Z7695,Z3045,Z3045⟩⟩,⟨⟨Z565,(R (R Z4708 u63 63) u127 127),Z565,Z565⟩,⟨Z1414,(R (R Z5662 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2281,(R Z6855 u64 64),Z2281,Z2281⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z5133,Z930,Z930⟩,⟨(R u93 Z1593 93),(R Z6054 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z7382 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4120 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z5330 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z6318 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4491,Z488,Z488⟩,⟨Z1322,(R (R Z5498 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2186,Z6594,Z2186,Z2186⟩,⟨(R (R u60 Z3077 60) u64 64),Z7746,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z595,Z4930,Z595,Z595⟩,⟨(R u60 Z1433 60),(R Z5712 u100 100),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2312 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,Z5173,Z972,Z972⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4251 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z1949,Z6374,Z1949,Z1949⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7570 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z509,(R (R Z4556 u100 100) u102 102),Z509,Z509⟩,⟨Z1355,(R Z5559 u103 103),Z1355,Z1355⟩,⟨Z2221,Z6678,Z2221,Z2221⟩,⟨Z3317,Z7780,Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4973,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1468 29),(R Z5768 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z996,(R Z5237 u100 100),Z996,Z996⟩,⟨(R (R Z1760 u100 100) u102 102),Z6194,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2575,(R (R Z7441 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z352 u103 103),(R Z4333 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1165,(R Z5421 u100 100),Z1165,Z1165⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6442,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z2893,(R Z7633 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z545,(R (R (R Z4619 u63 63) u102 102) u127 127),Z545,Z545⟩,⟨Z1385,(R (R Z5608 u100 100) u102 102),Z1385,Z1385⟩,⟨Z2249,(R Z6794 u88 88),Z2249,Z2249⟩,⟨Z3359,(R Z7826 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z5030 u103 103),Z722,Z722⟩,⟨(R u93 Z1493 93),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,Z5095,Z904,Z904⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨(R Z2484 u80 80),(R (R Z7305 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z167 u8 8),Z4070,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1029,(R Z5286 u103 103),Z1029,Z1029⟩,⟨Z1822,Z6286,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨Z1254,(R (R Z5465 u100 100) u103 103),Z1254,Z1254⟩,⟨Z2162,Z6542,Z2162,Z2162⟩,⟨(R Z3049 u124 124),Z7706,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z573,Z4908,Z573,Z573⟩,⟨Z1419,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1419,Z1419⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6862 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z5143,Z934,Z934⟩,⟨(R Z1628 u64 64),Z6070,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,(R Z4156 u102 102),Z255,Z255⟩,⟨(R u93 Z1083 93),Z5341,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R (R Z6326 u16 16) u80 80),Z1838,Z1838⟩,⟨(R Z2757 u56 56),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z496,(R (R Z4511 u63 63) u127 127),Z496,Z496⟩,⟨Z1330,(R (R Z5520 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2197,Z6610,Z2197,Z2197⟩,⟨(R u126 Z3195 126),Z7750,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z605,(R Z4942 u100 100),Z605,Z605⟩,⟨Z1444,(R Z5719 u102 102),Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,(R Z5198 u100 100),Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6138,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z316,(R Z4273 u100 100),Z316,Z316⟩,⟨Z1140,(R Z5376 u100 100),Z1140,Z1140⟩,⟨Z1989,Z6394,Z1989,Z1989⟩,⟨(R u120 Z2871 120),Z7578,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z518,(R Z4564 u100 100),Z518,Z518⟩,⟨Z1359,(R (R Z5571 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2237,(R Z6747 u64 64),Z2237,Z2237⟩,⟨Z3321,(R Z7796 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4990 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,(R Z5249 u102 102),Z1000,Z1000⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4340 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1186,(R Z5433 u100 100),Z1186,Z1186⟩,⟨(R u109 Z2110 109),(R Z6458 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2961 60),(R Z7645 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z550,(R Z4628 u103 103),Z550,Z550⟩,⟨Z1393,(R (R Z5617 u102 102) u103 103),Z1393,Z1393⟩,⟨Z2253,(R Z6823 u88 88),Z2253,Z2253⟩,Z3384⟩,⟨⟨(R Z747 u16 16),(R (R Z5041 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5875,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2446,(R Z7233 u88 88),Z2446,Z2446⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R (R Z5114 u63 63) u127 127),Z908,Z908⟩,⟨(R u29 Z1564 29),Z6014,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z7321,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4084 u100 100),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1036 u88 88),(R (R Z5297 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1826,Z1826⟩,⟨(R Z2651 u56 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨(R u93 Z1287 93),(R Z5474 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,Z6562,Z2175,Z2175⟩,⟨(R u60 Z3056 60),Z7716,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z581,(R Z4913 u103 103),Z581,Z581⟩,⟨Z1424,Z5688,Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z6869,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z959,(R (R (R Z5156 u63 63) u100 100) u127 127),Z959,Z959⟩,⟨(R (R Z1632 u16 16) u64 64),Z6086,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4188 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1098,(R Z5353 u100 100),Z1098,Z1098⟩,⟨Z1931,(R (R Z6342 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u120 Z2773 120),(R Z7489 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z500,Z4526,Z500,Z500⟩,⟨Z1341,(R (R Z5531 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2204,(R Z6626 u64 64),Z2204,Z2204⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7765 u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4952,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6960,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3530⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z988,(R Z5213 u102 102),Z988,Z988⟩,⟨Z1723,Z6154,Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4313,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1145 u88 88),(R Z5384 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1999,Z6410,Z1999,Z1999⟩,⟨(R u120 Z2878 120),(R Z7596 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z531,(R (R (R Z4587 u63 63) u100 100) u127 127),Z531,Z531⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨Z2241,(R (R Z6783 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3333,Z7803,Z3333,Z3333⟩⟩,⟨⟨(R Z694 u16 16),Z5007,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5797 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z7082,Z2382,Z2382⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R Z5259 u102 102),Z1004,Z1004⟩,⟨Z1787,(R (R Z6235 u16 16) u80 80),Z1787,Z1787⟩,⟨(R u49 Z2589 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z4366 u63 63) u127 127),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1197 u88 88),Z5437,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6478 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2989 126),(R Z7660 u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z556,Z4652,Z556,Z556⟩,⟨Z1406,Z5632,Z1406,Z1406⟩,⟨(R u60 Z2258 60),Z6840,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3412⟩,⟨⟨(R Z772 u80 80),(R Z5064 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5923,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7240,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,(R (R Z5126 u63 63) u127 127),Z923,Z923⟩,⟨(R u93 Z1581 93),Z6038,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z7346,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z191 u100 100),Z4099,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1040 u88 88),Z5316,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,(R (R Z6310 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,(R (R Z4467 u63 63) u127 127),Z477,Z477⟩,⟨Z1304,(R Z5482 u103 103),Z1304,Z1304⟩,⟨Z2182,Z6578,Z2182,Z2182⟩,⟨(R u60 Z3067 60),Z7735,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4923,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),(R (R Z5708 u100 100) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2305 45),(R Z6882 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,(R Z5165 u103 103),Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),Z6102,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4216 u100 100),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1106,(R Z5363 u100 100),Z1106,Z1106⟩,⟨Z1943,(R Z6354 u88 88),Z1943,Z1943⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7530 u64 64),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z504,Z4536,Z504,Z504⟩,⟨Z1349,(R Z5545 u100 100),Z1349,Z1349⟩,⟨Z2212,Z6658,Z2212,Z2212⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7770,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4960,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z5746 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2330 45),Z6983,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,(R Z5226 u102 102),Z992,Z992⟩,⟨Z1735,Z6178,Z1735,Z1735⟩,⟨(R u113 Z2555 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4318,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1154,Z5398,Z1154,Z1154⟩,⟨Z2032,Z6426,Z2032,Z2032⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7616,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z541,(R Z4602 u102 102),Z541,Z541⟩,⟨Z1381,(R Z5598 u100 100),Z1381,Z1381⟩,⟨(R u60 Z2245 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3352,(R Z7817 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5817 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),(R Z7136 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3579⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1008,(R (R Z5267 u63 63) u127 127),Z1008,Z1008⟩,⟨(R (R Z1812 u100 100) u103 103),Z6251,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z429,(R Z4382 u100 100),Z429,Z429⟩,⟨Z1202,(R Z5446 u103 103),Z1202,Z1202⟩,⟨Z2150,Z6498,Z2150,Z2150⟩,⟨Z2999,(R (R Z7672 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z561,(R (R Z4691 u63 63) u127 127),Z561,Z561⟩,⟨Z1410,(R (R Z5646 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u60 Z2262 60),(R Z6847 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5962,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2467,(R Z7277 u64 64),Z2467,Z2467⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5087 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5982 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,(R (R Z7296 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z164 u8 8),Z3881,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1023,(R Z5279 u102 102),Z1023,Z1023⟩,⟨Z1819,Z6270,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4388 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5458,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2158,(R Z6530 u64 64),Z2158,Z2158⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7696 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4904,Z567,Z567⟩,⟨Z1416,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1416,Z1416⟩,⟨(R (R Z2289 u100 100) u124 124),Z6856,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,(R (R Z5137 u63 63) u127 127),Z931,Z931⟩,⟨(R Z1604 u127 127),Z6058,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),(R Z7387 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4136,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R Z5331 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R (R Z6321 u16 16) u80 80),Z1835,Z1835⟩,⟨(R Z2731 u125 125),(R (R Z7481 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z489,Z4494,Z489,Z489⟩,⟨Z1327,(R (R Z5502 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2187,(R Z6598 u64 64),Z2187,Z2187⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7747 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨Z1440,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R (R Z5177 u63 63) u127 127),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6122 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,(R (R Z4252 u63 63) u127 127),Z300,Z300⟩,⟨Z1116,(R (R Z5372 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1983,Z6378,Z1983,Z1983⟩,⟨(R u120 Z2867 120),(R Z7572 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z510,(R (R Z4558 u100 100) u103 103),Z510,Z510⟩,⟨Z1356,(R Z5560 u103 103),Z1356,Z1356⟩,⟨Z2222,Z6690,Z2222,Z2222⟩,⟨Z3318,(R Z7781 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4978 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5769 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z997,(R Z5238 u102 102),Z997,Z997⟩,⟨(R (R Z1761 u100 100) u102 102),Z6198,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4334 u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1167,(R Z5422 u102 102),Z1167,Z1167⟩,⟨Z2083,(R Z6446 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z7635 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z546,(R (R (R Z4620 u63 63) u102 102) u127 127),Z546,Z546⟩,⟨Z1388,(R Z5610 u100 100),Z1388,Z1388⟩,⟨(R u60 Z2250 60),(R Z6806 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3373,(R Z7829 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z724,(R (R (R Z5035 u63 63) u103 103) u127 127),Z724,Z724⟩,⟨(R u93 Z1494 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,(R (R Z5101 u63 63) u127 127),Z905,Z905⟩,⟨(R u29 Z1554 29),Z5998,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z172 72),Z4074,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1030,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1030,Z1030⟩,⟨Z1823,(R (R Z6294 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2626,(R (R Z7463 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z465,(R (R Z4418 u63 63) u127 127),Z465,Z465⟩,⟨(R u29 Z1255 29),(R Z5467 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,Z6546,Z2165,Z2165⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7711 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4910,Z575,Z575⟩,⟨(R u60 Z1420 60),(R Z5681 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6863,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z5147 u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6074,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z264,Z4164,Z264,Z264⟩,⟨Z1091,(R Z5342 u100 100),Z1091,Z1091⟩,⟨(R u45 Z1873 45),(R (R Z6330 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7486 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z497,(R (R Z4512 u63 63) u127 127),Z497,Z497⟩,⟨Z1333,(R Z5524 u103 103),Z1333,Z1333⟩,⟨Z2198,Z6614,Z2198,Z2198⟩,⟨(R u126 Z3196 126),(R Z7753 u64 64),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z606,(R Z4943 u102 102),Z606,Z606⟩,⟨Z1445,(R Z5720 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2318 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,Z5202,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z318,(R (R Z4309 u63 63) u127 127),Z318,Z318⟩,⟨(R Z1142 u88 88),(R Z5377 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R Z6398 u64 64),Z1994,Z1994⟩,⟨(R u120 Z2872 120),Z7580,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z519,(R Z4567 u100 100),Z519,Z519⟩,⟨Z1360,(R (R Z5576 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2238,(R (R Z6780 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3323,Z7797,Z3323,Z3323⟩⟩,⟨⟨Z671,Z4997,Z671,Z671⟩,⟨(R u29 Z1475 29),(R (R Z5790 u102 102) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7075 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z5253,Z1001,Z1001⟩,⟨Z1770,Z6214,Z1770,Z1770⟩,⟨(R u49 Z2586 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4350,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1193,(R Z5434 u102 102),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z6462 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),(R Z7650 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z551,(R (R (R Z4647 u63 63) u103 103) u127 127),Z551,Z551⟩,⟨Z1394,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1394,Z1394⟩,⟨(R u60 Z2254 60),Z6831,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3385⟩,⟨⟨(R Z748 u16 16),(R (R Z5046 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5899,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),(R Z7236 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,(R Z5117 u100 100),Z920,Z920⟩,⟨(R u29 Z1565 29),(R Z6026 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R Z7332 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4086 u102 102),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1037 u88 88),(R (R Z5302 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1827,Z1827⟩,⟨(R u120 Z2661 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z473,(R Z4434 u102 102),Z473,Z473⟩,⟨(R u93 Z1292 93),(R Z5475 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,(R Z6566 u64 64),Z2176,Z2176⟩,⟨(R u60 Z3060 60),(R Z7726 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z585,Z4915,Z585,Z585⟩,⟨Z1425,(R (R Z5692 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u45 Z2302 45),(R Z6873 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z5158 u102 102),Z960,Z960⟩,⟨(R (R Z1653 u80 80) u88 88),Z6090,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4194,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1099,(R Z5355 u103 103),Z1099,Z1099⟩,⟨Z1936,(R (R Z6343 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7501 u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z501,Z4529,Z501,Z501⟩,⟨Z1342,(R (R Z5541 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7767 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4953,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1453,Z5733,Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R Z6980 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z5215,Z989,Z989⟩,⟨Z1725,Z6162,Z1725,Z1725⟩,⟨(R u113 Z2552 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4314,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1146,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1146,Z1146⟩,⟨Z2001,Z6414,Z2001,Z2001⟩,⟨(R u120 Z2880 120),Z7607,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z532,(R (R (R Z4588 u63 63) u100 100) u127 127),Z532,Z532⟩,⟨Z1370,Z5592,Z1370,Z1370⟩,⟨Z2242,(R (R Z6784 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3335,Z7806,Z3335,Z3335⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5011 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z7091,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z5261,Z1005,Z1005⟩,⟨Z1788,Z6238,Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4367 u63 63) u127 127),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1198 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R Z6487 u88 88),Z2136,Z2136⟩,⟨(R u126 Z2990 126),(R Z7661 u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z557,Z4655,Z557,Z557⟩,⟨Z1407,Z5633,Z1407,Z1407⟩,⟨(R u60 Z2259 60),Z6841,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3413⟩,⟨⟨(R Z773 u80 80),Z5066,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1508 29),Z5935,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7256 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z5127,Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z7351,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨(R Z1041 u88 88),(R Z5317 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,(R (R Z6311 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,(R (R Z4468 u63 63) u127 127),Z478,Z478⟩,⟨Z1307,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1307,Z1307⟩,⟨Z2183,Z6582,Z2183,Z2183⟩,⟨(R u60 Z3068 60),(R Z7740 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4924,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R (R Z5709 u100 100) u103 103),Z1430,Z1430⟩,⟨(R u45 Z2306 45),(R Z6883 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5166 u103 103),Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),Z6106,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4222 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1107,(R Z5364 u102 102),Z1107,Z1107⟩,⟨Z1945,Z6358,Z1945,Z1945⟩,⟨(R Z2810 u56 56),Z7546,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z506,(R (R Z4550 u63 63) u127 127),Z506,Z506⟩,⟨Z1352,(R Z5546 u100 100),Z1352,Z1352⟩,⟨Z2217,Z6662,Z2217,Z2217⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7774,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z618,(R (R Z4965 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1463 u124 124),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2331 45),Z6988,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,(R Z5227 u103 103),Z993,Z993⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4328,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1155,(R (R Z5407 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2035,Z6430,Z2035,Z2035⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7617 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z542,(R Z4603 u102 102),Z542,Z542⟩,⟨Z1382,(R Z5599 u102 102),Z1382,Z1382⟩,⟨Z2246,(R (R Z6788 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3353,Z7818,Z3353,Z3353⟩⟩,⟨⟨(R Z719 u80 80),(R Z5022 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5818 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z7152,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1009,(R (R Z5268 u100 100) u102 102),Z1009,Z1009⟩,⟨(R (R Z1813 u100 100) u103 103),Z6254,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1203,Z5448,Z1203,Z1203⟩,⟨Z2151,Z6502,Z2151,Z2151⟩,⟨(R u60 Z3009 60),(R (R Z7684 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z562,(R (R Z4692 u63 63) u127 127),Z562,Z562⟩,⟨Z1411,(R Z5653 u100 100),Z1411,Z1411⟩,⟨Z2269,Z6848,Z2269,Z2269⟩,Z3428⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5074,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5970 u16 16) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2469,(R Z7282 u64 64),Z2469,Z2469⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27786 ok27786)
