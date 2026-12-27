import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 156136825397268) (lf 6420178585559972954128) (lf 156136825397268) (lf 156136825397268)) (node (lf 12819226783) (lf 109962437656616) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1212436) (lf 1892547) (lf 1892547))) (node (node (lf 40133852209157) (lf 3342697) (lf 40133852209157) (lf 40133852209157)) (node (lf 31338833174537) (lf 86871619387416) (lf 31338833174537) (lf 31338833174537)) (node (lf 972888033719779464) (lf 11677384750) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1049465172316979368) (lf 140748629475366) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 17043571204103) (lf 783715955829489692) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154468879) (lf 6641584557038233780252) (lf 3154468879) (lf 3154468879)) (node (lf 9003002017000365523092) (lf 117661166649416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990184) (lf 9002839861568947552294) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516339626117) (lf 123158389325878) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460757) (lf 774706000950558750) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827019) (lf 7305793433487435923464) (lf 1827019) (lf 1827019)) (node (lf 8658083937) (lf 134156257230956) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 122056462221454) (lf 6641602564839673528336) (lf 122056462221454) (lf 122056462221454)) (node (lf 42336097181701) (lf 139649252048936) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 118757188632596) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 9371720692151699734552) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939107644646129676) (lf 8855401021365870575662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 134153572876356) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 89620801486878) (lf 10671480967) (lf 10671480967)) (node (lf 385069) (lf 7379481341585722294300) (lf 385069) (lf 385069)) (node (lf 122610110881991) (lf 117661971955796) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 108863999754296) (lf 7852564565) (lf 7852564565))) (node (node (lf 47832447049751) (lf 1335372) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 900806791724974110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 8560262102494514708488) (lf 14832803997) (lf 14832803997)) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 11543167020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 734170311808974864) (lf 1006739467) (lf 1006739467)) (node (lf 7181017131) (lf 963853888912801816) (lf 7181017131) (lf 7181017131)) (node (lf 16309215443) (lf 1080962874132234292) (lf 16309215443) (lf 16309215443)) (node (lf 13503584177088541540398) (lf 2097280) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1204243) (lf 11274616867) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 10469425180) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 6124958618387998687240) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798700558169410289718) (lf 118760409858116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963857191810515078) (lf 15033720928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973658265) (lf 116558836432926) (lf 101716973658265) (lf 101716973658265)) (node (lf 2089183) (lf 107761535320076) (lf 2089183) (lf 2089183)) (lf 3195157))) (node (node (node (lf 2617434119) (lf 3473755) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 5829873772398985314328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 9371909854331165917228) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 1144003925214478352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 9371909843336049639448) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530389) (lf 1008922871206674486) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718383) (lf 7969741127546529169444) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190509573) (lf 95668450983982) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 8265105201110486532124) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622493385) (lf 134149546344456) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093889002893308837950) (lf 140750776959046) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466222563498) (lf 9371720700947792756776) (lf 104466222563498) (lf 104466222563498)) (node (lf 140752589668568) (lf 8560036925811680657422) (lf 140752589668568) (lf 140752589668568)) (lf 3440927)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 120956816359564) (lf 7822131135164449013776) (lf 120956816359564) (lf 120956816359564)) (node (lf 516153) (lf 1144006672785178664) (lf 516153) (lf 516153)) (node (lf 1925283) (lf 130851816718356) (lf 1925283) (lf 1925283))) (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 756688303906160664) (lf 2751766537) (lf 2751766537)) (node (lf 1044953874296242312) (lf 109962840309806) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 118759604551736) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 954848888547205148) (lf 96216999387275) (lf 96216999387275)) (node (lf 7449468943) (lf 8855193845887406506012) (lf 7449468943) (lf 7449468943)) (node (lf 48934106488855) (lf 1008922871206674508) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 8560181054193896308774) (lf 1990771) (lf 1990771))) (node (node (lf 6641530511650192507012) (lf 548918) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 8855211861385427648542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 9002893888271801679880) (lf 6510321749) (lf 6510321749)) (node (lf 8657969249) (lf 8707908156658962727000) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 94567664025616) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 8264925065921484406828) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 9003074038853966594068) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 8264925054926368129048) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966907023) (lf 123156980039726) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873069) (lf 127556637229126) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 963859941058854942) (lf 1187857) (lf 1187857)) (node (lf 385041) (lf 95667980976156) (lf 385041) (lf 385041)) (node (lf 135804116164807) (lf 139652204838996) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 129754720993336) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421443301523) (lf 1080980469741125716) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 1080950779504148510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523620447) (lf 9445777875628221857800) (lf 8523620447) (lf 8523620447)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 9664118800) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 954857684640301100) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 107762206408726) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 774708755769425936) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 1143997876691976216) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 8855401024664405458996) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 134154915053656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 810742494416699427) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 109961632350236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332425) (lf 82472499068936) (lf 53332287332425) (lf 53332287332425)) (node (lf 139654554599654) (lf 134153572876356) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 48929945346069) (lf 1144037463741677664) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716906541208) (lf 9371909846634584522782) (lf 101716906541208) (lf 101716906541208)) (node (lf 12987084341976450695256) (lf 129751768203276) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3326231))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583082487970) (lf 7379400274593406222360) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12101460469257547055112) (lf 131952938975276) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282160193960349040680) (lf 129753378816036) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 86321394720901) (lf 83566507876376) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 131951596797976) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510599237781) (lf 1008923970718318646) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211053) (lf 9445480653445977653284) (lf 7584211053) (lf 7584211053))) (node (node (lf 86321931657363) (lf 11677319203) (lf 86321931657363) (lf 86321931657363)) (node (lf 11363716797751741530132) (lf 123155772080156) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008925627905638600) (lf 7969732104954111623176) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358953151) (lf 8707908146763358076998) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101715094446217) (lf 7822104113566684741648) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915929829532) (lf 95668786282536) (lf 103915929829532) (lf 103915929829532)) (node (lf 876647) (lf 108861181181966) (lf 876647) (lf 876647)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 6420223621556246741008) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8265105207707556298792) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 7305658332095684329492) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209028) (lf 3342703) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 9371702677753190219800) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925323) (lf 11677564974) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 1080971123422527516) (lf 9731956871) (lf 9731956871)) (node (lf 105015105872015) (lf 6641602571436743295004) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641372183) (lf 1008923970718318668) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796951) (lf 7895990176750040891422) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820749) (lf 8707754990291166740488) (lf 6241820749) (lf 6241820749)) (node (lf 141304291786976) (lf 9003083094431732973676) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 783705505100316688) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 7896017206044386557996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 1228822) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 810731499434704920) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130855441318030) (lf 954862082686631988) (lf 130855441318030) (lf 130855441318030)) (node (lf 131957302050988) (lf 135253218738246) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1140957193) (lf 10940039198) (lf 1140957193) (lf 1140957193)) (node (lf 7583670313) (lf 8264952078723155656732) (lf 7583670313) (lf 7583670313)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706416484532) (lf 8781623057767711047736) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118207768879239) (lf 1144030862041055299) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 109961766567966) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523603999) (lf 101164465455116) (lf 8523603999) (lf 8523603999)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 9664299024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 11543347244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 127553416003606) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 954842291477438480) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1008889885857775640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 131953475846196) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 140753058660456) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 945853788350218387) (lf 1080958479508570156) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1089970077883973778) (lf 1080949679992700956) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12691792317210438565912) (lf 90169080578056) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8658002029) (lf 8707836088069808390212) (lf 8658002029) (lf 8658002029))) (node (node (lf 31337759285257) (lf 17046683683) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 1585337444088922200) (lf 91268994875406) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 9371648634557661675544) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 8264952088618760306734) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404841) (lf 101166210285606) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6346382602072256233604) (lf 1008895936929988632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 6420178592157042720796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007206597) (lf 1080987063388209206) (lf 134705007206597) (lf 134705007206597)) (node (lf 8657969261) (lf 8707836070477622345764) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108525670547) (lf 98966985687092) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 6346436652957855711262) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008925627771322520) (lf 7305658325498614562824) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1153061708849987774) (lf 134154915053656) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 828746454143238280) (lf 9371630615761105649680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516127) (lf 8855247895680004816936) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 9445804900524521013262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 1288081174635470862) (lf 756683907336044560) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 8855446054063609479208) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 8707691946493453205524) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3211639) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 774702703892070424) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 8855392014166615818286) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1605700) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 1144000075715338268) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260774) (lf 8855211860285916020764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 15033172044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1108019665060905138) (lf 9445777892120896274470) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 47830836387863) (lf 117653516156995) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 9371729702649489375262) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241755165) (lf 130851011411976) (lf 6241755165) (lf 6241755165)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3293511) (lf 4630683653) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 9371729694952907980816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 94563100704812) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 130851950936086) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962452104) (lf 8855247886883911794712) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5839167571) (lf 7822320306140008218676) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 1933420) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724123619464) (lf 810740302842593320) (lf 79724123619464) (lf 79724123619464)) (node (lf 925737) (lf 85767007682588) (lf 925737) (lf 925737)) (node (lf 9076798001593970114710) (lf 9372026976508780085344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 9445831945212029468728) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 1080950779504328734) (lf 3825639449) (lf 3825639449)) (node (lf 15101321375) (lf 127552744914956) (lf 15101321375) (lf 15101321375)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3293529) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 116559775957036) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8781623039076013375510) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 9663963152) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315234859) (lf 9371900836136794882072) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 117653516156982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 134156391448686) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 8265096193911231774748) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441764505) (lf 118756383326216) (lf 119311441764505) (lf 119311441764505)) (node (lf 208915800096860) (lf 129755660517446) (lf 208915800096860) (lf 208915800096860))) (node (node (lf 10330573028832560988180) (lf 5756068777307456864272) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 7895981175048344272936) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 118756785979406) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 6641539518842936737816) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 954858784151748654) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 127554489745446) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 774704907278172292) (lf 10201096216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 8264852999531353325596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 1144046255204073526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 9003074047650059616292) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117108525703317) (lf 12080930868) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859493557) (lf 8264898036627138740254) (lf 134702859493557) (lf 134702859493557)) (node (lf 1827037) (lf 9002758780282980319240) (lf 1827037) (lf 1827037)) (node (lf 8658083937) (lf 130857453863016) (lf 8658083937) (lf 8658083937))) (node (node (lf 972878684850667656) (lf 7822122127965194256400) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8523341879) (lf 1008898681950617640) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 91269397528596) (lf 1876163) (lf 1876163)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 156136825397260) (lf 6641539514444890226704) (lf 156136825397260) (lf 156136825397260)) (node (lf 17114325167) (lf 963862685006004264) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 118757188632596) (lf 1892515) (lf 1892515))) (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 9371657641756916432920) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044945627757707400) (lf 1144009971319881774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110232232) (lf 107764488110136) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 25840603766799) (lf 878297595318222876) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468971) (lf 756690504405811228) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 123158724870216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753663541484) (lf 107763280150566) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670533) (lf 131952334995510) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 774706002426953758) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 107761266884616) (lf 1728715) (lf 1728715)) (node (lf 8657969249) (lf 140753327095916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 122058542669974) (lf 7822194185559232315408) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681079912863791333380) (lf 783720898263105580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 129752305074196) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160359) (lf 6641611576436974796824) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040681671) (lf 117659421818926) (lf 16040681671) (lf 16040681671)) (node (lf 7315693645) (lf 140750642741316) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745222791) (lf 86866519416862) (lf 11745222791) (lf 11745222791)) (node (lf 3154485265) (lf 783712102170083356) (lf 3154485265) (lf 3154485265)) (node (lf 135804250415303) (lf 8855446078252865290324) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 9002902921859335503928) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546408279848181778) (lf 622659) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93696104730989123407855638) (lf 86866519310366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123160135106716) (lf 8707836055084459556872) (lf 123160135106716) (lf 123160135106716)) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 9371756716550672252944) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 1144008871808253996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 91269531746326) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885787659) (lf 878287698908119056) (lf 2885787659) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1008889885857595416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 12080218164) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182190) (lf 127557845188696) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1543675923) (lf 11275624488) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1144000075715231772) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 8559928836122088685576) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 127556503011396) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 8265105202209998159902) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826975) (lf 108861046964236) (lf 1826975) (lf 1826975)) (lf 3277077))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 96218610196615) (lf 6420169582758764707864) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 8855446056262632734764) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1343524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 734172511369134104) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532857727317475340) (lf 8855446045267516456984) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134704470319301) (lf 1080980466318344246) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372026984762366017710) (lf 8560036937906308562980) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 1008901984982138926) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 117658213859356) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622493337) (lf 140746616209416) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093889002892771967038) (lf 8560262136579375169606) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 101715094462601) (lf 6641512492847125954576) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 7379481348182792060968) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652184) (lf 9445480641351349747726) (lf 140752589652184) (lf 140752589652184)) (lf 3490079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 120958896808084) (lf 86871082516496) (lf 120958896808084) (lf 120958896808084)) (node (lf 1056825) (lf 8265096200508301541416) (lf 1056825) (lf 1056825)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766629) (lf 8264898033328603856920) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 954858784151928878) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 127555697705016) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 963856087936163868) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810447) (lf 92369446043676) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254295) (lf 1080980466318344268) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 118758396592166) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 139648916504630) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 108860778528776) (lf 6510321741) (lf 6510321741)) (node (lf 141304358904033) (lf 9003074076237361938520) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 9371720687753653223440) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 8855220876281263800364) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 91269531746326) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 8855220865286147522584) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040648847) (lf 9371954891426951331886) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823917) (lf 129755660517446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9346855575561) (lf 1008895937332641822) (lf 9346855575561) (lf 9346855575561)) (node (lf 925743) (lf 9371729701549977747484) (lf 925743) (lf 925743)) (node (lf 118211661586583) (lf 8855446079352376918102) (lf 118211661586583) (lf 118211661586583)) (node (lf 134705544077493) (lf 130854232637496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118207768879251) (lf 14228414548) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 10603642910) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 9003074032256896827400) (lf 6510338079) (lf 6510338079)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 109960827043856) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 963864884029259820) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 9002893895968383074326) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 783715955024183312) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 7822320290746845429784) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 117659824472116) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194343) (lf 135254426697816) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 954857684640038947) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 9371846795140289593372) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 6124994647185017716744) (lf 53332287332377) (lf 53332287332377)) (node (lf 139654554599638) (lf 135253084520516) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 31337759301641) (lf 16107462768) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416516248) (lf 8855446048566051340318) (lf 12416516248) (lf 12416516248)) (node (lf 1585320401457348696) (lf 134149814779916) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 8264843990133075312664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125765) (lf 139649520484396) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807456308923179341512744) (lf 130852890460196) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743109) (lf 89620398653464) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 9372026936926361485336) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771141) (lf 1080981565829988406) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 8560118002699601379364) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190675) (lf 11678277678) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 9371954881531346681884) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905638552) (lf 8560027915313891016712) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358887615) (lf 127557845188696) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119307280490633) (lf 8264825971336519286800) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 9371729708147047514152) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 118756785979406) (lf 843843) (lf 843843)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 1288063580368977934) (lf 6641584550441164013584) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 614467) (lf 8855401018067335692328) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 91269397528596) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825541129) (lf 6420241640352802766872) (lf 3825541129) (lf 3825541129)) (node (lf 1663115) (lf 1144009971320061998) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 135252279214136) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 774704901438930972) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 14362001484) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8560262118987189125158) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508531) (lf 8264925058224903012382) (lf 65424767508531) (lf 65424767508531)) (node (lf 761941) (lf 118756383326216) (lf 761941) (lf 761941)) (node (lf 141304291786976) (lf 9445840985396633059444) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 8264925050528321617936) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 8264952087519248678956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 118757322850326) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 7379508360984463310872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130856783528078) (lf 1008905279020384308) (lf 130856783528078) (lf 130856783528078)) (node (lf 130307833233580) (lf 140750776959046) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724190736521) (lf 10603749406) (lf 79724190736521) (lf 79724190736521)) (node (lf 368657) (lf 8855247889082935050268) (lf 368657) (lf 368657)) (node (lf 9076798002144061571222) (lf 9372026971011221946454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 9002983986652628320312) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 1008923977362178134) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655849) (lf 954849988058906654) (lf 3825655849) (lf 3825655849)) (node (lf 15101321431) (lf 108861046964236) (lf 15101321431) (lf 15101321431)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1143993478645645328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1144008871808434220) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 129752439291926) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 963849490866397200) (lf 24740957888523) (lf 24740957888523)) (node (lf 1417261) (lf 10201169944) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 139650057355316) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 134156257230956) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 1080958476085649452) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 10469605404) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438467608) (lf 91268592222216) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711438234930479196) (lf 9003074065242245660740) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 48929945329673) (lf 17046986878) (lf 48929945329673) (lf 48929945329673)) (node (lf 172627486720042) (lf 6420241649148895789096) (lf 172627486720042) (lf 172627486720042)) (node (lf 1585337444088905816) (lf 101164599672846) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 2751782949) (lf 6198817661073102192664) (lf 2751782949) (lf 2751782949)) (node (lf 119310502125705) (lf 98967723868206) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 108862791794726) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 702640716170477700) (lf 1008913529116033048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 6641539521041959993372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510330671253) (lf 15033172022) (lf 121510330671253) (lf 121510330671253)) (node (lf 8657969257) (lf 9002983975657512042532) (lf 8657969257) (lf 8657969257))) (node (node (lf 117110136283283) (lf 900818886352986164) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 6420223629252828135454) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 91268592222216) (lf 778333) (lf 778333)) (node (lf 1153061708313116862) (lf 135254426697816) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 972861642219094152) (lf 6198808649475800924176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1040447) (lf 98967321215016) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581)) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 8264898028930557345808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 123156577386536) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 9002839851673342902292) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 8264916047727113371672) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153092) (lf 116559910174766) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742797) (lf 118760409858116) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671480971) (lf 756694358199435294) (lf 10671480971) (lf 10671480971)) (node (lf 1071952929991475342) (lf 94568469331996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038389123694614) (lf 1144037459110920268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 9003074048749571244070) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 123156241842252) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 810734799445983262) (lf 65424633258007) (lf 65424633258007)) (node (lf 761885) (lf 134149546344456) (lf 761885) (lf 761885)) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3342663) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 810727101388193808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12027736550504451858498) (lf 954857684640120876) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 134150485868566) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 3441023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 109963242962996) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541573222) (lf 1949806) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9731948684) (lf 1008898686447255592) (lf 9731948684) (lf 9731948684)) (node (lf 7583637521) (lf 954848888547098652) (lf 7583637521) (lf 7583637521)) (node (lf 1777753) (lf 139653010145376) (lf 1777753) (lf 1777753)) (node (lf 69826975162455) (lf 108864805060676) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963857191877664914) (lf 1144031966183538774) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 31339638497305) (lf 10603823134) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827031) (lf 129751768203276) (lf 1827031) (lf 1827031)) (lf 3244303))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 123154966773776) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9371900847131911159852) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 91270471270436) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 10939924496) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020201997) (lf 8265105198911463276568) (lf 3020201997) (lf 3020201997)) (node (lf 102762974726246480931749908) (lf 123151745384502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718439) (lf 140753863966836) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 1144008871808360492) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 8855392004271011168284) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509769) (lf 127552476479496) (lf 123709622509769) (lf 123709622509769)) (node (lf 208914994790492) (lf 130855172161606) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10330573028832560988168) (lf 5829855753602429288464) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 8264916056523206393896) (lf 1564851) (lf 1564851)) (node (lf 123709958095064) (lf 127552879132686) (lf 123709958095064) (lf 123709958095064)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541159) (lf 711652307632373784) (lf 3825541159) (lf 3825541159)) (node (lf 128106595131529) (lf 963865983540707374) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 129753513033766) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774704907479523460) (lf 1144003925751349272) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763625100) (lf 86871887822876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117540287063797563540) (lf 17046683702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347177) (lf 101166210285606) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 92369580261406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 9445480638052814864392) (lf 1810643) (lf 1810643)) (node (lf 1056895) (lf 134155988795496) (lf 1056895) (lf 1056895))) (node (node (lf 972878684850651272) (lf 85771570872336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228243487) (lf 11274731560) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 101165002326036) (lf 1876131) (lf 1876131)) (lf 3326247))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (node (lf 1279072873654419468) (lf 711647909585862672) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114325151) (lf 1008898681950797864) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 127553281785876) (lf 1990891) (lf 1990891))) (node (node (lf 40133852274697) (lf 3342701) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 6420223625954293252120) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 7822320302841473335342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 108863999754296) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9961448974183116652550) (lf 810737553593761820) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154436111) (lf 7822176177757792567324) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 131954818023496) (lf 1761367) (lf 1761367)) (node (lf 140753663541480) (lf 7969876236634862157862) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117110136348821) (lf 442403) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 7822194193255813709854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122060556353738) (lf 7969876220142187741192) (lf 122060556353738) (lf 122060556353738)) (node (lf 1056881) (lf 134156391448686) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 122058542669966) (lf 8264916043329066860560) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681115941660810297348) (lf 7822203208151649861676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 134150351650836) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 783709901670432792) (lf 128104447402121) (lf 128104447402121)) (node (lf 13624729743) (lf 9371909855430677545006) (lf 13624729743) (lf 13624729743)) (node (lf 7315497005) (lf 1622086) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745353871) (lf 954849988058832926) (lf 11745353871) (lf 11745353871)) (node (lf 385065) (lf 7895990175650529263644) (lf 385065) (lf 385065)) (node (lf 119311441649815) (lf 123159530176596) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 118759604551736) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 1597516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 954849988058726430) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826911) (lf 8707908112678497615880) (lf 1826911) (lf 1826911)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 900799095143579664) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430052551) (lf 8855337969871575646252) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 101165136543766) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 734173610343907344) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 1080947480969265176) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 116560312827956) (lf 16309182611) (lf 16309182611)) (node (lf 16175194347) (lf 129756868477016) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422740499) (lf 1144006675268616232) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 900805692481929244) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 81372987424776) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310323415) (lf 129755526299716) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416614568) (lf 8855401012569777553438) (lf 12416614568) (lf 12416614568)) (node (lf 17114587295) (lf 118756651761676) (lf 17114587295) (lf 17114587295)) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 6641530511643681980440) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 123156845821996) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 118758262374436) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743115) (lf 734173610880778264) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 123155503644696) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 14227767350) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 8781397866791225835556) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 1080959579020197934) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 9371909845535072895004) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307448473) (lf 6125057697579801018376) (lf 119311307448473) (lf 119311307448473)) (node (lf 14093884494345342271550) (lf 8707836089169320017990) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119307280507017) (lf 684626311821590544) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058205) (lf 8264925063722461151272) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 101164599672846) (lf 843877) (lf 843877)) (lf 3522847)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 120958896808076) (lf 9371657637358869921808) (lf 120958896808076) (lf 120958896808076)) (node (lf 175930450886712) (lf 116559507521576) (lf 175930450886712) (lf 175930450886712)) (node (lf 1990819) (lf 140747421515796) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869319544422404) (lf 3260783) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 8855193843688383250456) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996939) (lf 963865983540887598) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 129754720993336) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 1008895937198424092) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 9371702679952213475356) (lf 61026049777679) (lf 61026049777679)) (node (lf 47834326425623) (lf 14227767372) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 129753513033766) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957885309074) (lf 139646432993334) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 783713200205316126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794717) (lf 7969885227341442498568) (lf 794717) (lf 794717)) (node (lf 17249059056) (lf 9445840970003470270552) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 783705503623921680) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 95669054717996) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 101165136543766) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 95667712540696) (lf 128105521160329) (lf 128105521160329)) (node (lf 130856783528134) (lf 131953073193006) (lf 130856783528134) (lf 130856783528134)) (node (lf 131957302051044) (lf 130855172161606) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140973581) (lf 1008913529518686238) (lf 1140973581) (lf 1140973581)) (node (lf 7583686673) (lf 7379508363183486566428) (lf 7583686673) (lf 7583686673)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615636) (lf 134152767569976) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 87421443301511) (lf 14227767363) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 1144001175226859550) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 9445840926023005159432) (lf 8523604055) (lf 8523604055)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 9371846788543219826704) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 1008900880974053420) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 108861718052886) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 89619861782544) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 109961363914776) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610181) (lf 123157382692916) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 140751984918616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 954857689941966892) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 954848888547278876) (lf 16308936883) (lf 16308936883)) (node (lf 48933972287513) (lf 7305586267904576503816) (lf 48933972287513) (lf 48933972287513)) (node (lf 135805928259798) (lf 140750642741316) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 16107044931) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716906541208) (lf 123155906297886) (lf 101716906541208) (lf 101716906541208)) (node (lf 12987084341976450695256) (lf 140746884644876) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 1035920284480454790) (lf 8855139800492854706200) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 7379508373079091216430) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 134151425392676) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95118293082253) (lf 954852741401444376) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 139648178307096) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 14362001462) (lf 119311307415701) (lf 119311307415701)) (node (lf 8657969263) (lf 9002839860469435924516) (lf 8657969263) (lf 8657969263))) (node (node (lf 117108257235091) (lf 11677491246) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 131951865233436) (lf 101716973740181) (lf 101716973740181)) (node (lf 977398781112287384) (lf 9002749773083725561864) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153061708850118878) (lf 129756868477016) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 119309428007061) (lf 8855121781696298680336) (lf 119309428007061) (lf 119309428007061)) (node (lf 516151) (lf 7822230227550390878248) (lf 516151) (lf 516151)) (node (lf 876611) (lf 127552879132686) (lf 876611) (lf 876611)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1288081172555022350) (lf 756683905859649552) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 680003) (lf 117659019165736) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 8707610881700160389140) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046897705) (lf 6641602569237720039448) (lf 7046897705) (lf 7046897705)) (node (lf 15772246155) (lf 7896161322331974303790) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 140749837434936) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 10469531676) (lf 10671497359) (lf 10671497359)) (node (lf 131404458745999) (lf 774704902915325980) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151174) (lf 1144031961552699468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 8781623047872106397734) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 116559171977292) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 8855220868584682405918) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 127552476479496) (lf 6241820701) (lf 6241820701)) (lf 17248944352))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 8855220860888101011472) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 8855247897879028072492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 127553416003606) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 810731500911099928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130856783495310) (lf 12080037940) (lf 130856783495310) (lf 130856783495310)) (node (lf 131957302001836) (lf 1769560) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 79724123619464) (lf 1144003926154002462) (lf 79724123619464) (lf 79724123619464)) (node (lf 925741) (lf 98966515908636) (lf 925741) (lf 925741)) (node (lf 9076770979996205891734) (lf 139652339056726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705476960436) (lf 9003056044246666379320) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118208171532423) (lf 1080981565829988419) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 963857187447865374) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 1146892) (lf 1843423) (lf 1843423)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 116557896908816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 7896161321232462676012) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 134150485868566) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 1008895936393117712) (lf 42333143932939) (lf 42333143932939)) (node (lf 3020251173) (lf 8855392002071987912728) (lf 3020251173) (lf 3020251173)) (node (lf 102762974726248130400632900) (lf 963880277192015926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 135255768875116) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465171) (lf 11543085091) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 1144000075715411996) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509781) (lf 101164197019656) (lf 123709622509781) (lf 123709622509781)) (node (lf 208915800162412) (lf 118760544075846) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 48932092846101) (lf 17046683715) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 6641602578033813061672) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 108861181181966) (lf 141302345490649) (lf 141302345490649)) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 6346391613663047041048) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 9371756733043346669614) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1359910) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774698310208405636) (lf 1080953530968047640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 711654508132024348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007206549) (lf 1144037459110920246) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107241) (lf 9445705833427346587684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321931657349) (lf 954862087988478004) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 756691602441043998) (lf 103916265447589) (lf 103916265447589)) (node (lf 778323) (lf 7969741112153366380552) (lf 778323) (lf 778323)) (node (lf 1148553160883421374) (lf 140751984918616) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 972878684850667668) (lf 6641530507245635469328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228309039) (lf 9371756729744811786280) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 82473304375316) (lf 1925349) (lf 1925349)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 92368640737296) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 9371954888128416448552) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 107762072190996) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3277175) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 8855211858086892765208) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052438445024641036) (lf 9371900848231422787630) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194637) (lf 127556503011396) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 774708756708950046) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 9371720694350722990108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 16107044940) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679253) (lf 9445804913718660546598) (lf 7852679253) (lf 7852679253))) (node (node (lf 47830836371475) (lf 123158389325900) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 8855247890182446678046) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 135249057988616) (lf 15101305045) (lf 15101305045)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 3375433) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 810727102864588816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 963864884029079596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 135249997512726) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454317793767399556) (lf 3506559) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154485291) (lf 9371756720948718764056) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 954862082686812212) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 1998964) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731948680) (lf 1008913530189774888) (lf 9731948680) (lf 9731948680)) (node (lf 925713) (lf 963856087936057372) (lf 925713) (lf 925713)) (node (lf 53332287348821) (lf 139654083887216) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 7969885260326791331908) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963853893275631750) (lf 1080987066810892384) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825541145) (lf 1144001175227039774) (lf 3825541145) (lf 3825541145)) (node (lf 17114587351) (lf 7969732107153134878732) (lf 17114587351) (lf 17114587351)) (lf 3326223))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1543626759) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 131951059927056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 8855401020266358947884) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 101166076067876) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932933) (lf 9664225296) (lf 42333143932933) (lf 42333143932933)) (node (lf 7315234853) (lf 8855401009271242670104) (lf 7315234853) (lf 7315234853)) (node (lf 119311307530437) (lf 622646) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773452463) (lf 6789149506826970382372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 95668450803758) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 116558702215196) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622509721) (lf 129751499767816) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 134153707094086) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560971784) (lf 6198790635077291409424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 8855211866882985787432) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 130851414065166) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 8264852997332330070040) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906121) (lf 1008901980485500974) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461608) (lf 130853024677926) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 9371657643955939688476) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 13422395464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837160) (lf 7969822193439333613606) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235077) (lf 109955995164726) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810635) (lf 101164197019656) (lf 1810635) (lf 1810635)) (node (lf 70927023743073) (lf 135255500439656) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 1144006672784998440) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 107762072190996) (lf 1925351) (lf 1925351)) (lf 3326251))))) (node (node (node (node (node (lf 286739) (lf 3195187) (lf 286739) (lf 286739)) (node (lf 103364630315148) (lf 711647911062257680) (lf 103364630315148) (lf 103364630315148)) (node (lf 139650795946142) (lf 11274911784) (lf 139650795946142) (lf 139650795946142)) (node (lf 1925315) (lf 129752305074196) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541157) (lf 6641584554839210524696) (lf 3825541157) (lf 3825541157)) (node (lf 1044953874296258696) (lf 8855337970971087274030) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 1507384) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 954852741669879836) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449468967) (lf 8264898035527627112476) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254343) (lf 139651399532616) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663525096) (lf 108862791794726) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136283269) (lf 1335350) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 8560172030501967134728) (lf 1810525) (lf 1810525)) (node (lf 1056865) (lf 135256305746036) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 999903581552427150) (lf 8855211853688846254096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115943859833552900) (lf 7895990184446622285868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 135249863294996) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 7895990173451506008088) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040681615) (lf 8855446057362144362542) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 118760544075846) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 963857187447529502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583686697) (lf 8264925057125391384604) (lf 7583686697) (lf 7583686697)) (node (lf 135804250415255) (lf 131955623329876) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 127555697705016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279848181766) (lf 139648916504652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407757334) (lf 1008893184392478750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510338135) (lf 9003056017858387312648) (lf 6510338135) (lf 6510338135)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 79169937915920) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 109962706092076) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 7969822184643240591382) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 756694357259911184) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 10200989720) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 8265105214304626065460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 130856380121176) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 7717953587) (lf 7822320292945868685340) (lf 7717953587) (lf 7717953587)) (node (lf 48934106505241) (lf 81372987424776) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144050111280365782) (lf 130855037943876) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 31337759301653) (lf 1144037461594194016) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416614552) (lf 117658348077086) (lf 12416614552) (lf 12416614552)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 783718705347707014) (lf 702645108377616408) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57730333745161) (lf 9371954890327439704108) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 127554355527716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049483) (lf 810737553325326360) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 9371954879332323426328) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007239381) (lf 1144030862041055286) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946281) (lf 9002758795676143108132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840614172431630340) (lf 1080959575597277230) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530148) (lf 8855446047466539712540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622395033) (lf 6789140484234552836104) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358953199) (lf 9445705852119044259910) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 119309428007063) (lf 7379382255796850196496) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684992669) (lf 8855220874082240544808) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 107761669537806) (lf 827459) (lf 827459)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 1138821) (lf 1138821)) (node (lf 990895282651824268) (lf 6346436645261274316816) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 565315) (lf 9371900844932887904296) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8707601874500905631764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 92369177608216) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328511995280900106) (lf 1008901980485681198) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726091) (lf 130854232637496) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 1008913529384468508) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 6420241642551826022428) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003799) (lf 1144030862041055308) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 130853024677926) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230218758660702340) (lf 954873077803057219) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 783713201681711134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 8560181037701221892104) (lf 6510321693) (lf 6510321693)) (node (lf 17249059040) (lf 9445840978799563292776) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 7379481334988652527632) (lf 417827) (lf 417827)) (node (lf 1026937276696404162) (lf 810742496027377708) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 108861718052886) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (node (lf 828755251310133384) (lf 9371729699350954491928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122059348295822) (lf 139649654702126) (lf 122059348295822) (lf 122059348295822)) (node (lf 1080994218402152620) (lf 134153707094086) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140973577) (lf 1080953531370700830) (lf 1140973577) (lf 1140973577)) (node (lf 368681) (lf 810733699934355484) (lf 368681) (lf 368681)) (node (lf 9076798002144061571270) (lf 9371954913417183887446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706416615604) (lf 140749837434936) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 7896107270340352737310) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 90169349013516) (lf 6376054815) (lf 6376054815)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 954842291477512208) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 1080958476085723180) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 118757322850326) (lf 16040927463) (lf 16040927463))) (node (node (lf 909820592747806859) (lf 79169938022416) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 15771984011) (lf 9371846792941266337816) (lf 15771984011) (lf 15771984011)) (node (lf 48933972254741) (lf 9371954894725486215220) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114734831) (lf 134155988795496) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161436819) (lf 1008900885470511148) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 1008892084881031196) (lf 16308920467) (lf 16308920467)) (node (lf 53332287234073) (lf 82472499068936) (lf 53332287234073) (lf 53332287234073)) (node (lf 139654554501334) (lf 8560262135479863541828) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 48932092846103) (lf 16107724912) (lf 48932092846103) (lf 48932092846103)) (node (lf 516147) (lf 131951999451166) (lf 516147) (lf 516147)) (node (lf 1585337444088922204) (lf 8707836057283482812428) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583015338118) (lf 85772107743256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 7822230230848925761582) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 140748495257636) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049477) (lf 963853888912908312) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884109) (lf 6346391615862070296604) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 1144031961552699446) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194665) (lf 8560262117887677497380) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626131) (lf 1144009971319988270) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 139648446742556) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008925627905540248) (lf 6789149491433807593480) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153061708850118846) (lf 130856380121176) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 119309428007049) (lf 83572547584016) (lf 119309428007049) (lf 119309428007049)) (node (lf 516143) (lf 8264952085320225423400) (lf 516143) (lf 516143)) (node (lf 942147) (lf 130851414065166) (lf 942147) (lf 942147)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 1288081174635470870) (lf 7379454313390888255504) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 9371909852132142661672) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 101165002326036) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3162487) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046766601) (lf 774702702415675416) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710733) (lf 8265096203806836424750) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071986469458493610) (lf 108864805060676) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11745239183) (lf 1144003926019784732) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 7895981168451274506268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 1080987063388209228) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 9003056034351061729318) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650343447) (lf 116553870311491) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 761933) (lf 129751499767816) (lf 761933) (lf 761933)) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 98967589650476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 129752439291926) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 8264952076524132401176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071978770662473870) (lf 1144013269854765108) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 1900648) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 774711505823563816) (lf 79724123619464) (lf 79724123619464)) (node (lf 335889) (lf 9371756723147742019612) (lf 335889) (lf 335889)) (node (lf 9076798002144061472918) (lf 131956428636256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 9003083065844430651448) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 14362632278) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639465) (lf 1008893184392658974) (lf 3825639465) (lf 3825639465)) (node (lf 17114603743) (lf 118756651761676) (lf 17114603743) (lf 17114603743)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 9371900831738748370960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 8855392013067104190508) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 8707836062781040951318) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 1080953530431176720) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020251149) (lf 116558433779736) (lf 3020251149) (lf 3020251149)) (node (lf 102762089264516544363790356) (lf 13422362678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485231) (lf 140753327095916) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 11544059948) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 7896161312436369653788) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441764553) (lf 1114120) (lf 119311441764553) (lf 119311441764553)) (node (lf 208915800162396) (lf 127556637229126) (lf 208915800162396) (lf 208915800162396))) (node (node (lf 48932092846089) (lf 17047249022) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 774711499985092648) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 1163278) (lf 141302345474265) (lf 141302345474265)) (lf 3473693))) (node (node (node (lf 13355901063) (lf 3228003) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 6420178589958019465240) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 900815587817996334) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 118758396592166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774704907479523466) (lf 10939990040) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 7822131141761518780444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 16107044918) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 9003056033251550101540) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339658901) (lf 12080021539) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 7895963155152276619294) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154291384394) (lf 8560036922513145774088) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 2105473) (lf 129757942218856) (lf 2105473) (lf 2105473))) (node (node (lf 7969822186296669536392) (lf 702640711807500304) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309023) (lf 963862685005824040) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885)) (lf 3260711)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 104464276177038) (lf 6420241635954756255760) (lf 104464276177038) (lf 104464276177038)) (node (lf 46734412161093) (lf 131952670539816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 108861583835156) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3342711) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 94568200896536) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153036) (lf 8265105211006091182126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194605) (lf 129755526299716) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911367) (lf 89620801306654) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 783712100693688348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 17046683724) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852679221) (lf 107764488110136) (lf 7852679221) (lf 7852679221))) (node (node (lf 47830836371463) (lf 131952334995532) (lf 47830836371463) (lf 47830836371463)) (node (lf 93694038668630720082395158) (lf 98966650126366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 140746616209416) (lf 15101304989) (lf 15101304989)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 7822230214356251344912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 1080958476085542956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 140747555733526) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 3020251147) (lf 954846689523843096) (lf 3020251147) (lf 3020251147)) (node (lf 14295916691) (lf 1008905279020564532) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541573166) (lf 2015350) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9731932296) (lf 1080956280485314600) (lf 9731932296) (lf 9731932296)) (node (lf 11216124825265393434640) (lf 1008892084880850972) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 48934106603593) (lf 76974940848136) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390102) (lf 8560181070686570725444) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963857191877664902) (lf 1080987068958376032) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511025036863824265240) (lf 8855392005370522796062) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967038111) (lf 101164465455116) (lf 14967038111) (lf 14967038111)) (lf 3178773))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 139647641436176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 117659287601196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 13087408144) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234829) (lf 117657945423896) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771155) (lf 139646433067062) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040911023) (lf 7305658340891777351716) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 107214061092910) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 9371900838335818137628) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441666201) (lf 130851011411976) (lf 119311441666201) (lf 119311441666201)) (node (lf 70927023792239) (lf 135253218738246) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 84122774184073) (lf 6346364587667236257808) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 94569274638376) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 91268994875406) (lf 140752589668572) (lf 140752589668572)) (lf 3408159))) (node (node (node (lf 40133852209159) (lf 3309929) (lf 40133852209159) (lf 40133852209159)) (node (lf 7046766631) (lf 8855148807692109463576) (lf 7046766631) (lf 7046766631)) (node (lf 1044953874296258756) (lf 1080959575597170734) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8855486620552901755048) (lf 134151559610406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 17043571204107) (lf 878294296783290396) (lf 17043571204107) (lf 17043571204107)) (node (lf 3154468903) (lf 6346436651858344083484) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 116561655005256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011731837160) (lf 8560118003799113007142) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136316053) (lf 123156241842230) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 6641602572536254922782) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 8560117987306438590472) (lf 1827027) (lf 1827027)) (node (lf 8658083953) (lf 130857722298476) (lf 8658083953) (lf 8658083953))) (node (node (lf 156132597465100) (lf 6346391609265000529936) (lf 156132597465100) (lf 156132597465100)) (node (lf 8523341855) (lf 8265042157312772997160) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 108861583835156) (lf 1990887) (lf 1990887)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p38935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f2415d07d1055445637486baa22708ac325839d04c14446115864d04c140fe32a903ea21f15dc42e88ab10d6172a843c22b03960e54843808ea21b0c1412f510b880a171411147f990ce1fe284ec6570ece427430286e2a2130c1c12f51078c0a1cb2838c40f0c3e13342124537883211bc83845358a6a15fc29b5105897614ca881c70d0c66183a880c4cf084943fe2b884450ad543f631984eb20e53ed620b8fb4a1f721fc04687b590ce1ed287cc1e500d202e287bc65d00da114287ac03d02661d3a879c6270d014176114905ca1e31cb41a686b4a1df06f40dd8011022a02d23ddc89b0f7543b630585ff21d7149422850e9802200340db41b9801a06e2873c22b0286071c1ca82610fef06943fb90e5911e1f1a1c7c2ad08fa02ea1c5c38f07ae0e2a871c5a907fe1d84870cfa5042d437e2dd84450a5d43762ce85b30bb53ff603c8ffca1b706bc2df8532a1b305e42d084fca1af16d42ef50d58b821b3c3b650038806400a869c1bf1bf6074c74441bf83a2075c70141bb837e005c0dd50d1876e4322867d0cf21a2399c1468e8aa1a30a4414c8e5ca19f356c6aa828f1aa1433676d8e6f06ca3832865c231008e0942864c3bd1575431e8638e031d12071c71950c7a18e37ec0e78df2a18f07540e48e2c8e6b1c945ae47318b3a15842ed46b58e6a17dc39846b18d6a17d435850c5915e1ffe44987fea18712d425680cd024d430631b8256a17f13942c250bd818a03c285dc70d0e5d42e638686330e5d42de1ea90b58b720892859c11b0049052e0a590b1871a0f1a137c40104dd29e653c83ad14f542be0a381b89103206c44050ad830a0e22855c0c5024d42a62dd85848e9f031407a474b8e9617fc3a74fd39fa6161284dc1712135429e119865f04dd428e2bc90a2a14b16d42ed90a38afa12b22f1c4170b3a10da2f0c5e30af21782850c3a3213f22ec408c8a11021427632b87670e91426e2d0820aa1331b3c3c7509785e60bec16380f2a00b100480250958b72176a849c0c501e512f625e8718a0ef08d41638024887f192402d843f20ee023a83cc05b20f142461cb82609067044409e47998f3220cc21f508f8032183a846c64d087f104421f508b8822019422048958fda223c44a50898466196c307508784c242167d887ae8a3f053428f84c6a10716d4257508180ce416283fc2310c1d1fa63f4907d914a1ec2402c89b100941ee335825f10f73ec443d48019146200283cc411087e022c83bc83311461eba83ac8ad108f22844235073882e11e4838c043086941be30787130b0941b62e38794a0d7193c33e48a984523fdc12047a791521e9c43585cca0d316343a94423881e108a21dc4110875419e4518832a0cb419473c82731ccd4196145827f1cb508f6114823ca0c701a405a50618b6a176a82fc70f0b0941761af8617006e08fa82dc61508c219b282cc2c50196049a82bcdb5025a375a82ac1470315414e0d785bf044d03ee2e284050ee503de07b800f01f541461fb8197042d413e3528758a09b21b44378822a09716242a485c88f5314643d487e083271e143bd8d38831b17342688200817b06340088192817702f400680ba8f3b0134218479b80161e743cd50498b9e411e3b19045916a21a23e6c8a10f99410e2018774a08318a4217503f84660a8c136503d8a46114281dc4e309e2161281cc65504d90c3e065830f024d40de313867ca06b19743f85033809a063a818cf9f16a6036c58d502f80b63a92816c4170462013c012502b8c5e10ba814c62f086d1f0645287c0910f228c44350278c6e013c219482f90ce20ba42ac85510af22943f447f18e1a1d323d2c7a50fe1214644788568fbb21443ee47ad8fca173c3d68870a04b00740e05013a0261f72811c6b706394086137865b0cbe1dd280fc65f04d94076119826ea037051c0db50198b3e1f6280bc125063940561f38f9ca02722dc4345011830605c4012500f82da05f4012500d824a402e162831c9f3b16847ce50098e8a183a803cff90b9d40162e181250449400e2e086e10ee520b6119866104dd1ee6416889b0f711f0e44787c2a0031c343964fff914a20aa7fec66104d93fee3e9886a9ff33eac4354851916e229a427c86f10a11ea63d4884e9fef20bc43387ee9feb202c45087d49fe706bc0fc4ff1858a3f5a7f7c82b114a21f27f6c80b114222b27f5c2c506313fa6328867a9fcf189c39785ff0cf51a162f987488d071a0c2f986849fcb1eac4584fe381a21a647ee4fe18cae1d227efc235046e0f827eec2c505ed3eee1f68fba9fb73f142064fd9903e1f4e45587d29faf090c1f182f09fab047c1124fd3829a088a7e8c41b083a16127e7c4b90a313f361b58fc89f97054c38d84fc9f930b141f183e09f8f166c1004fc59f56207a7e1c3e51f8305dc1054fbf841a08241f2818e9f7b0fbc1f68c769f770d0c1d14fb98b361d5a7dbc17f03f53ed631984349f671f9c7d8c8a30fe520963d6882490e71e6443985f09f5f051c0124fad897613f27d5c8ab11513ea640e8fa7916e1f727d2c8bd0fc721bc3f148b5916e22d27d1c0d105ed3e861f182f28fb30f9c10647ab8f561f627cfcf9f18a203645144f9f81ae037c5284f9d82f2082a7cdc6050bfa088c0d7874c9f33163c1004f978b560fc410b45d3816207ea2e8c5d30ae617427cac4910959) (ReplayFast.packedGroup 6 0x479615680b8a3c7133c21247bb8c9e1eea8f0c04105e9477e311823d1fee10928eec63704a9476e1ee82f6a3b318dc1294251808209428ebc5bb0a5d475642b823ea3a71f0c3f6480f901e0e8a8e8c64d00ca0c1c81051cf94b2296c29e8a5486270c4c857c65b203940d60a39035215d473618988b6a39704940dd51c9898a1c540a850e789d2439a8e3c2e90d2203828e2c5cd0ffa21aa8e1c54514b14706166860ea37f15fc2c184b2a37b054401247b98bfa1ab2070c0c705a100d630d80c1006a0b7c07087b9084546ee2ce9060a373189433e51b7a2ce44fa8dac7d31f3146ce2ce84faa3631c4c3a651af8b8a08928d6c0b9235700f409d4cd582e605425d7c61f08492e865d08baf032e33525d0c19b03322e82220c19b088146a6182825ea34f0a9405c479f8f3e04128d2c6d30961468e2c085dea3431944340519f8966467606480f2a3370d2c0a847bb8df219ea14ac2951dd609fc76e479f8f761e7a8ccc5810bb5465e3f285769f6b16e411044f789ee3ed28cac04300da11448c9c5f30865464668081a119ad463e0368898a31b010c8bf518b8b8a089a8c4c5c30441461e31286f50cfd461603481bca30700440de5181a2ca185401c887d1ffe10928bfc629086545f62da856ea2df124c25951658c2a19aa846c65908a14086810908ca21b18bc21951038afe160c25750ef89260092843c0e3004941ee2cf8208a04320ec3fd825e9fab1be43414295852a09ec7714fbba0c216d48b848b78cb609aa455c59d21ad22962e184050449228e3e1800a9143189433d489d8cc2114244cc65308a1224e83085b522c9052e0a3814a831b163c0c646c3882e1b0a447c65f0e9121e6237916e861b017c186487780de43ba437c281210d21b6320907a8fef01943fb486784664082432c3971131218e02c910c90c3105c881423b845208ea120c229048108e61148238847f08a411f4427881e109a42fc3ad1f750976115825c88831044220425f8456097a413c4011fa9110e20884428fcb209c3f247db904e1f6a403c86f100d2126437886c908721bc424481b90de210a3e7c86f0f9d0b0e40d82c28f7b206c3de47b790361eda247c867091d1e8e43387a290b3219c42c483990ce20e2420c8931081202e450880a8ffb22ac3fe47a191561e8240bc8b7102d203645b880c90bb223c44e4349914a0d223cbc8a30f2d17c643c85f090b721dc2f8457790ca15da41fc85f0aed20664308576902f216c2bb480790c615da3fec85d0aed123e41f848e87a720641e947a1902e0f4a1a4c80706910b0e3fe82c280171e84005479f8f3e002a3cbc79700151e8e3d1800aa2f7181435751798b3e42528bbc55521b943b603b90ec871f07bc1c7511180ca444287bc41921ed09be119826ea18308c4860451f883a147a846c06521194176147905c8f3b105c3ce502b882e40aa814c4172051410620b9040861f01c418742d1846a0b42135c23304d509a6119826884af08c412b425584620952129c23104a5099e11982668863105c2184437882e10da228c41908a10d4611b8350898f1074263425184620942219c417086510be20b842ea2eb01d480f514f8b82453a824c65d209140fe03a903e905b01e44165027882e409a8b9c1a9004940d608380249fdf11847f743738a5a40d217dc37307c10bd617a83d905f545c62be84b2a2df010c20c8633086545b63698700a2d7054c0fa507b84fe41ea8b4c4730832148c87b50b187b60f5485851678af245962be84aea2b718bc898426d80d608cc32d826c8ff7206c3fd51378ece1d2a893c57b226d440632b915aa0f708ac18386eb20f5416e3468f949fdf00e482d8fef22011f263a091270f91458e2c18538a2c308cc32f8268a03f08cc80f5101881e1854880515f8cbe1fc28aec1490b0942fe27990be884b103c2124261845609828adc7670e8d456603a90a6a2af18b480051558056074c0465153823a0092884c22b22114546064858491031edc440866aa29f1b84821514d905602328a3c1e9228d44e68428088a1d701dc87550e789c21612254c4a90b09412620c80770a5a114244dc06121cd1b0e0268432861b08ac323830d0d1209848a186c291330a0402c864b227121d62d49048896b152456b40078c861a243a08899113e229440d88750f9217c400381a4896312c42c084b49117226c445514b8fe60cfa3fbc39d0a261fdc88851458c9a01941158307228945260f59147807e02e28a2c68904be1af48a1c7fb1036224240ac78b0b6e177a3e3c8b7102a0f4a3d9c7c7111e1eca8a0c3e307194436115827d221944fe2da85d8a27b13242b6443d882210f289dc1eb007e02d27fec2331ff944e6048870b0e82449c3fd503983be02e2281c233207113fe27f857b0a0544de2bc852ea0d7189c37c906a886b105c21a51358b420822400c5830b0214ba3f9c8010fe544ce32a82a5223f11ec88f5131882e0124219436d86ee0db41f0409184560242897c6890d4d44b61bf80bca2571c543a4475f8ebe1aea894c143034943ae329841908e243aa3fcc7f9107140f620c865108e240f2893c81b113d449645288750be1448e119826c912f228c44b51218ca611b488fc6290d01424611580590123192c848408f811e0004048511d81a204fa88dd1070d59446608b813ca22f1f4c3ef507d8956)) (q (ReplayFast.packedGroup 6 0x401c3ac511f808e447a940d281203d474e0ef80b2a23f18c41768252a10b194488f4a3d905645521cac62106ca474a12ec27d060a072c1ca922d210a0972510ca2101be28f29b7cfb304794db602280f8a6d7194c33e536984ee022a9b3c5b104314d962cd8758a6c73ea420651f980f247e29b0c77b0eb14d7e7cf89faa3d7200c19f514b860e452c88448a39146059a019c0330c2e47aa9aec41909594d6e34686f50d594d6608b8138a6af0f04157513980b244e488453558caa4d5251aca35144f0c841958a26946b287c19a8a34a6ab0a8c33e53538bfa19ea9a8cfb322114d3e30286b29103016c4404033851600ca9a6c68d21114d2e31e866ca6930a040eb808ca68f17f435953458ef6334a9a1c057038a02229a0c4eb071900d624c80349007215c401533f8b564c4299ec655203944a602b81c522511fce32a826a84bf0c1c3238059067e1fcc12f533b883212da3ccc4530f314ce61f8840ca66f11bc23682b2a66b215c43e8668a667037c101533182fe0f040fb532f8a92292a996c62f0c5a13e2995c7870b1a3f6c3ac5329888a04948d2532790222082349c6930b094c962d080cd0b094c8e0d981b500494c862d4858f0ff94c7e25d855709f54c76165831ca63716fc0d78220a63316fc0d78222a62f163c98493159ff6173a989c5830b0214ca988c219261f404c2e652e58ab24b928b1c5bb22c612da986c4bb0b7611142ab90df0a624c2e39b819521c54c2606b8202a60f3d0c6ca84591ead4c16088844f09614c0e2f985fd26031acc38052ff812a04f297ed20b095d127e2cb849f07a14bee8788384a5f305dc1c552f78af215f495852f5815604fa979c263055d0c7e370831b863e0f7418d52f182f244d295fc3e5257d4bbe08b86d306391e463708790a5db01cc228504f8f4e413a975c78b25d31b4496d52e799760eb466b52e582f213ea971c77721ad4b860d881f8a5bf18ac12b52dd904a15da96dc4030ee54b662cf8fc2a5af054c83d52d581fa3eea969c31302794b463928368a59f05a4966c4c302a14b2e01f80b6a59315ec29952c780e2099a962cffd09614aa695488aca5870ffc2d88762a583124c06752bf82ee081a935c15324d54af62cb8758a577167c830435981fa408a102c35904094ae62cf90d6a47f167491f52b7a09212c295ac53b0bc120261b487c710110f4635285970eb50d9e2cb904e85ab0f4416a8366a5671c947f652b18da6045c25952af81560f040fd52ad8b66177a955c5b70ee94aa642384d8a52b124c94a52a78d561aa430752a587e61d82951c7250ead146691b8518a543090c1a58384a4f30f9c076820702d205d404980ab20ee49e294fc6cf0e054a5e0759296a53b0b1408b86e108060c7294dc7770bc14a661218384a52f039401252958216033a949c243055d4a462f085db0b6e1e3240dc6b51e65126e40d849aa13f0e8c84f8760a51b167c946528f8f161782946d01904160114073816900494a2e12c83a09fdb3fb43ab528990221f82943c63308654a16134882d0db612c2941c65b04d14a06038831ca4f70f9c93d527f8da60c6293ec4bf02a1212e3ed884aa4f7167c91a527981da081c17b82f102ea49de3188254a4eb166c34c8758a4e705dc1c4527184860e1a937c4bb0a6149b6226860ea4d71c6c1c4526981da081a2eec5b30aba1772933c55d20c149962ce92638ac64182930c0710049497e17f83a0a4bb21242e45239854e48e2922c4012489496e1ff876124b33e9410c52578e7a34c292ac15904013fb67f68368a4a70e34928c3df05e5493e0c2820aa49b34142a68d268ecb48dc3b24807900e22f226fc4df0b09492e39e8760a49315fc27c524786861f1a1adc35b05c548fe2d9923ea47748ec24e5245822642d2921c563248316742ee523f8aaa177233fc64f0cfd48f632a8268a47721043eb5239808202e291bc84f1179206e40d88b0893f22bc420849ea46b03b410652338fa61f2a720c2f105921ab26b8c62d0e5e181435644ef89de1ad26a6c59f0419352e7208d4d00ca018c6a54d4d9c8235c40308d4c9c83015c02c805b1c8148c6315922f8082094a8c7c475231d48b602a812f01113ebe0378faea457193412f431380e20c4a914c5bf0445489e01781d7229b45348385225808e04fa5d7c4d3175d473603891cca44701dc22281bca44300ac23191e2a43f011c129520d8c6e483290ec2890c420d9404487e9047d480e0259202a4370a7c12a5219809618d41c18254a42f012421840338c2e00ca90ac637009e10da909c81f0819220631f845f005a185c44052118c2e18ec37591eb0065483e14d8ffca41b013c21a48819102022a905c5210a3a16128e9d1d3047d48260eb808ea40f0b941f0520589da1e7227bc04d09ed206624f88411031140e14f8502a3f718a48fd44a9894a12a2884c6472211480e154862b06f60952360c36124051afe313867a8bd31afc2f486c08847188c21152038c4208fa8e9d1d302cd480631484770d0147fe32991fd88e21a028fdc46d086547e6330826aa3ef0794831403380660b6c11e50f988fa010415590f8907f211c41f51f58c6a09528f9c5790a653f761f18fdca3e318ac23a86530d0147be0d58150a3db18ac12951eb90ae21f433550a9897642a28f4c57f0bb5479e05680ab18011e9641887a5047d) (q (ReplayFast.packedGroup 6 0x93c17c548b8a823492a44c72d0711521e0b7818100495216a3f8e86a9031cb41c5543187ca05dc9fb92bf044a4c64a40874f008e0e141c5834d286243c2a41c67927c552067f58fc90cbe0d343a6547f99e60ed4572547d8ce61c02a3dc38b23b213fa856c3e521592e4e1f783f1172546be4338071235d51e6194833d194d51de23984aea8eb03449c1547387be0f648e0547195b6068453e546f87be0f641c3411982320092a36c24b01620ae2a35c16b00494cee20d933a9fa7088c7e981bca8d351541ef83d928c92e9e5618ce903322e9aa33c34d0e3151961c383890096094a3e7c7cf1045518e4de89bf0c1d313634f8c4ca8c3165c2cd8b4ea01b100c806545f89221a5aa2ec2c507c63fac18e8fdd05e608cc0628071048609348918fc90c02516e1a58024a8b30f8c7e48fdf069a183a684c5970b263422a0ac71b07192ede69d8ccd282a2edca2454578b0612b2a2ac319288e0c72a29c65d0e9951460248488a88b082ca22820ca3833f7c8e083e0a89f0fc41f68ba6a89b0ca41998c28a897011c85e543b87de50eaa24c33318c9511e0389122a88b011407a5443841a082c022874ea87b0cdc1998bdaa85b0f2c12182b2976f2edca16542b8b2e3462a10c43709112ede35586a90d320eac2e086cf26ba2edc25984b10b06111ca10942b07d60f6c3bb8769081a207c7d587550eb21c6c2cb87191336183aa10c3e31fbe4a9c1a683e105d2415a5dbd43d285603f435586a90d320eac3bb86fb28420fac206881d103e3e9c7d58bb70eb1508636785c126ba0f8c3ba8fdf2842090c9d7943f013a510603882b2a87f41648558fd6a84350847f58123203d50ae3678705200650aaa1ec6cf0b824d7420293870eea1bec112877707c61a647ef811b024204941f183ab04464564a1083c104860acc054802502961c6c3aa88b3104a1034194943b87da31f2a1cc403201550de1a683e0a86b05fc1c654338bee50c62f9874ca85f4fa41c64bb78ae6165c10c8bb6a85b3f343678701285719e4a10535d88364d72a14c24f05e9509e9b190509f9b0f8c20182c51f9a0bcaa12c049086d508e00e81bca8430cdc1948be4a83f17043b6541d80ce0e9aa0dc69d1dad50660358266a82b5054a07869907560cf467883ed081a207c7d587590b2e345aa0ad4112829505e06582d0a82b0cf41998c62a8270dac1f0541187c60ca419e9407194e090c9ee540f8f0a34daa06c5c5080a1dd2a05c185041d502636e860ea80f0cdc19e8c18a78b16849e2540587da3f6aa01c8250819500636886790e014ffe2d78218a7fb0fc410c53fb84864e141c253f9832a07d29fbc3e5249d4fd60d085af042d4fce1f18243270a0e329f8c69d25794c262cd930898cf0cdc1948333183a32ac633824327df0b147d053eda3b2094c0208488a7d7092c30753e987be0be29f3c6a51b751b1636286cb0c1d4f961f2820aa7c702c48c553e18b7612ca9efc3e3049e4f7616282f2a7b71b1c366860ea4f34ea493c521d806e487289cc27d2271097602c825ca69301649a4486f80b221ba9ecc633085d4e362d3938ca6ef18849bb4a278652289a972c4bb25c94d0e08792fea4e700ac9a1525b8b62496a938c3e524e548461f19270a3c70a2c9084881852222028efc03b23bd46a601c91e280bf017c8d44349845e0d22161c22d0585123e209848ea77b16c49de524b87f2492a211c03b084548ae032922aa547164c9514baf80722eba91ac3e72469493e2d0924ea2bf149c8af521b8c56486a9ebc6e90c8a0c2434486bca7ab170c9da42578c62095a8ecc04f23b148c61559230a7a711ec8c6489d80f22272860c04f21814f461ff8fa7116a16c49e7d3bd042e1cdc0ca8532a79b100c36e82651fd54f2e2c585cea667166499953c98b3210347ec9332a78f409c8ad82f0a78b082c10680c520214f0e0c1820ea78316c44538fa7116a08649dfc30925854ef61ff8760a4d7166c3e98fab040249ac7dc53bb8b26056c100524b8b5a492a9dcc5b11f4e22d49dbc21707321d829bfc59926fd4ed62008125044d4ece32e852908a14ec63c085a90b994a361f3928ca75f4e9c307834d1f914eb616284030da23f249d5c34b24c14ea607692bea74f09943668feaa74b05dc1e0838b070a1c441a5860f0d9a49829d1c5c1080a04543ba92b7074d4e863ca9002a73f065c7cb539d8b4e163c2e647a98f52085a9cdc3dd27330f541795397896615f42ec539587ca3e72451c0c10062228a9c9c5af0332085a9c8c0fd04314e3e2e18115044941162e690450ec14e3629e8fcea71717142028770a71341342e753878d9e03ea9c2c3df07ae090c179526186320c740629260a4a30f8c9288386a707166c101538180e2429a9bed37d09654dfe06c8202a6fb42ac03984ac8edf100c368876ea317090c15c43a7880a462a12bc04705da095a1d2c3a7079e0e92137c26f0445378631882eb04a5350e034814703be06f26a0cd41052e09f46f04d419a8209fc6a1537b8332066c5d5537986522fa288dc62d22354dde1b2823ea6eb01bc0e0537380de049a436c61508c221b23d2c62300761e929b8c0b5016e07bc158502180ca40823d2cbaf06ca1e92847c03b0c4608f200dc01b211d40863269020a6b718949ad49f5a6e2278c0ad89f4a6e3058c0ae89d890c7193443150078f06) (ReplayFast.packedGroup 6 0x35ec13f8da8a83b01a4a0e54f991661d6aa7bc2e707c153d607982f0a9e7088c0378224a9e30f8c0c080ef040d53be05994e9007e081a903d207040d53b645394eb916a492aa74c03d0165534e1f194d2a9cf1cb41c354e5a99601a40db54e38ce2183aa70c6510ee9537e82c90ab05ed537622285bb0959536e1c294d987be0bc2a6bc03d01695356396838ca8af16eca2b54d3849e189c1c354d18cbe01c413554b980ce02dca3cc00f024d51862638584a85716bc1ff924b03424382a08d411051a0a0472d54119aa609d46a8540ba8160a0c1408d5aa81739e414c8d5289eb1cb430784f51fa1501e0a981f6a1df170c8598227096606b487753df8b86088ca5c8224a75b00f41784981858a0c5c7f580fd0d6e26049b35361849e4942136c31d04da0c5a9a9c06b22450ea694483a88cdb114c33650af85720ac47d2c06b214d34e603590ae9a1300fc1c54bb782a60e324c0cfa52585030e06193aa904f18949a986ac8eab0b1480b41938d564f7a061c68b058a0f8c69c824305e61a64061947f03260fcc3bd840d103e3eaca1587588327030c3458d3928fe064c1628fd701de0f8c12182f306a604a45db93c713020fb44138fdb0ea926064c0897f275a33d23aac3e305e61a6468487550b42061438d850109fe12ec2b74d0985e61a646848758a02f100480b528381de0bc27e7c5411f9d484e36787049107221c44151619a0615346924fcd8b42502a478d28311e1319e2d89050983b4584941882d04ce4b1c03a9162967f003413348f3a20614c2478c82d258e12c20c9c33d11e251e4a03941116ce0b147eb86990b3603449c187db1166064c3ac48f18d160b1419b83e3018623c447983f30ef62cfc1798243183a531490948f381860cdc34588f102520d4c5db88f3104e2cfa479c2c5066e0f8c63382f31f9a090c4794b3f8d3251843ac88b111661eac4128b3f15170fb41da840c91e704a4a628bff017602146aa48f1858a0f8c47988f114d62a2c2cd82431fae0bcc06886990d561aa49c193af0fb6100c459936115cd50560a99414a99f225439354cd8b8a10148d754cb8696051c1c254c987be0e32a63c6cf0ee9531657283bd1835405e3699016a9870f6c1a594c1a1660892a5fc1af03e952f60bf838aa7d30f8c9f48384a977090c17a54b9835242caa5bc2cd28bd52d62c18530a8af515c29854b187ba1dd2a54c445090151768a794550cbe0c629dbc24907151b7620186dd0632197ca0653ab867a34da9d2c0d10405436636790d8a2e705ec1c240c381860f0469c4c1d866e50f460e8b069a730cdc60d4c118b821b3c9be4bcb809213ea5bcc06700de07ca57cc1e7044527261ef945483271ddc0c949bfa80622fa4dec78f0e0926ce22284b0927b06c422585348187030ca24493b87b60f7c9d5492d82fe0d2ca554193a006064a486c23728b5030e34580c30ef6209e3bb90031a7503ee36880fa81871a2c4e480c3121a05dc19e9407137a26fca5488271796243c678490d81861a2c16294b0818727243458337018605dc1f982c507c624341218fd729524be4179838501de229c459862d0d5208dc1ed88b5104a4e9420689812772492c49693191365243649d893d17f230142cb882716f2243c3ab890d0e360f6c938490f87e645ca486c177180a165c49d87590eae1a6438d93df24e20d3469c482787c6100495f8fc101ce03bc2bc8827294200921acd2c306b24d9a061c6e507e60b141f180c304863f5c17980d10d321aa435594610eb2229c45888b30f5620949c18b3f081a243c48693b9275e100457c40c387e60bf45838bf90186307420688b90fbe492c608943116f216c49db5431835e4f5269cd4a9127a50c49ed869928b927264e494b5067a34e2a5ac68b13924e82a59c4991e3d52c619e940728222d9c7eb900d8d32166c06887591a373f949c14c1d9f561f4c2cd93830eb2034434c8fdc96d71b8480649c98d160f8c5b581771a36271c4e4833718ce307435486ab04864ebc1ed83849a370f8c0bb812908061b44a2e8fdf0d321aa43558d1b289e0cdca1888b3104a103466d89c5275d50c63ac94a90b2e301268dc6d108061714a18940c96d752c45b5859b18ce1a643ac8d1b11621eac9bf54b18d1652c4a5988b107da1eac59f54b38da2100c7f58233058a0f8ca5888b111661eac412840d19b6090c7eb82f301a21aa43559383121e4ebaa58c6d108063faca1c8129058a453c32f945529523f5c0bd9092a94f161c7e15173914e22cc9dc9402858706b48b940c38b360f8c169881f294e1f4c7d5938326fe3ee43ac80c30c320b0aa57c067016d52a61f18243295152b602380f4a95706a493e50b3824242caa54c38507164e1438d86990ea943662e08772910b07ec0fa8069016d21e643c84fa8d4f156425d90d88d170ca465442c38d160b0c44286a6a94f207c40e926b06821f1aa52c3fb0431528e7d58758a2a7048c8a954a186963f22a49c59b2926080208fc55f03f1046608f8118a93f09340bd838aa3930f941a5816f02a20e248e484bf0e595276158806b0571526e3bb8366a9330924012549782060fec9ff5285a58e4a12a4acdd3258e39c2a49cfe51f71336e60d83b319e52cfe59f937f19b552161269092976f2edca425491a15600343a7548fa54e51f4307548d8e361d5a17cc3e30d56)))) (q (q (ReplayFast.packedGroup 6 0x170420286cf281a0f947ef9605249e052a50fc34b24f9052e2e0840516d646bc367940d28e20f941e5824302960e9c50f82b3283a488c8ab8700943f19e495b414b84860f942028fdf0d9e50342e08a1f0566538437d960126ba4e1438990b302de1c340a58150943f0f942028fdf0d9e50342e082ad26ba1c0485991570696287aa44d5312911582ea78956cac1315142a58d20943f05bc1c64a0f941e287c1978a10ac0f0ccc194833717a55816af98222ac0757dc1da8c4119020c8c52455f7abee27baaadd0b30696556ab00c3e5080a3f7c36785c126ba42cc0b795fcabff0cdc9bc55fd8d9e19d437d860f0e5a1244a648696abf70ca4afcc333185957de19495ef86662a4aa11c0152845127e352849eaadb57bc20286cf281a51c42e088a5044653cc08d83e5288a55b429690a2abdf51c41f28405114a046ca2285c104461b3ca069005035e3e6c16894372bde1d32507c321064a283aafac243299557ce0d793df2be3182c300874cabdf1974851556d87ca06f4ab6816f040d57b6ac195eba22e4fd2af4c1152635579e00b800d03215796055813ca8e3045445252d18fa63eac9c1936501a24b425d3d471174d18d631a872ea5cb168497255e38b42083200dd5b70036183aa3cc06728f202d29bad06f26e955e6738839d1c5955668379526a8e35564a384bf9aaf22fe41d68beeabc33f7c8595283848a4a0aaefc0ef2bbb05d410355db878e3a52abad575230941be00e8017024d00867e8906e8037006c0108126abb312ac23f55d785620abc058867aabab16f496d55d38782092405282aeaba31c541a843a386860fdc1d155cf82460c6a133c267283201d40f855cd8c5a1ccaae5c1a12141572698993e0a78716841f380ef2785571e3928d24ab8b36c48658e5caaef0d0cabb55c38b764f42ab4d56929ad0e7e17f839eaa2b42cca8a8024ab8319748375327857a1e8268bc5f30c6254b2631c0fd09613136631869d1899318e68b8c6287430d0c1f6957d264e0e82adfc5650ba556f612382f4ab77079411155b98cea538aabbd5772b0556de00f8019024d4b4634c82f48e231c443974ff5ab063fd49685599ab3233ca633c3ff18cd56d62bc9170aaa30fccaa855b3898a1c62a94d5a50ec53736a948cf29b3f37340988d9eab630d3c1f04fed803a00440794359803a03ca0d3cfa7116a0d620d1c7250b2605747f64005834e00140d155af888a121aad6d5831fca4a8aad5c3b92a364952ad4c2452b4f029415c55a5917222fcad1d587280556861188233056155de0b19576ab3f00f4079559d8be61b8aacdc7e71f6248aaaccc3ad199933d61f683f319e9565e3868748a4db49b43ea528b8e6e4a2a850c3f90e7a4284925558d8c625632acac2f32b27011cac8c62b04a9563e7d39366ab1b010412a558b842e142c3b055898c560bd2ac3c7d31f563f1c1b18fb8a5a3058c96855858caa511aac1c59502c60802ac0c59b02c64acaabfc81f2afb0fb42064fe38b361f4c7d58fe286b30ffc1ac5289858a4a22a7dd37f1fca4fc29fac3f727e94a26a7d86e11fd53f8e9c18fe30eb1477602791dc874706842d783a32512085aabdc6270e5d55e61d983b7196555de7fa8368aaeb004400b80b2a9f3166ca7c9382a3eb0bdc179804723e955ce00f801301e555c60238045070955be6798d3b2a531cf46965409aa52207236bc6d7281155b6ab4918301e955ae33c82b8aad3005400680f4a2e709248b953b987f24ee43e855678b620ffc10b556587fe4ee29b3c3ff26cd108e2298422aac705dc90f92bea2c345845725449a1d202d2061c0c32891319e2068fa918cd55863c78e949a2f1a9468b555f8c56189c1c5555d888a23ce2dd88f2aab705bc96655598336065c5e155578d6e03f418d52c5a58a0c6aaaac6050bfa1d32aa9c65f0e9955464df8762938f1dec4e3554f846a08cc18c50a9892242a292cc5bd0ee9431696183ff0b624962171d0c505c51b7e132831a8db31b6436f860eaa9b17f4357554b8d6e4b0aaa4d3d52a8f544c03a831687370fe42d893bd0736085aaa2c045008e0e2aa89d5130639550e6ad8d5304f23542aa0c5c126fa54fe2be84932889488e1d384b10296488aa0ed41d016954f633c8704aa771dec69d55398e1a1a14396553789861612a60c5c31fa25302a9ac445218554ce3f0926d8f9a07624cec4b309621244936499b93362674012521faa62487c1c25531870a18d41c4552f8e6e14e2a61c5c329854fae24980f4a15b0614856838b069a4faaa96c2b1057201ac80e552b807e062aa94c8b527794ede0bd93b6aa4f01bc0db552582e642caa91c1730711548602490bcaa3f4124256551d9f8a3ee2a7cc7db29f135dea0b83e09adf18b431386fc9acb35bc6b2828f1aed502ea058e8b292a0a146aa5505a81654146aa549d81ce527401254e18c9e5382a8dcfd908191ea625c85af0f51546675a8ebd099a3a62919d23303b9545e855800d212554560d69188aa271b7c8918316a9ef0f7c1b882f286d70f8c1b594f6aa2310dc90a804905e1543e1f1824d250554361f1824d2759542e00a82668b031604a84c0e7019d541e1499505852e09f477f5503a1664622a80c447096153fe95394fda8be183a870c3ff0b62438496153918b5e4e42a7dc6e12502453a4c0c3ff130136a625585349af7) (q (ReplayFast.packedGroup 6 0xe32b23c4a52b813f4ea1981210b4615ac1118fd3037a1294008834b028e10dc8e4847f09020ab41e55645824a1b3ca0684050b82591c2228f952c8959260d7855f0a61591611185272c8a493ab23c1250d9e5034aaa94330d661c04b22c679141d590e16281932a9e53fab15d3112c552dc6988833716e155b6af88eb4a49f1c0423f862f0d65052e1f2924f0295514e27d84fd23f618cc9805171abf628a41908a369f8328042c693109823409c1be84fe93931dd4a1b9452829727242e086cf2676304425884b30afa124c7e0814b07ca03b41078fd7046a45c20a5c6cf139230447e085c709621704259857d1f8643fc24984912676052c1f2956d22e200642fd8fdf20361acc3b48701262619e444c556d8d9e17044e4956d096559061f2945b9fbe487ea2d83e09f831704259857d1f860f2c2e084b3092615f4258933b07ca4be48b8820f01da3f028b8d48700da04f27e0c3e50b82083c90f80e907b60d2c1a68775004a1974982874c9823170436789c907ca30448b88fc0ac7f1744b1dc871104a0eac1e093391401584e18d961307823ff2b14c309060a39f2b09c403229e584c18e560b9092173ab03d1cf088a4cbe9978a54a39f171c8e74f1586120c1478a54e787b61dd27e4d5712a8a43c4316960a941f581c5074c118d9e27240a58fc929ce3042a9fc5ff0be61cb2a73d4f12c6e0fc42e0933b07ca12cc258857d09264f940b794e7290e41dc11892f92c520bcaa73c449089e57c297cc231046e539a608c5c10d9e30427e4c6cf1392171c25890ff1d6930461f2953f096527264e492f90296304429d963b02ee4afc5bc8fc9215558ee60889c929e21b3c2e0935d2c76100ca50954f22a558ee29d89c925f253c40a586cf0b825564b1d806700e612b42c185312be2121c2408673086d58ee0a589c925f2556429d94f107ca170482c94df215650fcb1d82f10df6083405992150af6122429995f09823272497c858d01fa1ddc9888c10a5f353c41f286cf0b8203b4088810b26ba081c0b7948720ee08c41784c119392052c1f2963f257e3f042be8c111f93100c9448fc90326090c97c563f939253c436785c12c7e100ca50954f26ba454ab1fc9c902961b3c2e085c71402090c75a90ff0ae2430c33c8067288158f6037806703ed58eeadb85c10d9e4d7485590c305f20f9436787690cba50dca7f52f9a1e20f0497c56379502152c5e05633848652ec7eb86fb07ba585643382b2ac270f7c8e45563a6222802a48cbc70a7a2f02798c3f107de3cc29abc24326ad28065008329066e2dca500ca01064a27f287ad5b70cba01cc82c94df286e4a9a4e4c14b0d9e17043bb89c907b60fac20190f52921539e30685fb29cd5356118860d0bf6535287ac58d01fa0f94b098177257e3f0487a857d095a20b4b10956329960eac29d961504270654a0e9363042558861e081fb056e43ac0f85613a6ba042c08880fd07ca584ca4382310c1a17ec498872d0b560e1c10c83ab26c5584e2c683e52c6d580e99f9632a92327243b4840307d603f40a583e50d9e17043bb85c70b1a54fca4892bf041a55642bd84ad105a43fc29996031d9638cc99f8e77073a2eaab01d6092c422a7cb019612ac734cfcb115637ac6616ac10c87df1f4e3eac40e840d075652341c456358a765374b1896092ab7556c54f563397160c8453b8b8f171a1a941da932aac6319e41599215091158be7d58366ac4b3eac3ab5623ac462df419489feac470c841998a00ac43207440f8fa71f565884afec5ab043127261f286cf0b823f7c3ba95fd139158560bb92bf21ea07caafec3e5022e0444085935d2c46521c9f282070af615f40749617095a0094824919a93931b3c2e0877507ca3f7c4e485ff286e1d0cb1180cb024654fcb128451095952b62d583f12c1d2726a56853b0d9e17043ba83e52a7e585c2569049139205dc95f81f3018a00f407a49c98d9e17041f2953f095a1dd4b0b935d295a3f7c07e814b0eee55042d583f104323e9c40e89c90e9e081c0b791532c06584cafd9614939301cc36785c10eea19749ae83e51fbe052c0078181024e081c01e8047139257f415c87012c530eac34c932aaa832e2c199932f141127261e589c9243d52b636785c10eea0f947ef954102460474b14860b295958a62e086cf0eea550408e9628ac5b419498889fd16e30ccc5b8562b93fe0cbc4fe562987ca51142be84ad0cba1d34b13c5231d6958961f294450afa585c9ae94ad869a1c34a43838d295a081aaa0c6cf0b821dd40a583e52c4658941f286cf0b8e550495f85711d69589636785c12c2e55042be820cac470f943029417286d58865dd83671715587e1d98baaac3b16acb0dc3f12c334d8c10c489b8c8e226a798c3ed17193bf677e83071e61585ea6e9453095958569978a22ac271034abe833307e22812b08c5ab0b4e2f1ab07c7ad0431583643485ceac17189c38056058d9e1704033935d004958062bd8150abe35824903556d8afa4f92aadc32f06422a12a65d311283b50745b9832116e15076192832f16f94c462d583f126214ade2c184b68297052c4525223877a0ed450a520795be150c56651c987121c34a44414baada582c0a585c1080a1b3ca0683e51fbe4724903935d2165481e1f2834b02de481ca6551c9a3924d74aad51c9a8664724af890b28297) (ReplayFast.packedGroup 6 0x272401a814b0d9e0be42e084b3092612c46ec8ee12b3e3b8e41682b29dc31b3c25885c720ae581c41682b11d6a0f0487f4dd9939200d40a586cf05f2171c2e084b3092212c49ae86fb0ca619e433a8ee11dc60f8ca5d9385212e0bccab980451bb13b8e07b90572c0e3ad2770c6cf0b8243fc2b483c1089e148c4168775055e0f6c1ea913b0709272601a814b0d9e0be42e088a5096212cc249858d0eee27248fc8a0f07c63b84516870120ca1a643558a1d20ae03ccab9959f1f920114008800d079628042d58ee303e614ecb1f4ee394021704259858309624d740ca904903821dd44ce83eb28ce085c38d87df1f561d4a516c3e30df6194c51686809dc31b3c0a582f90b8212c445280351392283c1f191f90966124c248858d26ba1ddca808ec520ca287482b80f32b3e3f240248489079614ec50085ab2c761732762c3e30df619cc84b82f505e6004c02283df1bb30f74307838d0e1a1dd24e4c6cf258900d60a586cf05f2171c2e084b30922160c258935d046200d4121824b01ee1acc82b87012c0e194c33c829f24623ad430785710ad258841a6852307061c6201ac6cf05f24b142e086cf05f24854118814b0b8e229425984930b061634258935d141e093c12680f320ae581c75a90ff006a15a4227899d0a4a00941a69644806b1b3c0a585c10962283c12784b3092609340799057006a1c04173823126ba160c3bb8449139200941ed83eb02d605440ca8a011b6f16ac9878216806b1bec329868108a611c46ec8ec51b6e00d474d4edd8782062a6bfc041295d0dd61ba94129ad7078c0a84d6781760f2c8678d65a75e3ad214cc1f306f607e2146c28d0532359c13c82911ac90a661468299050635926b3cd67050a3b72146cd6b1afe09d41468d649aff3bfc13b8d7e9ad73bac77182811ad535d60bd816b216535a67778d6904f20a446ba4d699ad20a147704eef9dde368413b8f12a75f2a3c2a78c00a703149c111537387c60124026942ea2e3582456f853d15ad41666da81311aad3fbe03987690cba006c3a1845096e30f7c1ec838c90ef3aec75b8e751d6a3a6470086471fdd0be62e086cf26ba052c2e385a310ee2dc41f182f920b212b47ca8583092645c4944904326e614e2944c3e30d9e1da43a287431fbe4a9c00d9643049e545c17a51718d9e17040a5935d0b8e168c43b8b7107c60be482c84ad092615a48b890430eea545c093937507ba0fac03382f71d6a1a64af8932b075607e28b8c6cf0b82052c9ae85c70b4621dc5b883e305f2416425684931f2a1ddc3b494331fbe4a242e385690b1a049c9ba8eb500ce57c4b0881f92c76173a82cc6cf0b8201cc82c844d23c6410cadb94df09521304953505980e61704228865d0952410c83784c685f32dc41f188770b821b3c9ae814b20b212b47ca849305f21da48b88fdf0e8a1d0c953947d00350be61f190430eea545c09383dd05f2019ca8882f70df6120a8b8c6cf0b8241647ca8b7107c621dc9ae876928663f7c8b89289a75e4a228b8d4330d9e170425684930b1a03f43bb8127001a019c21b8483090219e49c0505996e221dc2c680fd0eee01cc22290591392100ca1f9171270314ecab151719d6a57fc8e749c9888a0f8c36785c113912dc636785c116e2410c8b844c788a217fc2634b71829621dc2e385a301fa1704367935d0eee1da45b891e31f2a523c3a28743003617eca249381288e19d4125870122ae51a42b883c1235e0e2aa34c58d28d1512636785c126ba21dc3b48777029603f45b885c70b46478c7ca948f0e8a1d0c00d84ad0b061634b15870122ae18c4a2485310a7615c4b1683c105615126037954105660ac41e09448ac571b3c2e0935d10ee1da43bb814b01fa2dc42e385a301ee478c7ca948f0e8a1d0c00d85fb095a160c82086750c56189caa085310ae2283c18c83df28de07b40f7805102a2454aaa0c06f21860c641ef83d928de0e340f083caa91f171c2c6856928d33ad4a569540a3c701cc32e852908a12dc63b4814b01ee21dc2e385a30b821b3c9ae877708a62dc422287450e863e5400d86730e0218c47e9cebb1d6e36d48f18e628037183caa7801a96e3163407e955528661acc38086790cde1d34306834d0e261c342548a0f28d251541e583d9235e0e347e9853b16e258aa8d7c16b02f6454a7e9d2152462120243bc5c70296168c2e086cf26ba1014a06948f07c63f7c43b87450e8614a49538f950e02183c3158a2d8c4e425c17a82f3008a532243bc405291e0f8c7ef8fd30b8204948d786cf281a052c9ae943310ee4f7cae9964f28660eac8d087010d3228b2b28c34b2c8928b6aff8a2d07de4caa516ca2d2bef0fb4995487787c6048408d81250d9e503420285c1044621dc0de80110696051c07991c92c660f2aa47cfd30b82101409286cf0242046c9ae948f263257dab26c60f0e5a08c41c545298a5212a2afbc5c70ae23ad4afb96478a96153c67f548f880a46bca06955528661acc38094e10d021d34306834d0e26523cae98025058659160b58150a91f171c2b4956c9fa71b3ca0684050b824d740a585c72c8a0f8c7ef8fd3088a1d143a18f95291d3f4e20283e31fbe1b3ca0685a30b824d74aaa94331fa6591cb268af927be593e800949eac9b10141f18fdf0b821b3c9ae93df049a029c24384810df6012417a564ba42a))) (q (ReplayFast.packedGroup 6 0x1c6cb1a96111f92524276ec10b0222045c2d184a9105a3b7437d82b30492090cb184edd87ba0f541ed870128be19c433a889909861304307801329aa3b7497c4867a7c600d41098111022e1704367935d0b8e1da47d285710ad202ac1e085230e8a1d0c4338f95056e0abc33a907e9f4b1da49f180350426042c0888117022a03f42e3814b0b461704367935d0eee478c37d91b11f2a494cb0a80ab1f4a3ad41589637075658728f1c5c70b461b3c2e087010cea4004b1d80ab05560ab405091e31d6a0e2c25695f120aa52d2b1dc6cf0e0219d43388111022e04542e385a30b824d7443391b1095a3e542c1963b0e8614c4307823100460abc1e081b6ac77170408b811110ce042c9ae874d2c5a0abc389813eac6b4c445c7962b1716037c6e24b8f97060c845c7562d878255b2b12c233055d4f8e01a82130216045c0a586cf0b8e02bc33c87012c4a58b41e082b927c60924b18c0f9027d58b687f813f291e120ab15caf106422bbab12c6792c6220b424356219eaa3dac22f8d92a9931294b1053af87c64ebc09f80eb05d2516a9d7c09f2991494e1188631243e1aca770c3e324a53a4e313862b0bf6557c7709563027d1c4e306804701f200941f182e52b61084e2e086cf006a4d740a587770b8e3a4c38087132c5612b47ca858304264ebc2b8856903de07940f5853922ae1d0c3a2838b0c6259329d7c03504261b3c2e0877702963a4c389962b1f2a1c0434c810b0222045c08a935d275e0f541f187750d66455c2fd86312ac60e2ca0e941387560fc499553af806a084c09986cf0b821ddc0a58e930e2658ac380810b0222045c9ae9413250a3ad483293af013e53241ee82f117be0c845f454c98eea3f7ca2d91572ac65322a09c0350d9e170425685831f2a1a640858111022a03f42c6935d0eee08c431880412ac61acc05c8025243e0d2c1f5876902a214bc0f1961107124bec38d8fc9843258943ef4213806a1b3c7498701022e045407e858d0eee04fc88f82130a764a14988906516f5084e01a86cf1d261c0409f85c10eee052c0858117022a03f47e483d507c61dd407c9157042655127e4c0350d9e04fc3bb814b0216045c08a80fd282603e47e482138756084c1e55413806a1b3c7498701027e447c2e0877702961c4cb1584ad0b06042c0888117022a03f49ae80eb05d24a14832945b07d61da4a098943252d58ae36787010d32045407e85c70b4616342e091b10eea0fac97d85ab0432528c3ef562787564caab10d20b0ad146c6254865d0a5246c2b03c3cb275e3a249889468aa231d0c3a292a6a43f0f8c173824d243d1c4e01a86cf1d261c0408a80fd0b1a1ddc38980ad01465444814847f0a760f2c98894691d0d5446222847328911c4e2e3814b006a3a4c36787010d32168c2c6813f291e120c24487130951523e31794248e2700d4252811501fa1b3c2e087770a761c4c3ba83eb267e4beea34932aa0f30f8c97d4e93806a042c0888117022a03f42e086cf26ba052c3bb86fb1d2641e42568583291e544409982f52c0e17fc30185f329c21cb4ab1961f87b60f541c656078d0217ecab1955f07565874a0e5563807e51ac05c55118b821b3c9ae81150222042c83c84ad0b06523c08b80fd0b1a558c2ff86030be6538439683d507ba5444179942eaac71b3c09f85c126ba0454088810b20f212b42c1948f022e03f42c685c70d0217ec3138ee12a2214ec2b881ed29960f8c94b954186960e32a88c10b027e3b841d58111022e045407e85c10d9e4d741e5821307c64a5c1a5816b0719523e07e862b0d02538432883d507ba0faca47813305ee48c2a47c2310b8e04fc0238025282615c42b4947d835614e2a09c52f1d6a5844af8816b03f60eac206881d1f4e0864a4850798d9e04442e385a30b824d74252865311321a042fd862b0c4e504c9059078a827042c08885c123c612a43ba84c307b60f54012803f071941e62fd810b0222045c08a80fd0b8e168c09f8ee107560f2c1099297098612a2109c0f9283a01141f8821303e53b86aa2925101f13a4e37d80350222045c08a80fd0b1a1704367935d02961ddc2e3866f0ce609aca0984ad1f2a160c7499079285e0f8c17983dd046a1dd43078743200215ac7709250a85f14eca6550798b8212b42c18f9508a6045407e935d20f251f405680a327a658dca1785ab07e2183c10c80231f4e062c40e964d07561032a3ec13f284a120283ccec71cee3994753827323a13a4e08b811104d6114c085811501fa04a43bb8231242a183c1a6942f0a7611f409f804723da00941f182e52b621da498895b306fa51a47388d551d0a3a0c749864b005e09f483c5469ac3e2deaa17c481285e02b4a24d1711d6950be3a190dea82700d408b81110cde09ac33986fb021604542e3814b0b461704367935d094a11142388475027e50bc75a944907c60bcc1ee82352825512607c9635002201140e081f2a85f19cc33786cf0462011c01284a923da131417294fe8e271b3c2e087132c2d504e16495c10ee9404e199833717bd3c4e1f194bb04864f74a8b4eef9bae37666ec8db49dd707cc6b34ee187b20f7c0f687f1071937660958d56939301b402080b685f3404c10b40358d9e170417c84b30922052c25889c9006a453ca1c831b04c603dc82b96071bb21c0435996272865376681e8eb4806b) (q (ReplayFast.packedGroup 6 0x4c1c6ab84651d313bae39484bc9acf094c3f887770a7603f47e04373a40e15142a78d0084a700d412981231ace02cc8a787f10d9e3b7437d901f0806453c2e08feb06320f7c1ec86911dd617049ae837326ea1aca059c17f030e02ca76ec6cf0806048c2e0870129c2448c20185c10d9e1c04a7094b72a9e0474091935d1fd60c6491883df07b24fb433984e71dba006a9f6c6812ac64dd6395838ca51313ec1c184f8a50313fc8f6c1730049359e3f88253229e100c3678d67061e4a026b3c6cf006a094c091836b0e02100c2e08feb06321a446b38eeb895a160c2be932d0d65359e01a87f104a6048c1b586cf0e02100c7f583190d22478c8a785c126ba0dcc8248d6702fe3baa8f1c48921eb10a435943738c624fb47f7436b8806170437d94e122461b3ca5b84032a9e1704a70935d1fd60c641ef83d906d60dcc2568a2f0d02183c2738edd8e5250d2517c57d0b061cac31484f886e71704367935d08065384aa794b71fd60dac18c83d907be453c517817f03e60dcc1c64a2f8d9e100c18c85c129c2139c34083cb0e5651ba273c6cf08060c641ec83df1fd652dcaa785c129c24d74339860f07961ca4a32436b8c5647b48ec860f030e1ca427f42538fe241a4adb85c10d9e4d7401a825300ce52bc05990c3024e111c0bf846f019613fc395872929fe283a129c6cf0b820dac3ba928507ba0f541ed87f10296545c273803504a60a661788a0e84a71c0483495b70c62094c517817f1f6e0a645bc8c112a6a4dd2517c0fd0796502c6b28487094a4d742448447217e53fc394838886d7534436784e70e021da43f8814b0b824d7401a836b141e0f8c35490f52512121c517436b8d9e1c0483485c126ba03f43188de104a60dac87a940b1f6e121c6b244e78fe21b3c2e084e720d2019ca5784752185139e3f8814b2a2e1bec83486cf0b823b743ba83d507ba0bdc8f684e6a0d3003c00681269dbb1bec3f8803502961944a8b86cf0b82139c315868120d20a640bf806f1dba430a834d5170b825564834926f20b2470e75a90efa38627ba834c073141e0f8ca6f44e785ea283a26fc4e709bd1fc620285c1044a1704367935d080a00d43f89069295e02ec02190ef095a56ec6b450ef8fe243ba834c5c70d9e00d43f891e3024a4a1407e940d080a17043bb90ef044641a4813944909da13ac293838b15f215baa24d449263228baa24c3cb28163592834c223095a15f42c1935d0b8e35a429d85270ade05fc280871b20d135a62be858309f613e40c3817307025782517cd692892285e5178a16a893150c9f1cca306522962517c337064a28ba6b4cd692c42285a834c7010d3217444358be39f5641a250bca1706522f8a877c6cf0b82503420290eea3c717049ae940d080a538434085fb0e5618a487784ad0b0615f428081872a4943be82482228fe31b3c09085c126ba503420280350fe24f8c85191e3125a4c6405390ef28231834301874ca3c702cc0c3842b263e478a9f1d35d094a11148f1892d014e43bc3069616a3c755d41114ec582fe13ea3f8c4050b8200d411181210fe2478c241848709d610a421585650aae13b41e581bd07160d2c76253a387c60e228f1c7f1006a1704367935d281a101425291e30aca1224b0b842b0c1a4f7a8f1c445094a10142e0803504460484367940d2c2e50cc1e581bd069a1ca4008817307163b161c483e304a51fc620285c1006a1b3c092935d281a19bc8f184ad1f2a428c2c18ec5263205fc2b287f109f93b162e086cf029619bc3398405006a0f2c50783e31d8a3f7c126860f29865304989c7292a45478e20285c104460484367940d094a111489084712c2e1ca427f817f02e606f28dec72909f93b7622291210fe213fa5d0d4111aaa0a2472e42138e8614ca01ac5c10d9e00d49ae814b0eee171c10984b30962124c5d093a31dba46f42b8813d0276025405080f907c64a74121882d23c61c0415882e90756516c1f587691d6a57c4b1b93130b564ebe0ca9293a6c6085a8f1c24307c61bec33a82ad231e4e1490894e520024c4a8dec6cf0b8212cc24984b126ba02ac09c843f046601e4433882d08064bbc1ec9612a0ff0f543ba4fa5a9663ca276ec6cf006a2e842e082130966124c2c184b126ba052c76e806d20fe1c048d6809f1f4a0f8c09d911f275e0f6c8de92f92ac60e128dec1e3228e53548de51b1804a0f6c0a8507f80da1bec32986810bf618ac313956307163b841e58fa5813e03e409d4edd842604f401a4ecb815e04f25d0c035174202b4109813c9743171c3678213096243fc222944890cf0114a35443faba64d5c07c4213a7c6084c01a810b0222171c0a585a30b821b3c9ae88670eea0f6c1ea843f0ae215a4a6483c122e612b497c858328fa009221fc6cf0b82219c3ba83eb07ba4f8c01a8213022e045407e858d0eee10fc05581331fae2e8425685830a5e57c4b014ba1829600d408586cf0b82219c3ba843f042602ac0508ba127c6171c2d184a9098655b25d0c3d507b658140c594d4887f1b3c2e088670eea0fac1ea93e3006a084c138810b0222045c08a80fd26ba04a40a587770b8e3b742568f950b0614bc7d286fb205610fc1e08d170572090c359443fabe206ec7538e9b1d8638cc7658d5908ae2e8421f4fa58b1a1c043388675203a58b497c9293055e183c124946701f2) (ReplayFast.packedGroup 6 0x13c4271853b022e4a140858111022a03f42e0935d006a1ddc2c68b7302fe15645e58133013e07bc8868d671db92f2e271877701fa02cc08a81170a76097c2c68111021604fc3678bcb0e013b763378451095a3e542c1857d0d663a4e395850096e70f2c98894691d163a3ca4a830704fe2dca6b3c3e306fa536c118921f097a1da4331437d8b82129422884df0cba539c1c4425f89e2138c29d86cf0166045c0858111022a03f42e0935d006a052c3bb86fb0b1a097c099914906fa027c0f2855903de226474984ad23421a042c187750c0646c21bec3cb299602e402093e884bf14ec36781170222045407e85c126ba04a4372858d027e359c16980eb1dba156444c84ad0b0615f412f817f07c6079c1be82f307be054483b437da04e0df276ec3cb04bf4c44a348d551d1e525413e825e9acf1634a1744f189c602cc0858111022a1704367935d006a15942ab84f10266028c23c847308fa12b47ca87010b0615f45f18d6703763b16301802519ab0d2c66a4be390c21acc012872b02e61402278c0b3022a138c29d86cf022e042c08880fd0eee04fc27887010b1a2f2e34c85c10d9e4d74a6583e301d60ba4988945b28d235aa278c0b3022a00d4271856508a614ec3678117250a03f43bb84710b1a0f2c98894691aaa3a147478e7104fa4742271c6cf016617045f184ad0b1a00d427185830afa0dac2788117250a045407e87770e023b145e5817f013e443427d4ec58e0216341b580fd0eee04fc5e5915b1d892f8e27180b309e21b3c08b9285022a03f401a87770e022f8c099911f0d9e1c0434c85c10b1a2f2c0bf81f31f6e41241d587751ad70fac9954be381661b3c278870109c6044408b92850216045407e85c126ba00d43bb858d1dba0f8c78a8be317960bc40bf809f07be08d40128385097e35aa5f1c0b31e2a1ddc367803509c613c408887010b824d7408586991dba045407e8231243e409cab183eb09fe1c6c97d85ab04322f8c3ef4f15827e02ca76ec117250a042c088811501fa17049ae858d0cde114425d813f0c6221845e5809f004a558c3894bcba0ca581a430c5fb0c121aca318c631245d1c4e1a591ee8cdf17cc9a344f189c61b3c059810b022217049ae803502961bec27884ad0b0615f4517836b0d02180ca7083d507ba0bcc337813f01f2061c5e5466fa7a6558c27d44f18ca6448434085fb0e5613fc0c391ec89c71b3c0598117250a042c08881150b824d7401a84e3095a3e542c1866f090e02b409980a30e02493c6b386030cc600943a2834b09e119be36780b30b82138c256858d0afa160c08b810b0222045407e935d006a1ddc37d866f0266028c9e984fb09f205cc38d83830702009417a8fdf283a0fac2d58fc88cdf19bc01a86cf0166170427184ad145e1bec2be85831f2a042c088935d02961204215813f01f20f8c38982f307ba08d483b877502e6218427e47138afa160c118902d05ca53fc0b991bc89c71b3c059810b022204542e0935d006a111422384e3015a04cc051847508de1c046b387130bf61cac9404d6787c60f2c25e82f107be41dc0b98384897b08c425e8729254d1c4e3598609004a0d2c25f84f182e606ec0a844e3894a02cc08581110b821b3c9ae803502961c4c244842b09e242fc271813f223e03e41f18a2d85d20e341ed945a897b08c490f92a707b61da425e44f18d9e1c02271c4f109c612a2389c03501661bec8908673088e111408881150b821b3c9ae871302fe07cc27f872914591c4e36780b3022e1bec0a58035027e19cc2238445094a042c08881150b824d741e581bb1ace0f8c38983db07ba1da417982311dd653fa389c6cf0b821dd4b0b87290e2649426b3c0f9030e431caad4c118b564c3c10a4a2d8b821d340e0877500460f74a7e437d86fa140243cc745229d0dae813928884a70dec60840b384a600d436785c1096612c42c1857d06d601b405984e722d211cc3ba80bb13921fc61ed83d503de0e12273c87909f90dae129814b006a0dac2738a2d0d9e12c47fe85c1096615f42c18dd70fe205fc6a08a1d20ca409c280837d2a0935060978d568fe31b3c25885c70ade113c22687f0945b052c129836b09ce1b3c25880352a02159422487f1a2461fc24fec72b070d1fc636787010b8212cc249933b0636283c1f183cb2a0a287482b957301e64a9c1a6957089cf1b3c258865308e21a047fe862b063628b4507436b84a6052c3f8803506d61b3c2e084b3092215f42c184b126761c0499686b3287247e427389fd079654146b249fd87c605fc0f984fb209252c49e344e7896247e438084932a0212242228449085603cc82b84e713fa0f2c87795051e2a28424fec57d0b0605fc0f984fd03821ca401192a689cf350450e436b8d9e1704259857d0b0612c437d8653224228bc27d84f90d02061c1c183810892425c1b58a0e84a7094c3f880350d9e17049ae84e700ce02cc4fe8403229e047476e91691f2a494c80f8feb06321acc1ef83d926e927f60339069218611cca5744e78b821b3c129814b0fe200d46b38403229e048c2738701203e1a6408e812326ba3fac18c869124a603dc35990650e564164a37941313f9139e36784030246453c2e086fb29c240f425685830afa448c20185c129c21b3c18c84e70d0243cc314862b0a0251bc903c17f0795139e2b284e69f83))))) (q (q (q (ReplayFast.packedGroup 6 0x94c09986cf0df60aac75d8db51cea398c75c830705c230b2129c14b006a02cc18785c10d9e4d7421f837d027e03ac27184ad0b0615f42f4870104a6443411984fb02e64a5a2f4c24307c61bec33a82f3086641dc0b984fa89c7090c1f185c10d9e4d7441682530df62264179939b097641dc3ba852d19a910fe2e086cf26ba0f040bf843f095a3e542c1857d06d613f427d82b90e561ca43388b72887f0f04522817f105a574c1298025113212fc389437d829600d4059830f02521b3c2e0813f01f2061c02484ff0e561ca41be86fb0d66094c4168f9486fb009c00985c10d9e4d7438086710c1e3e544168eb521d23aec6ab8e751c62073489c430f815e19e42448487085658c4121882d266d09be32f915904dd006e271830f016600d436785c10b8e4d7421f8067227617a400d83c10ab20794052837d095a430c2c184032a9e33548a9437d80ce170487b907f06f9006e033913b0b824d742b780b528f212ec0218403229e45a43a18745095a3e5400d857d1d2517a6202940d2b7621da21fc4e3061e02cc01a814b0d9e171c4968bcb0ade0f040bf81f10bd203140799517087e4edc8af914e8bd30c3c2e384e3179615bc3678035016624b40bf83c103e201bc2f483e3048650fc50fc2c505e117a601a80b3061e171c2718bcb0ade287c367892d02fe0f040f88a450b824d7429d80fd0eee17a4201914f22a6412425f84ad1f2a50cc2be86b308661404380872915dd2f2e2e386cf029600d4059830f09c624b42e0935d179603dcab995171e261aac16293cd229e1d0ca7f4bcb8b8e1b3c01a80b3061e138c496853b01fa1ddc5e585e9048652eca1f86fb28812f2e25d85c10d9e4d74201914f2a9e148c293874315de1d147ca8cd50e02006c8a9862f1f912bbe37d86710cea52dc00d492d8b824d74202940d024a21dc1e0892d148a42cca6695d2948b08c4b124a1f87823f2427593b690ef4e042b744e3861e02cc01a814b0d9e17043bb867926ba1c04271887700ce02a423c8473095a3e5486185830afa124c201954f22a652845f148778d9e19e438085c126ba21dc12186a90d560acc038943f08064e9ca2c48778b824d742ab85650a7603f407b88610bd2279c8e5887693cf3e5487a848290ef129423590e71f92287c8a945e98b1a4c44b1144e38d9e02cc33c870102960c3c2e0935d08a61014a06812502360484111915909c611cc7ca959f24a63f4a271d615056e138c92944f181b22bba129c25305650c3e27885c10d9e02cc01a814b061e0f8c121887729760bc437d83dd058a17a43ba83c1215d17a6059830f04860f8c0a5803509e21b3c43b82f1179642042f448778b821b3c9ae80c501e6061c02484ff0e5221dca8b8403274e590a43bc5c126ba1014a0682231ad2547a2f4c0b3061e090c1f182f1058a3592187c6cf006a02cc27885c1061e0f040bf8fb72c7a07d405285e910ee0a74152838b0e021cac3598f95105a41248a748778b821b3c9ae88770806453caa79153063241241a584bf07b212b41c2857d06d521de13886cf0b82430c824877507b60f541c282ab204e21da2f4c405281a4c64a0895f2861f1ddc3678035016613c42c685c126ba03f45e5830f00ce02d4a3c81870086100c27f872b0e5217a418c82a121d2431ca568a808bd3100c16694730d665384380430f8d9e00d4278814b016603dc5e585c126ba3594201914f0bd20c3c1328d670e863b7438086991d6a416480f8a4513ce0ed47f7501f8a9e27ba7f7d5f714893f260c38f158492014276ec6fb0cea517c00d4d6786e63ad22f4c40305fa09c43ae86e5063217a41b987430e8a51cc33a824b056517a66ac8ec71cee01642f4914322113596367803509e22f2c2e08d6500e220b48614d658d9e00d427880b3179617049ae8eb506e612ecaac853324de1da4039812701963594b0a825384a60ada6b2c6cf0df619d4a2f8fee979717049ae8405281a046c0908223209212b47ca8eb51ad20dcc0d987430e8a2dcc2fd842d00492dce21980130c1d1fc63f888cb064223223f8c3330652251a278c0b3006a13c41e0817f0ba513c60a5803501661b3c33c87010fe213c45b980a9210228ba5b9c24309120acc215830f145f424c7eb44f18d9e052c01a80b30cf21c043f885c126ba21842788067015228bc8a9834b097e05cc0a88b731f2a493a5b9c445037528be86184451d6a57ec87744f1829603dc3678035016619e438087f10b1a17048f184870c0a124422284f12c2e453a278c48700e603f4416877709e20facb1c905921dd1fc622985c126ba1014a0681250236048411191590fe2090c159959f1fa51fc68ac840510c213c405493230d235554a1986b289e3478cb0a82b709c71a441ba44bdaae203e212fc7290c1d02ce36785c10166097c25984930afa160c258935d006a171c25e84e309e21c0409e813b00da45a488f91ad22921fc43ba44f18ca6448434090f30bf614040bf818702e615bc982802489c711cc09e44bd8d9e1704059825f096615f42c184b1006a12f47fe836b09c61c04278817f20ca3592278c4e709f6456c09c44e38ca628bc34044bd806a02cc12f86cf0b8212cc24984910afa160c258935d2a02112422284e30e024cb43599123097a04f423784e709f24194394894309e9138e8c7813c84bf02cc367825f0e02) (q (ReplayFast.packedGroup 6 0x3bcc3a88ef49fef3fdc21345cb9ff6172a9a0c19707ee36da7d6c59d0aaa3eb299dcfc7222e085a49dc34d0db224ea996d04d0ba14c3e3388700a60f1b6c97ec5c109594aa6951872525511fce03887f2a5f70ffc10d4fb79f6e12c295bc3c1276d4a260b694aaa50300dc9bb52618c4e4d52929c34f2b6549460168e62a49f553c930521f8b764bf281ac06f2069401e2c6900686eb16a45e842e585ca0dd28f7c115027947b63139360a3c70fbc9e050478b52411c2e651d18a4a3fba8e1d1c301f1472e1f983ef07da320a8e1c01d031546f64878366a363005400680f8a35b2d242a18b62a303335c39e8d00a2eb546c101471382d61c4a577c62915dd457e2c685cca2b316a42d585a71791450e149827b1aa5441e3198436941b16a42d58a0ca1eb0fc49c94fa3a4d64e0c1ef8fa2a18f36dc50550af8d2e287284bc30926cd420644e84b0a08b040ca52502d8df212c280fc5bb0a6140262bf92b69fdf01dc22840f1802a003407842f985f2173a7e9c5ab26293f3643585ce9f9313f427d872b22613ede9f084509a8345d429746979a82375a167c2cf0d2d3d8e1b984309b43183c16494fe925b24746c2892d1b413d3e2f984509e7b582c45e4f13892612ba775c3db07aa0e1a771c17703f53b7624c8db49d8b05240c54e9384e60a246b949e78462279a6c6c3e305e6521417b4d6b87e621d26b4d02709fd359e1f28fcc9acb407c5254cd5897e33524fbc58f0b1627da5f1c34d1dd52f2e20e860b0c021d242974b73a90e082a577c049086928b62d485ce861f0f8c126949f061e0e1248ec91d1e9e11647b149e7846a0bca496c4571b19247622f84651e791c4e261871290ef0ccc1948b0e90874ccc3ed88b306cd197e1b38b528bd3162c2c48a4e89eb1314a4444e7a04e10bc3ce86330715138e31691070d65137e313862b070d127e0b98430889318a421a443f9086208a1beca2b064228e21b9c04f26e50c3e1f194f684bf34d429e8d28842716a4822417387ca06040248206806b0d2c01a414b8bee4d3a059c01b0b8e1e3a01ac34d28c1006e2e086cf029600d4059801b267605cc25984b10b0615f4249813d012a02bc050813b01f20f8c94e8243105a084c38082b10d320ba41d58d6b28b5084e37d85e90cbe22620b9c6cf003612c4059817304be026405280350b821b3c0a5801b04264cec259817f0b0615f424984e70ab20794762845084bf1b3c00d84b10b821b3c01a80b3003605cc0a582130b8e01b405a8013030e010c99d84b30b0615f427385010ade1cac394899c842702c405484b30962124c239844501e6415c8e141738d9e006c0598035096205cc1e0817f03e23edc292856521d6227415b4173829600d4059801b0d9e170425984910afa160c258933b02e60f8ca1c82430426425c37d8ee28427090c2e0800d0026061c416963305660124338867504be14020b9c14b006a02cc00d81730d9e170425984930b0612c499d80f70426100c8a7831b2a9e412403c889d19aa00943a18fc9085a2672109c6cf0b82006c2598493092215f42c184b1267602cc01a82130e021acc125862f061e0acc03c8be28427171c367814b006a006c25885c10966160c45280f720ae1ddc05981730926163499d82130a7643ac2b78cd50a46113c3ba83db07aa0fac1b98025118a233446081971b6d0dce0c3824926823f22109c0b30cea19c43678035003612c42e084b30b0615f445284912676084ca2991fb09f21ca43f884f48427170400680131132183c874821282e71b3c25884490cf217042598493092215f42c1933b0e0205cca1c837282e703dc8f1817308d62f8a129c3c102fe56fa0b9c42b1f91006e2e086cf00364d74085811101fa02cc01a814b0eee171c2c682530a760df426f80ab026602842b784bb087e4c442568f95091615f40b98701221a2f8c1f1824305e20f7427141738296045405980a102661704367935d021600d437d86710cea4f4ca5d849f0a0205ccb02891d124223f406f8db4893f1c6c394860f123a248447e80df093d137e0a580350166006c129837d0b821b3c9ae810b0222045c26f83c10ab2291443b84ad1f2a160c496802519aa04fc07c83e32be924b61e08a4504924edc15c872b0e52538a43bc82d11320ada26fc5c7029600d4059801b04a60df42e086cf26ba042c088811502521b942b7813f087e12b47ca857d09be03e4121865f0df6355c75b8ea51102398a32fc24307c612ec179939b09c741dc3ba852719a9137e25d8013030e012487485010a721cac3949008887f12ec2e084a50a4a148c66a877507b60f5487384df071a08c4a4c437d8b821b3c9ae810b0222045c05786790e0204fc1be848313ce13ac276842b07c6090c516437d861e03e41b9c2431dc50c3e1248ee284a71704367801b26ba042c0888117022a02cc01a814b061e094c055813306fa0f8c12194bb05e20f7411a8eb50eea54441b9437d8296006c08a80b3022e044408582530156028401a830f0b821b3c9ae837d095a3e542c1857d087e1c048868be2887f1b3c2e084ad0afa160c9e98eb509f60dcc0b981b724dd0df60a5801b022a02cc08b81110216094c0508035061e1704367935d04e21324372837d0e0244344308eb5004a05cc75d8eb71d32380431d846123010df600d8117022202cc08a810b105a) (ReplayFast.packedGroup 6 0x13e2a65c20f09f613f4a64c049250d530e1ef83d90709421e19380e9210d52d67168d55038a37eaa17ca8f16030ee45f94a8796022a1a0dcc0110371354e7b68dc509323d0213fc27f1ab609f473c427f852e09fc6a9529982ee4a629aec5131d4d4bf61a487c6a5c7163c9d8904d294946d68da886a93773e9c45a8f97137650ba4e2c3b90819237e9888309208d0cee2df833a8f27167c971441b8b6e1db220cc78d21ad0c9e46f89c526ba1e4c193841908364bf29aec9c526ba1e3a4e2c9c50efb1e1c76046b98efa0ff435c4eff81da0bc2631cc63267d3a4e2dd8538852b0a54143828b04e63bfa5e5c1170635275e3d3875892bf02b409f48df864e237a20ece931cc5105e2c984b902ba4aa2193c41d12be2714193841717951076367841c92bf1074369841d296a275c35b858d10ea0ff41fc895ea9831e046b554b782b6380212ac25505e5431607e90c48677044c19d49d7883a4d744eb54b5a6ba1de44eb54b181a204e2a50c7951d813b7674c8edd1d71527e056813ca62b4c54999546b85be080aa28c11311493ea687a8fa92671172e2e59582a4674eec0ad9232a87f1e1c3ab4fd988063f62a05d04d08194e1600d90d8a6bb106420d85c1293d212eac1884b09b14516a4c8e029fb31b4418e4f73880a4c627a8ce851aaa117c7454f4d9dce09f46b64f058b7e59226c3d38524212fb67ec8200939f090c1c549bb832a264e39b85348c0321ac7d592a28bf316a4a1744178ef6275a193c327082e26ec2f04327882e18042fc83270cf5182e1558254864f41842cf85e10eee0c9a20bc60b0832105c23f89929123141c71947bd8b6614c2082c8910f7a041248ec40b1d05230e30e943e8c17182ca58841908aa3a92305c8c30832105c5f682711b0e247415282ad1e4a182c78289cf1ea2102c7a64f518dca247437c86fb1ede45147a8460b882e361c48e84530c0217e433d8d871ee63db44618bed082e24741528f0b00ca0aac731803b0c460ab479282710c161bd47b791090fea215c360823f1ee20d4cabd4f739b0e230c5f68417123a0a947858065055a3c941558e6304e2114c300860b1f661f9c7d8910901223dbc7b9945120431b3c3a44fb385ba423a79fc2dd1f65373e2bc820a9b1f0bf4acd49cf939e528476149cf9b0e105c4e74d8788323a9a5f6c4191d4e114c30085f90d02105c48e49cf88ae3a6a4d2c2db1b9d24767a084571ed5244648e845d08ce118c79f490388aa116c6c348c397da230a454c03b115123fe2308d8e9187364c20c84171e8211647aa42f98b560fdc17c4607a816174220ec9cf0c0e17e4356935113490c9e20e89110832105c240832708fd0cee2008224864f1064752845322ce0c9c461833b065a408447f82a51ce90c9e057811711fe0c9c48153518d3a3ae24ddc6f911bf16d49ae441d91be26eca35841b083a4d442ea85d70b094d4620c93510a1151aea5884191d6611545e58ecc9377105c74c88df26a226ec22b8eb69377237c20c93511d5211844e285d110d626ec4d2535188324d44752472786c21c9a9a8cec12962116422986010bf21a0433d87bb04e21bec75d8d571d720ab415582a50c363a1c7318e75007601949a8946aa943114ca28c6010bf219ea5f6cbed0832105c6c184551b152fb62318bec9fcb3f947e34fd1845a08bc3d049af8b36126c9b248df91be27144d78bcb9fa23b024d7cbcb29623ad4a2889aea69f03646da4bcb93262f2c2b0934e9797271446fc9a52962237c43589bb8fa63eac9c1849926c9237e4c9859b0c0217e420c84170ba2173c29d85a50b4e16a44dd8bcb11be1204a50847e9797106420d949e93772f2c4dd48df939e53ec46f523b81b248ea265c4cb102d52ce0a98fc6a963105c74c4fd18bae17547e854ab8faa211c26b54a587e610325e5c41917955286057867c9fcb3f949b2549f8d9e12b29a7c417083a16749a784fb292b1c6c0a99492a69f105c20e934e9a37346c9b25451899a133ca494eb18e361a6406894f897db106420b845d1e75225601e94508e4f188401d88950e4d2c060ae815916092a1e5f68b0102b62a1a095c12b011111067d890670882098271ec69f1c5f16343ac4509a92a3ad2283c5071c5e142c75845078a12141c71e5499a93237f42668e0aa93313442678ea0a92b3adc22d8ea4a90b16742ed547d8d1a56743564665983634dc3328d02a8d70b74143823c9fb73f6c9b2514b80b209f48a551d380d2474aa32cc152123308439e8bfa85030a04848514b8dd2452aa2cc3b519ad514e1c18732a8931064ae054418ef633ea309c6130cd13ece326827300be3ecc847543f85ba08f26dec2dd1b790a760358041053a02daa1ac6331f5950be3c092a4a83b1a7480354138c9e196c1594727899a187c3935411aa860a441428e5aa8174134abe53ed82b649b49dd46b98d7221d2411c81f10464f863e98fab10924f060c68fb8a07300bc30d84249153188c4544f6180d200fc81c4f4d9ec23dd421c8f4ca76f52bc258539380ce02d29b4c02d26d1422e326908a9e9b3d3422a8f60912b225411f4ff780763fda9c0c64510e54dde8338442a6eb0d847a453739cc63cb470bc3651c2d4d8601d8240a6ab0ecc1da8a8c9e7b3cf4952534f8b3a13e29a3c5830afa13e2685cc570d4a342a77ad5e7259522a645484269de7))) (q (ReplayFast.packedGroup 6 0x26a419a894ca927180c306928f0e91437639781891f5a59ca732c77b13a526ae98490dd135617ec306872d12264c24a4995430b2a0eac1e095772cee103440f87d30402054cb3791750aba08c4a8e8fdb09a2255c1708e64acef0fac98c96569de71654118951d081a45d47ed881f0fa63f1c0a984d12cde3bcc1708956aaef1dec4ba89d31286599c192896aaa8743747a689ab12f255dc4c350dd8aba4372a49d4930c0617ec11982312bae19f4aa154938bf61834b3b872f2612244cb3d967d2926054c7d689ab2b5a25e2b3ed3092cee17ec306872f0b66004c7a6859d29a21cc4219567b8ef6274cb33896b064a0ca44a1964511b559deb2083e310c321844895309a612244cb3b878b27cd59e696887dea7cf180c306874d21a921864ab8013003e268443080f901be4f9ab3bd67712ea272cb3c83ed130d59e67ed869d134159de4ba83ab13960cd44ab9663127325e41d68986926f24e449b966387c6598a460c33d118159d61da8986ace73d344719492ace3238c70d566f846e08c48a0566d8972212ab35c1151f75598e11b8231070e52541c2541587e608dc118859b0ef65474a0a87ceac8308dc1189662a613244c4e9877b2612529440e88b52cd54c263bd8231136e261c92583b50e7a22e4b3696410fa64c244ab566d875623dc4c388db076659144a1566b936e492c4c356698f164e1ab33c5b725d5599640e8fa7116a555ab31c38502fe4be2b30c55b0bc14926a42859d24910f3e7348dbb05be0f3a6d7c3ed07de595caac895c879f0b746d741a39f8a0f3c0d1565f8686068aa1fc58d287d5476a8e840cacbb546c9dd5557a6ce555c9614963929e0c844b1565787e20fb448f56498da20c62b1cc1531f59556611982350802595a93fc5a90ec527062a5955892eb1e144e549078cf60aca482c4051fbd23b63c389c08f131e244e548e3920a238c4764905920a241c4ba4971846608d493f49518a4e15ba464d64911920cd446b48ebac7225c41dc88ea928f25444a3833512c92546190832b12a1596e45a87c706061d8a6f1c309060e378ab2cc5a70b9d267e352869f133d504616e8e6c9e9b50444bc48e791ce3d32b2bc113062d550e14a8942a8231c944d548e7851209cc6bc48e391ce058c471490782b2241a733d4112a8639e413b8e66acab06548505653875a55fab27c6090bf60f9cb26c6ad13cd5926199833d12a159160558a44aaff4b44abf564387e20fcc49a56418b5a1dec95292d111713fd61a18ff4ac7f0fcc3bd8fc5a5463f144e2490582b6057448255338b5e0664a99563d9a8e387c22c8e1cac770654ab3509f8a5e14c439b8195213d58e61d683b511cd58d6009801f01e958ce11982352b421bd418c4e6985be0b6c73444e589ca12a2b18ce5d04e639c21d1c3ad074558be3a295b2aaef0eb4abb562d814a091415756258da21dd2b11c06f00ee459a6c0c9031b0103ce00a800d01e5581600a800d2c0958762cc80d922e9585e2c987fcac2b100485a4cf9917222f43e987e3040604b49b34c7f87e60fbc67c945118fd584e0cc85451b6d21d635b8874ac2304548c4560b8802044c10f56078802566a870c8f30962065435b90e0ac0b16e4161810d0441580e3139000abef169caac55f3898606cc29955f18e8a1d0c30755e78b1e4ec2af0d185002247da822c5ab208957062d485890ef21e9e3d392a2a6df1e049b755bf888a407aaddc2c501ce04749604105820a1af25f6c6e128711f3e5f694a483bb07743e7840cab73045caf255b79f4e3e5aad9c5bd0ed956761f9859b0ef656aaacdc5b9216a0c9c111553387e254cc10b4fcb8fa63eac7e38fcb0ead4dbe1f98212909716540b1884a8dab1b6c36a860e84c300b413b805926de0982175c2e705d60f82abdc6510e2a183aabac6c10e161f9c44b8740aadb029c04d8024aac7440c86f555b84fa44229ccc0c5008a0c9a904c4632411461e11287c587aa08323b2c2c527323faa095c64f230d015634686590c1d00a602a802902550d261f985ad0eca146a0a2c14507220d243e281a4aab316242e648a39f8e228c9c14faf8b82124436a84b2864f0c9c7d7493b864e24ea5b9c32716e536861938da0921b0c9c4864d75864e35d28d7c327235d516e193945aaa9f0c9cb204867864e219aa9ac3272ac5521e1939486aa2b0c9ca8a42c3864e0b0aa81c3272a051b6619386d88daf0c9c36b50ad864e42b24cec32713391b1619386c4a93b0c9ca4e53df864e4f7a8a9c32722a542ce19390b282330c9c08c51c1864e4702a39c32728e54f1619393c4a49f0c9c927534d864e4d32946c32725194a9e19392a6a7b70c9c9ed5323864e4c8a807c327201d40461939010a52f0c9c94b5279864e49e281ac327206941de1939076a1130c9c844460f864e183a012c32700494e062089380a443010c23784328c2718f4309460b8082182a51eca3d244140ce276903293af16342d489d6a553164c9545525808610c2046c02d00ae0232a91c8252a3f0eb4abe55118d6a42e427d5501864e2914adc4c67876a319aa7fc03f00d2051c0de9177031d53f632a82a526a54da602c9368a9ef419c21d5377a6ee4a02a73d62f103d53962cd9174a6ef4ddc3f354e3807e01a40ef80b48e8f17cc3a354df874e14b425854db8b1e3f4c10154d587723ea2a68c4bb0aaa) (q (ReplayFast.packedGroup 6 0x3a64017825d1bae01cc81e88991d7e141443242818556355c14f8e7500b20aa474382711d6a25e44cd8e9880ab18ac1188e991d6a1794155829f0552355c73a8e8708c600bc9a487b10f5e3ffc7d8895d05023aec75f870d00aa3ae430d903923521324a298e008bcb17947fe8e748bcb3ad474c91f11aae118c90c8e0100b209f48aa8a3d0f5e17947d8805f12ba375c2558eba8f3f0174060879e93cf373c11149cb807e3d8401281490a6526ae0f295e0934f01c428149a1892642fa4cec8c305ba47aa4cdc04f23f5262e0a183948f8b088410f85790f89260e02b81cd21f64d2a4bfc02f08c645324bcc463244d06f6008800d037900ce145803292e34a8c57b496587e616a4a944961903a207c7d387d31f2e0724100490388ba240a46bc67711ad257602c955a846f08dcabd4957807e474a4a2c5bf2be524fe201962492731674a6849378c464d8249ac627217524862d892fa923f0f74a39460b8c56182a3c1c7831c79246e077949c87430eb41d049178b762672187c17b061d24068158f6291f70f945b948f58d8a3682472c6251a2d235e1e0946c919b1dec8f148cb869a4c4a24fd3f7093d231631291ec91830f048b947918b7a57c43b845738976155cadf4355a8161732181c3d5271d0bfe6f18df1060a3c720c2c18512ae08d4118830313ce0bd47d083e712f20344489837712d60fbc46680d1046608c49c187d10fb622cc7dc835706c21f1c17f8e5a860706144ab830307aa08d411882f101a21a641aa896b0652236a1aac23504623bfc68d891286070d542b9896b046a08c477f83028ae71a641aa85731fbe0f9c1814573846e08d44b0857307c20f9c480435586aa1e444b2833d11951e46194832b11ad0d5611882351dfe52cc48983e312f20d54195965313050d5611882351dfe244cb29895c86070fbc4898699046608c49b28fdb114e22c41d587ab2cc63f1c4bc835506be1f1c17f83031dd21bdc77245739196102606c8d1a84f70eaca01418592ae18242fd823304f615cc204891307ce279c34c86ad1b5223144538fa7116a061447d9557122e23920c2c3ab077208dc118897925f206141c244098ae6102400982350462007c0fe88eb07c653d22b9c57303fa102400982350462007c3c883d529e91e462b98409046608d411883190da6166c3c8869926ca22c43d5938301a20bc41f1897924aa230447a4791846a08cc18c81fd06ee004c011823105ea3e84068818912f24e0c3ed88b31f721c6c3c890cc8ae7180c2fd860d046e244c1f391c10c1217ec48983e713ce1ab46d48699080215cc4728921123e2a2c463c59711f9102611a82311dfe244c11889cb2a8608c4aac957f123d09ee4ab8233046209ec2049559126a231c6d4964312720eacb22891b126e2514b3c95a52aad24e611890c5081924d611882351dfe244a494c40307c1233600980190046007c8ba94930b1e266a463c231046a102477f955904664b44a5989ab0fbe0f541f1831712f203f4b298daf12fd102613d8231081224a448988c7075655fc466833d1305231e30185fb046608c449a833d2bae231a49ac6030bf608cc11895d7127d24a611882352ae60bc41ea897091c30f04b20440987ce279c30485fb0d5a0f9c4f3869904f636a420485730756590449c457384664ce4a5f881f134e3eac95e44099b521a6420489d307e62384206857311fb528c40f48e1846608d41f9840d103a207c45a8fab0ec61adc18c8401257a2482204cda90d320eac20488fd1252238445c8fab118924a66d488fd0b5216b448b892b125224be2cf9266922f08d480b48fd928a24d4200963291c308cc11a87630d6e505418c48c58eb2165c4d0427b846a0ce419b88fd11ae36a4470827b202e231247ec231046a3bfcaac8339122e23f44978da91356590c968892b103e26a448f4917846208d477f929d04f608c44c589172a874ce4862d2d1103d3bfe1f38efe93170ecc4c5427b867208cc11890c5297e0f541d583b304f60a1c4f3829513061bec77454bfacca4ce2862c233046a0c6418b86b721894efe9df9366a96718242fd964c92ff247cafe897e9bbb0d0cae54dd1ac5237741838dd0920f180c2fd8233046202ac2b38906a92716648ba54818ace1782139c27305163c62522c6030bf6568452280af0cf50e8e39b83a286d30eb41a18368a82b10044984da9846608d46d45309888a558a964c55b20c143762ae94be9de716641004da9880659224d4c78707661032482d5a50bf1238e2a1939c90c336a4a0643778026008c98489ab06ee15540c5886111c615547a685fb0c1a1cb470548618bf64c241bb860d0aaa1cb44d580230026062cb37886086ef26ac9848377120a45dc4d449cbacea23da4d4c5fb0026008c306823103165202482c37713564c2447585fb0026008c306872f03123eb47a6967086ef26ac98489130bf6004c011860d25364374489930913564a6c48283eb06ee16cc4e587710f1626a47ef49cb87da0fcc4c5490587561034a8e881f0e361f4c7e381531f5a59ccb378905277623da4cac71b2c71253696485d8920b2654421894c86ef524c94d89ab2612244c2fd80130046183486e83ab046e08c41bb89a9120a595c206951d103e1c6c3e994b3071926a61f189cb066a255a1bbc3ab0f1a274c1f9941507c60ddc1bc8ef31f5a) (ReplayFast.packedGroup 6 0x1a744d74dcf888a438228bc9890b5e105420881a10a2e21344e08dbb8b2e268a6d7c56711f2156c2b08daf137216bc4d684150826585a6d7c55b1b5e16bc4dc4daf909a14ec4dc84150822066428b4dab8b7e49ba130c39d04c136a62e094c69b43091c33a82b89aeb1e1ca9d4d418e5208ca68bc5a10a06140265cd0d1285d25c64b88af296e73e9c45a93be968f272c596cffb26fd2be62cb87791459270620984150ff907fea8d81fe8aeb152c95192a9116215d442489c095ef3a0c74584571d092b2ea02875695670ed41d68aba94d334042a48d20948b01cc44c4a3d82d2245a1acd5c71999024613a8090831701141ac818a93a7173c2d485ab17a1272e2c58a2c938f189434049b78596033a4cfc38b246207ea0c4c0250312063c07395e293370d0c959498b88063faa4c3cdfb12ff25fc4c38a6902c62b2a4c3c15902ba2d1a4bfcb2d1566056c65c497986ca25d6a67823e92d704cca74429f851608fa009c013053d258e00989ca8f23004c3c8494f80264e624a3c0132c09250e009956c8dab004c36a493b802657c2498c0132c0d246e009959a922f004c843432780260c9a489c013127523ee00988fa91eb004c47a402180260082483c0131ae923de00991ae90cf004c43348ed802654d2475c013290d2386009944891b7004ca8a42c380260b0a46ac0132a051b6600986d88daf004c36b48c9802642b2418c013122d1b1600986c48fe3004c48d478980264f7a3b5c01322a51abe00990b28233004c08c460f80264f12306c013254d182600993da8c07004c99145fb8026403a281c01320210dde009929685b7004c9464235802640d2119c0130c1d00960098024846301848894209840e08241ea81858af2088a009c185002625d447683770047167c40a40138046004a0c2c0131cca008e1978184803f00dc4c5401385b6140c00980230b8e08d41188eff2ab2007c2fd40238026140c10885c70f12236a009c50304220b6c00980230f12238446a4023846a08c477f955912c5004e28182db002608d41188eff2ab2251c2cf88151cca0614aac801f864225aa00cd0e70ad9004e4a182db0a0616e42cf91790bbe1ddc0c282d31192004c30183d5041607b4304401385b6167c28185b90bbe1ddc0c282d30026008c00f801922ee183200cc94305b6167c28185b90bbe1ddc0c282d3119245e41198013003208c43578679016a15b415793f7078d1abe4a182db0a06167c2dc85df0eee061416991790466004c00c80230462007c15993710e62183607a8fbe8c1308cc00c823105620abc33c913b22f1180e2dc82330462088c84a8af903ca0aba2fdc94f0f0e0612281c50312860b6c47582350462183477f86090bf608cc30182b30ed61abc4a389750806061418b8e690266267c6dd476ba426568411a82310c1a3bfc30485fb0026006400f83c72a9e1dac98046038a06250c16d88eb0fe208d4118860d1dfe18242fd86030d9e20c43598702906308c43bb86fb030a3ae416e8e628c0718242fd86af12ea180a3f8c2350462183477f80130032007c2cf8815128e100caa783c714891836306859f0fe22054b2747f18fe22322306c8ed106218343f8cda90fe1183630485fb0d5e180e3ca88f68a0723ac4a182db0c0617ec11980130c1a08c448989070a061cbc49885a11f3a4bc40bc86a7202a0f54b1a80ab05661d3433c86f908661dd42bf85009263250c16d88eb1226241c6d487771262061416987f09263250c16d88eb1226241c2818f4d0bf618343978777038608cc118812901560acc37c86fb046608c40c289311e363be46d58f91005a44e2498c2312821241eb2787950b3e23244839290922717ec30685030e5e24c435393e7126240542fd86090d5e244a498c5031e9a17ec306872f257223b476d491392ea23de1188ed71cde0b740c248eb92860b6c47585031262399447b898718ce274a475c2db130e180c30687491d7e17ec3978e650466006401188eb12f23b6c489878f125e07024bcc5fb0c1a1cbc7a689310d4e274ca1589b6922739fc1ce8e3a91d708cc00c802311d606dc1e3957885b7244c4bc837712fe0b6c0c283210f1e36a44b542db84620b6a4bfc97906ee08c43ca82da92f30ddc47648db91c2236a16dce6f030a0b6c16e8d1a913716742b6483185a606123c4c777113620c49c387889257006c9c348e18666061244dc78712551e2630486030bf618343c4878528c5219634e8fda84e709cc73748318f0e271a3d3c58d0f4d186e0ca952e8bcb159c830450387ca238227bc24727b910b60e781cb1ab10e0e02584fe853f403c80d428184c6573a12ec42d268d01e67fe8d4080ab0934486402f80f200bc75e825d07060a042778054850311b427b425d9336380474c803900f209c4155829f055200bc6ab8e751d0e3af402a847121d638c412e8dd700e612ac44c8ebb0a0a226a03cd1f11aae18ac8ff8eb50502480c70081d30a0601e403980771cea1a5c09e81f304fa2772281d1f11aae0a049018e01005618ac8ff8eb513363a6402a84631d7a41c441887b70bca09f428145e59d6a355c700915500b2483c73a42818c5647c46ab91ff1d6a3a1c14981d70502266c74c80551d7a25fc02c85038a0639d2140c07300ee1a5c09e81f913b900be155829f0552355c73a8e87050211c48758e311336)))) (q (q (ReplayFast.packedGroup 6 0x3be62a589ac90031d843b187370d6e20024c4c7790eba0d249fb89890f1e0f1c1da8e949b5716fc25d8171030626d49928603004a112c6d549b58b7e12ec2d08221230e45443014995932a26d44924ee987ce49a24e6c5bf135e08844e691869c7b168425d8e3c9dcb060435749b58b1a105420987790b5247124cac9b5132938f62ab84fc939b038c3014995937227544928995139a24cca3888dc939b24943c389331ee623e44e6897b0772181c4c449cd880a0cf49c289cc8ee31dc43ba86cf0f2936ee26181b302de466a4cac5ab132926d64da89249b5f36bc3ac49b59b76105420985a7221d1f164d787c487a3135483a83d09363103c20986a509422104457878706cd26be08681070049087e2008119043d265620a84130b1a443a4c7c58d0f0e17324c1c503226914de0368f4f0a6d24c63c0840c924b0d244e1491988ce260a484c08503b92346a70867a86930d244d148458aee20f628593bc8a2b180c7da443f8b3626521a4c49b139a0d2421f928e89af1e2c2db86cf21aa4e5c2ec90a30cba4bb21a4c3490b3a10fc8304349869226b2234c3e72032039c10580ef12610d26234843f212a135c2c8859f08d20d2448a89d51e3657a428a44d7869226c4234843f22f10d2623489ad0692084421f8f1b1df10d261a4899109ae0d2442244d7abd22342234c9d508d226b441e84d691a314fc4dc48459322153447c483d8b3e0d244c8854d0a7e23e493389b889af10fc2f08777126624542c883f3087e105420985b1102e15dc48c89af0fa2065447c83ab22d63bca234c9d5087e135c492846925762422234c5b10692263c20784150822104c2cc8921102e1ff446887d1107a1f7c101936701a203f409c807d08d1135e2c889d5081e105420989330b62205c3e88845114e135426b871b02a626d42cf877b25464f944bd49b5887e0d2420789152b064ccc4bd8e9b1202256221fc43f13aa38f448a89b51dd24e1c2cc8ee512660fc44dc85af0aee06844c44f1b92422372774c49b0f162732772c43f13aa15542ae853b136238f601189b589362732426c1952c2114564dc85ad082a104420989890e7a14543fe884c887f26d421f85551372262441fc75d107d26d63ae855d0e963afc4dc873d1311256e218842f001a3d3a21fc77b07e614ec2cb89ad081e10544ad88f9122a3f142cf897b27ca054c4c484d7087e2a2a4d8c95b122926be20a84130b2e4b7499c499980da02d224dc40f0826126a4c6c16911b5213e0ae81dc8a2f156c1b1c78d0bc10d264d7834928e20d8a1a4c517069224ca28dc44511250d264ea83632c2206541a4855b131226e42d6851b109e1dec45e924a86930d8cb088195022a59ac44986b7088a1054208898913721cf41a4449b8b2e1a743c2849a92df167c1f39019129e082a4b3c60312a710ac98f483f8e961cf475f436386c615844b38953135a1dec1f985670ab614ec20784150826164c4dc88f9122a16b47e2859f12f64f940a9883f09ad254e28b89ad0b2624cc4ea89150b3e263440a8777139a254c4d149678ace158429d895b935a26d447c4953881e104c34e849b89364fc21b1c5171266145c77c88dd06c64a6c4d1937f12a61f6c45989b1270e27524a9c77713320ccc19489530f1625bc3aa895a92a71e344b38b6b12a50d8e8dd85171df23c6c71e83630a2e24cc4dc8ee911f125b62bd901e86c70fcc3bd8333082a104c2d688170fa220744538fc72706103419487570eb203441b1896d0d3225647ee897a9c7b38f428b8ef90b5a1054209859b102e1f449bf89a29c7b26e43bd83f31c7a3c7477289ac9e3b145c77c4f1b8a2e166c2c9890922f2249271ec5171c7a166c77c4e3d8a2e38f477cc93322f2245271ece3d132b1dec1f987cf132a5472774d095035e378e2bd95be9b5f22bc42084a0936b166c207841502b652ac9dd49af8a2e24ca4ccc40f082626ba4c6c5b90b3e177a490c40f08264dfc2cc923a8a371054208873d0a35246620a8413102e1f449dd89148aef105420985770fca085a28bc5171bc51f8e6e780fd0432496c3f18737117a552c400c4451002537228bc9190a2e16c44ea45178a2e24644908daf082a104c2cd88170ffa1f443ef8fc720a22664ab3898c9333103c20881c9038a3a6c753846f1ab124663bb8517082a104c3c589190b360fc44cc88170ffa1f4440e87df1f8e4ce40e3821693330fc42d78ee5135a38f4a8e840d1fb61c6c40f87d31f8e054c7d689b50d3a2662772d65d1c7b0ed44c449198b6e36bc48a890b8b3e176a477c93b09fa18cc98f45179b5e145c2f048d3815a07ca28bc51711a624646d790610afa15ec3c689b9088a537486f88930df21b2caec84870086178c2fb874891a724646d790610b3e161c2be857b0eee1e2c71e875711621eac73288ef1332242c9bf938311a639a6068895e9ccb53743b390de9c7b16d439889b111621eac4908e65135924666d790610b3e161c2da87310eee105420985af102e1f4445387571c7a24643c589b1939a4fc44d1491993622464732c4d11f8d38f62098daf20c2161c20a85af0ffa1f7c45c83f12b15145e28b89219b5e41842cf89148a2f145c4dc8daf253611142da859b1b5e105420884131ece4b24449857b214603f486f85310ece06544ea85b1232e24826f8c69d26c9378e6d785e0935f) (q (ReplayFast.packedGroup 6 0x264452c8b63178e599c4c48d351a2603643998cec91bb4f8c0c9897b02462372499c59b0ef633e49de49138f161b3c86b87052b6a428c33c8a44911b1b2430646bd8d6a3af22f5d5872671064e4c881930bd6296435e8b611786030c1f88cc719d20eb444687770ef6400c697488dac3a344235ec58d0f0e2f1c7e9888327062d8a2f5ca5906522c9464f8b910b361e1c44b419394b225f46968a5907ce4f8c2f5899111ba1af419b888d22b2268c3c3858d0da61e3c5e381930b9e1e1c2c683e710d221ac7d38fab043250fc3ac80fd0be21a6418d93c327ba486c37f419387ce0b140bb81930782090ca878fd712260e12446c9a30f0e2ddc60b8c0315f221a44388825081a55945fb46bd858a100c36883e11fd636a438a95528bd7264446e8a59065222341998933067a0cdc6958bc5182616343c383f10b564e8469985eb199233dc1d68acb12624cac35e881c8b0305dc4e7421fa6fe3fec57c411988020b141f38c3113ce087c08c82c30b0208924f3c1a902d2279a446c329067a3282091c2db0da6048c44692c49ad717dc8bd4cef808607ea493cd7123e9223614082da90bb158ca4246bd916a18642fc87630e16190c34486bd111222344c0885d045a249c1cd874098630f9caef4bc981ce15ec46d82c302a117c666587251a41123e24785f08f471e8c2f849d588064e124e1c58d0b9e3fe41b349c18fa63e8a4dcc69d0d3e312a146c0bb0519237646e8ade93631a8c42dc6bd1116216a4cbc3b9199523e61218fa091bb4f8c47c89971312264447c93e3132e2f1c46e8d34935b054401249a387e60fc45e44997acce25ea4cad14f0e2a554c7f54991a00a4f8a234c59f08d126263bd8d348f3f1e14698400380061e7a451c0031145002e001800a8f2f000c3cb40078006001a42dc00310b517c600185f09303000c8924873800621ca3d1c0030f451e6e001879a92fb0ccc62f497b94b20cf4698497388e21c124b3ca451f2925660ad933a92a71e2c86c49258dc246fc25f876a9247485c3ce907a91f334b447c892314b20ccc49293e28dbb0b1420085c5127e1b741f087150e9924963aa8c5e9247248c1998a589247296447c8925124524ce19e8c5c924b049420087870b1a4e8419e8c5d1a660b148118d6a9247296419e8a5906523282490c4932a1123f6a1b874c91f334b452c93e311f22f1c47e93a0922b0ed4a1348fd95be1b443c383f10b56100c47e943901fa08647d3881d138a4e1466548fd880616343c383f10b56173c1998871104a4e144e28c3091f31e1c8ac8bc711f22b842c685cf10d221c441293392aca2b0247ccbc70f0e456446e858d0b9e21a47d3939f19dd23766338cec919f16843ec4897a9b6220e09694ac90c3210c6894845832e33b2403c47309610616a788fc3257e05dc2bd80e7058606141ed815111b50e7e3ef87e10f4220441cf47c1a00e1ba4a60439b87fe3e9c45a839b0f8d1dc62cd87d1114e1cfea3593648e6716641ff94932772080a2f5c3e704864f74162950f1fae05dc1e0838b070a0f6c1a5834d0c5a26049a6924e8827245caee4003882617aca3888dd0006268a2f5c5eb1265000e49080028ccf02ac09c45ef8c521b522f5c003124a163c2d585eb13823f322f6c0ab03ed104e20989d4882b14ecae44413924a16a42f580030b1e105420993211f9917ae3c389248bcf12ecae14577834216bc949454f87e245d21a4c4c128cd000e1a480031385136e2e08770893b0f9c076820e8937026401242278b7e180c113446d91fa27121d3c861074d000e00189148823113c80f440f9f3a0f5498c41738b4206d4301850312a5000e4ca85ed0006103c47c85a10a76153c2a289d5132226e40b984bb0b7a24cc88588a51b564c944b3440f9df223e20b9c7870b1a105420985ab07e2205c2bb881d039e4ce2019c5ab0b1a00263c385ce8007000c4d189ad202a4bc4068858d1245000e2c687870006054c0bb897b081e105439292a320ea136a001c9950bda268c24d87870a7a152426481c30b1a103c0048003082a17ac2098807115a22bc4238841108a136c0b9816506a61ad47508411242a39b4019849c82e717bc20785eb0bce1efc3e0889710fa1cfc3338ebf08221c340b996031d3905ce319843702e61cca208c40f08223abc750846d1d9d21162688e00900f132400185eb0bce10441b3875725461c6c26894991bfe48546fb824110ae21f43338e0508db11b482045ed8b1a26542d4877912e626e429e8845100e233c2f68882919f16344dc8845119e405497880d1124726c44ac48cf937214f44d64883932e248c467830386063e72422c54511f1201e20a8413100e0ffc42245ed8ef20fcc2d4858d067a10542f585e70bda104c40b87fd10d2229c45c832915f21d643b183330d7a220c897497393121de42d4858d082a104c4b986a70e361d5c40b88a692e726243bc89950a7626b42a48f1b035e4c641f58f4d1e9e11142c6897312fa3d9e3928f63875a2b2a7a7c7790b52105420985350e6e1d84b0b88b896f303140f98b79007a00927a6d31b035e05dc95f871303e603144a189909e3714ec78d8fc30af215ec49987790b52163420a841307fe1ff445c87df279d3c6e3bc85a90b1a105420988171e353c760bb8713257e245c0d8809303e53c6e45392a312f526264ca88f91312) (ReplayFast.packedGroup 6 0x1c4449e92cd01fd01ee9e183e70b4205e410780e704261a9c2ab871302ca1ca44a1844b127a223c03d48f390de155c9e185a100720f9c4798a0d27ee426c10581890896282c4f78a4107e2271440e89bb14bd23ce609886f842a00e4437855f2636282c52f8a4d14a6111452f899311e5294e52f81951822559a526c445042a00e4437931b0abe23cc39b893d224e0592479ca0b21c60654479416587ce05dc3898164948715ec8f9486f8b1a152c2baca5f0b521734438882513de12165458a48842b0f9c10a8f9d042a03f42e3878f007212142ba886e945b29049518a5490df1ad476d860f94aa1c945204215842a01cc1f3860f10dd242698f90b91c7921be01c854b0b8e1e3c24287b78ae23b32242c445042b00e410a84850f6e21bc97293c3119f4a1c353486f8b8e1e3c9978ecc8aeb171c3c780390b1a4cbc2ba87968f6f1edc242c0fd0072163429d848518061e5e9888a0a8aeb240478d8ea314a6295c20f8a4c890b14ec10a80fd0b8e00e42c685710976233c664886f0e6e3a4a10ac0fd07ce15d43cb8909042a4b942d0817927861a9c10790b901ce084c29a42158072085478281af148630c426084c30a6a039c3a48943090908565068a0b145a1cdc29a8195042a304652a87df1f5635c2521cf050af61f62516d25b14bd24262ba87b780720f9c48487b700de183a3dbc4bb203d1e5e2ba84530b8e1e3c01c8505145a039c07787b70f2e1c4c1098b78890b17cc328843709091e5e9fb85c70f1e00e43cb4a2da57e359c484c5c70f1e1e5e766854b8a9629522bac0fd007214ec2ab855f0bd2290c43789090aea28b42dd8796921303f429d80390aae17a4521886f01ce114c2e3878f07ce14143db820b199215ec2bc952e90df00e40ca890918211ede4a788eb1d6638fc03380711ac63a04326908b10de20ec74a87b706f64da47374a4387ce34cc103457593e2295c521815d0ae934ce2ab8d330abe14ec01c81530aea2904ae08a548aeb27c452b8575148534ce1f382070072155c2f4853b01fa1f642bd85791a66332439b8539032a30466088a0a9a6705bc7724cc9a6de297a2a5c54b13dd24069ec89009213039c48449d193a22b241d68abc998f1abc2618bf58952407a4e8c3b5077232da4c8c15d0ae924862a485d0921303bc30140cf8afa033a24fc2c5093d1efe26087188f2f407c29c853b0e6e4dba30dc4a90a71127e1f3928289370f04121809925e500ce45888490065084e0d88d328423563c4534165841e03fe073899080732484108803901fe4fdc24d816515da4d0467d416595da152c69440ff8b1a0fc42d580ff0b9a21c44128aed138a334a07fc3f107ce14ec07f85a121364f0c105818907e216ac5768cd30b76113c1dc93af24dd03fe6638aec8073248410883e703fa171c0e18f9d1862126c10983531f8605dc38992bf0f1e15ec2bc80e71c1a009402981b11c7e050c30d853b0abe4c4424f80ff1d4600e40b287bf13a21e5a30dc1b10a6201b40f9449b8b123d32109c9210422084c2d583e71f3a34a43d38cd2842714ec24d421192423e8c30d858d29e24fdc1ff85ab0b8e084498885cd0426411c6db80fd10d21cdc35b819522c643fc5fa4211842214ec7c8461b87fe0f9c30d85870b12162c3ec820b01ce054c68684bb261a140c2278fad0a762b4c6618cfd0772242230dc3ff07ce16ec66484bb0b42426c9e1820b0312113c7d6853b0426186c6db4cc98b760ffc2d585c7145a33242e682131b6e21a439b819527a243fc29c4cc98b76084429d93d119913eb62dd901f261614ba7d1c58d1242070c1ff85ab0a0a3e8c29d93110b9a411c080886910d621c47d5882512f53e8e61882111f232fd4664c86913a52fd62dd85ab27a226ec2bd84c3089e3322479c5350e6e496c07e88f2945b0f9c2bd84c30fb2082c077818e89370ca461883e71f3a16ac2e7886910d621c419b8fa71f5620947cb9339032a0eac69581f9145a31d45fa95bb093528b695183ad19cd25ee45a93bd1f4e3e5ca1f875926721c2c30c9565000d24864908bd1124228b44bd93f72c6e3d3c9d88871104a2a045458baa92f70fcc5dd897b150227145cf492198262482663ccd31a5227142a5932c924328b46638921078e171c3c78e9515760ed465a4cc7945a171c1a983c706a61e3c35a8e951db60ee46634c1387ce426c9e186af18253d3e2c4858b17653d362c58d0e9e37163498c83eb263606bc2df8c311e3528b61f38f9d18062f445dd8bc10b1628b443588711f5620941f992a30eae24c45cf871b066e0eac2c08b7a9e3736ec7e18177257e15ec0738b79004a14ec039952f04253be63928bb29c0b113c29a4dab8e4a2e7a6b8d2a3148113de16285bd08061b4449f87430e8a515430684f711e934ce0d580249a5f112c2404d2b835605a40fa4d118abe00944a192e099d3430c0d894569993009407387d8998f1c9456b4c9f8762597a609d3c3136924866dd94f111aa1abc0da860320ee248250ac3ad1429300e6188bf7a6320f6c98d81af0236236c4c692cc97870f9c94c4b91a6320f6c0d7928911a92dde255870096c316ac3d6904495f3099415949e7802e00340c749cf9b8a04b46f549a3a2e234b24c8c0ef004925f60d290e5001525ee82689ca832729640c9897c91bb34cc92b8cea8327064c9f1897b11ba))) (q (ReplayFast.packedGroup 6 0x56d42498213002613ec024902705e109a647983b70b1a09a21dbc6cf0b760b1449f84030e861d14a2a830d91ea18345064269807223cc08186cf0eba191c2f489c51d761edc3a1874511ea18345068eb904d20f1473a8e8728d20edc1d6830d29591ede367853b097616ec8828da90a5e1edc1ea83dd005f03f4a8b82f1204e52b40178e991d6e11845d847b7836212ec2dd84b32b6a124c109801309f6010c0248eee8c8f24143db85e90976171c3c7858d0c8e156486d893d0e6e3322482c7b70a7617a425d89e91aca436c39b88f30eaa00e48e589fb1482241452f49e98a7624f63db85e911e600e42e3878f0c8e16ec0d7926f089a12ec86d87370eaa472c41689e92b2e1d2438a9289127a1c0c34c8a130d5e589cb164a138b76414c25983d507ba4f1c9a3493d89564c6a3dbc8f30d9e50343a2874311ea00e4452811b024217a43db8a15127a15642fd8a0d078a284a49ec93d1477149c8854a1591e61b3ca0687450e8623d401c88a5023604842f487b7141a0f144fc853b0bf6284e0fd8d7f2b3e0bd2506c6750e0127161948c728bd317a4760497b8abe25ea2f4c8f30b8e1e3c50a89c50bd214ec093932e938b171c50a88f30f1e2714093855f0205049e36794dd0926160c2dd84451f2a12c486f94570e861d1449d806f0c1a19cc8b68126938b1ad44e28a0d14a617444358fab142629324e2c6cf0b760b1449f84030e861d14a2a88f50c1a091c33a89c4942b171c3c78f730205284e19492a318e528369738fbd081a207c7d58cff254632ea4fcc8cf1d0d27d62e7886b10e220942f549e98b1a27a42d48f3c93d3472c4fa89f913d2587419483b717d527a66498cdf13d230224fcc32918e927d65958b37161a2d0c4f4c25b0741271617a92170c7126ee7528eb708ae117c74c80431aad264608d8f129303010c88649378946482a498d20d05e924a61ea91da906f010c02681f28fb30f5417845efab7e130422285350bde3f84a2b45efab7e13042c1857b114a331c05385ee8dfb0eb47fa42419ea2010c57b41898b760622107c9f513f227a40ac8a3e80730f9c1208039097616849e1855902f215d410780e7042656fa319c3c1290513de24384810c5210da029c2c5125100e601c82411ee6014c2de83e711e613dc36788370bd205dc37e45e98bd218cc2d587d90b9920de29d897b265d17be22294dd295217bc24347d990d63eac51646d58daa285450946d5876e0ecc51d454b9afa09f477d424184824fdc081424180a6152c01c82410bd2260436a89c512611b5652a8a41132227ba120c8370b8e26043ec857108a643fc029854b0bd200e42de85050f2a282c71f86471d66018c21e883510ae26ec3a1824112761b547ca424186a60b4c308824f1cde090449b802d1d4611e46b149bb8b8e00e42de84db0a720fac2bd8583267e03f490f4981906e442c01c493d878e233c744488b85ee0bd40259076906f222c29380530a96065401c893d0bd2171c41b84da927b00e444585270b8e101426d488b80a6152c75a483787d6431a3ecc5c700a6152c3ec47f18d9e428a3ecc7951ee91aee1f3820a885316acb074189a20614e20b2c34f2599040e46783c71d0d014e01c85bd07ce040c2d093c300a6156497281790d4e15d4214820f01ce084c882926f2176112c0b24053807216f408184bb0b4216149e1875d07ce171c28293f72136082c3ec818900a6124422786470f2a1b9436784f7078e233c7478e850c8a110c41b888b0d761a2474686ab0df60bb449d87f10a5e155c8198af7142d191e46795da820700e42de83e7020614ec506858d0c8e3dcc27b893d0d9e25ec52992e71376173c2d58bb092f71114674493d8072191c0bb8a0d07ce25ea37ed385003624f2323c58d141a040c01c83e70dfa191cb1b84f70b56233c4dd85ce8c8f1bf44678039141a1edc20286fd0d6a1b943ae85c716d61b3c26d94cd078e1d0c3a288f50c223cb47948f2b1df61a24323822b0d7622244c0871f0e3a331237eca0d00721b3c9c2801b126256ccb1783db07561d0c30688f529a61bf2529c549149b0ca464d4a0d8072171c9d0888e941336ac5e04a05867a0ca45ca4a03867a307a447c33d0c0f0ca4656410380720f9c44786070756280c47984f70b1a28145049311020632041d68c7294130ca45cb4a0580364e140bb90d507b64722501c607111e00e42c688f3119e271636785c700364e1476686ff07d643fc63194688c0f223c01c83e70c0e13dc2e889bb90e2209419489ba8dff1b3c86a962f0e86183447a86750dfd26ee99c8b9693270f1c7484607867a181c67b497b80361b3c9c2893da1aa58bc1ed874311ea093c6b7838c9263006c367938521aa3a54b1783dd0e860f2c30688f891e7171ca5048cf95662b1c1dc8cb4911f00e47b98b6b265a0ca46408a8b155921be64083b515591ede20286a90d5624ec3c886f728191e5e1f9886910e2559441289308e232a2c1d689e28c6728245028f671405085607e8dce80f703fc3ec403980f608549e180390aeb233c972403980f600e46b2858d0ae9085603d821500721634282932f0c66070c98d8a0d0f2e1734434886b10e23e9c7d588251416297cab3805d116a25ec9614633a65e171c3c787b680f708541f3886f0b424f0c2ab88f325ca05e43538633041e039c109807b2172) (q (ReplayFast.packedGroup 6 0xe961da83a4a24b0cac52e4a358f862e5a513ca2714692e565ca833516f9444e1908ca2a21f0c8458d51059ba2328a87fd555281943ee5b58a0a99070ca46574c4398860c8464150e5a9e248d4103857902de26bc86950e38e7a3102870c3df07b20e2286dc71b287d146639e8518a1a708846a18134a1a3044caa3960a812f044404b8138a17f044485f50c987fe584a863d24b1755291e3b8890f07360b649b24961948e0ccc61c491587e224523f8c58f0b560fc44b085cd06aa1fc46db50c58b1a173a861c0af027d42fe04b813ca173410c945831a8dbf057c0aa80028d9b1b3436f50b38d4a2e22856c1172349427e1628efea1370dd42e74bf1865e2fc2845c3351625421e1b38b1292c3421c4b093390fa2073cadb50879f32258483ac1d5267141c619a8b8a96672c4419a8b32a0db00f405c5053a85e0eec8644a15822e2852789c1170da63c4c18d82a30e093c4e08b86d31e2541462c5960ca09b04ec09e803d01f11ffe2a487a686b71a9499980df0fa21f5ca7c87c70ffe0d6a822c0a1056540e606d80d9163540d61918b8a89e3036c27850338d5650a2763c3fb1a7310a456cc3090d6e03f41828d38959f3aec1838e7493af0c1c76349b3959e107c56c44b5ac8e12d23f8c1c72369004e25d86cf0b761114a6e89b30fe23e5400947f980b61fe22bbc3f70aed104e0088412931b05d44c649618b1e25820d1c3b9034511062c189d680c7018c22046a38f0a1a8a513c129144d28363558a0ca0470f8c9504bc387822f0a2c0c3c10b01406e29e95f6853f185c14f483f8a0a20fa20bc541082d405e3c092e2a0231e1ca07464787e2191a807c59f0bc9401e01781928a6f11bc29b496b80ce25aa7fcc2ab23e13fd61fc909e9fc30fc49494dcf83be53fa4ebc57d29951106326844093530fb44d44395806e0e523bcc77913ad2a1e0e18a868ebf190c3af40138926004a349c9b30d26195c9844b9987de0fcc1f88b9898ff0fbc1f88b94939b0fb463f48ef8b1a0d523d1c58f06a910562d588b90fbe21ac9de92c32ace4d9c2e687370d6e065407e84148aaf16fc08a96111b9e461c0d980e91399004e22285bb0ae6155c037801311de14ba351c69d0eb103567dc870b27064d9406e80d50d361a8c3d14def81da359a566d4ad0d9e0c2607e83091bdd12d625a8acc9fbf0c845c547c386562f3a005c7c300153f761f192d11fba270269cc13d1d7634e473a4fdd84860f2a7e9c405022a3f4a6f7cdef09620c144168f0e8707409c1c14fd38d9e537c6d44fcd864228a27e2c3b518813ef61d589c0985704549c7961107aa0f740d981b5122e4b041038603007e04da4dac13b027e044405c480986ee3f5a3e2c37702751df62d085bf136a03a48c342258b7e36ec11280e901c626bc3018220892b1c941d8834302ba2022112c5bf1b7608943e28603135e033a112c3e50302081a059c0b30ef9033e11283dd019e461a167c495059d289e19e8a27066630aa059c0b302053eb6416901d0d9612c231cc2a70c713e8e34b94d720ad3e4615882b7008202d27bfc86b13833eac4e04f798ca614ba59fd2c7167d3dd6020803f298654327b3cedd14a13d460218436938349d44e046b98b161ae259fd50b167d3d3602b81c524391a4e22285bb1366373c881869284c3192c1304f19852e09f478c4f3da74e0b1414d8263143e4f7407f95b10c193c6e68f937f16dd1fe632284430ff22572789c7050e0612c43128445089a1a02260c4c10a692ace1098ab29e0b19d41194ee58c5a0e32749c64d08853a0622791669c2f0d8470b4e4f8396393a737c6252b1139061ef815120ed1a162fb8684967f2cfc113486d9bca04bc6be40619c6239d474c8eb71d763ad4030886c9c7f09149d644c189821d2271ed4c31fad13ee021803f09f538369c18a629adf20b46b74e058bfe40726e7c44522cd35c62408487009219dc21b4d6f8072194c15b4039856e00e41574d65a2b63a62699c06526ed33a615994132039337e23191de848f091c1594cc98b76088c0d986ae998f565417b454ba286152a63acad5157256b453642839d6e3a1c1418e7498c7434c6a28d5503aa35623dcc5f30f71304e3ef8fa70fa63eac43493c09823451476484d31d351bae6088f770dd63dfa608c6e90dde3de2601ce4105e92fae121946f1fad2f9e41690a70a692eb607994d6966f14948b346938d261b8a57bd0ab00de3812559c55f2b7d172e2c785490b95295e23384611b051b6e36d962e805f1e1c0174a5383660d4245ec8b927c222f2059c0b320d928fe23f8043090d28ee2de92e8942b1b4c962402f805e3b02479ca3b271500be01780b311e5284e1d9955093ef0f8c9fd49e98cba1944243493d927656ca482c3e30d9e006c9c2962f0dfe56cc1ed874311ea093c395838d240e0e1a44bc33d06520cdc5f347b7867a2f3a36ac5c72741191e1f983ed175917be30192cc8bd306bc2f7430d969215245ae4269a04e398a093c58f112d00e6315867a805f23cc01785e90aae09a409385c7007109a62f4802f097611147828102805f17a40178eb50ab2040a017c5c7005e00e63c78ec0805f17a4134803911e61b3c32386d5005e1d0c3a2830c8dab0f1436a8e86805f0edc2dd853b1aca27dc25d8da90a5e0f541ee802f1b520f741ea85bb220a06c436784bb0966) (ReplayFast.packedGroup 6 0x4540d481ad14ff0ddc09a4a79857229e415745d38782174a53ed60b0802044c0d481ad21a20ddc3334a7b8126009224dc2c5093529e632a901d217e19ea53bc16b02f60092404c195280d126e24d880894eb24ec1a44a7384860f0471e4a7186720cac5f242c7858e4a52537c55f2ab908b6116822f0f8d29b639e8ac694d7111485192c894cf584408a962314c756d4846916694c30ddc8f0813e8eab584408a91ef00d21d524f8c78b102a4a3c36790d52b6a428c3828111207927762cf85b9271e584408a83d5230e082c07480e3028e180c8c291ee93b753b41b349c78ab611fa3aac1b30f890c2e08892fe84cb0af41ad410f8cde271a06ecae501ba043c185826515a5125e34c88f88623125c80688f884cb1d5454089f10b2e277413289ef066e2a3a132c5b10ef61b4c1628a0d14c2233c99c94bf103a207c13288b5034e3eac47a92a507b60c443ab8737237e276a530c6d305021dec16288f91fae1a6406887591a3622cc53788252b7603fc99c88eb0756408a4f8c6d30eaa0b14b33927b022e4bbc18d84b1237e0f6c1ea86611ffa283447a8a81058a2bb43bd85b114de3f8c45c881f254a529439b83ab119e1c641ae8eb111f10c2e1858ad290971c9442549eda04e126474c430b86162ab419489ee86172b9406e830b021d27ae8e58fda93b71c6c38c430b8616276a4f2c3b3158d276e5568325151d0c2e93d89db07e60c2c2cb877b14de2a0443280d110de346ca4987db0d320eac46788b3291a361a24bd4bb06ba1a641d58fda86bb090c7eb8beb292a530a185c3f324f6165c3bd8aad14de23344ef87570eb24e0c779869901a252ec55d84972b4a0d7440e92c30f8e3e9c185936693bf2dcc3e849db95da276c3c58aec93b71bfc489410f95ca03744ed8a9f021e26ce19989ee821f2b4c0878a9e8faf40ac8208706821f491408787d70ef6210c53089d914cd1f5eb338a710b324ccc06f87d70fb62104459949b0da6045cada96670b6a1b4c08b92b1227e1c0c38284b10636122c34c8471113a128491f89b2821f49142cf89dd07e61dec1b388a711660cbc7d388b5104a1034087820d119d043e0879343027a29cc035955693bb599c576420d87ca4f940b789170419276e5568321153d27663bd91bc937f089487248e9937e4a92451c3ad0aed21be2cc820290cb045409d47dd8ab652a23d4cf431ed6118c6ca4711925a24446c046938912194c24042e785ce530a06ec69301b91a8e29f87a88d271e1457444cb87c6090c7eb94bb0677300c1ef8ee481bb037419d8ae306564e84554433b86762b4a21fc14311450cee19d8ae90b2e4fc445888b30f562094195843f155a491453d957d066a0ecc53c8a7514e60f8c121927b143e4e94530443f9166209419588b10f560cd419c9339075610fc5528a930d262a14a8f8a631c1a2a8c10080d10486054c71e443f953e49ec16288b3104a4ce445887ab14de080c06888cf1fae2a3a029c3e700a50cee574833d13dd037621f80dd06762b9c575833d066a27c493d8aa086770cec574843f01ba2b4c19e833513ca27ac4ef832b22aa278423489da86772ba421f80dd06762b4493d8a990d621a7c3c68ed686774fc419a88a7065622d434986a30676132a351c3350d4649ec54b915514e91a8e53e915515851a4e554927b1525125e1f995a5258617ac3ef9096887f1dec3c28aea81bb2b4c06e843f15ce2bac19e89f1248a0cac557443f887e125c34e859707e60cf4351833513b2279445989df06560ce468d8fdb104a27844ee80d11fe21c4224bc9ed14da2b141f9832906660364b0e8aab153a346c9aa83ad058a1a6447c8ab8887f10fc06e84970d25132e3ee924b09962b0a3eecadb248a2a9a349ca6b248a0cac5314497892e2b0c19584cba48a2a9224bcdf11166209424b869d1a36034442194a50656132c54d94c51fe22aa2265d24510dd125ea8f832b156e4914551443f81ba2b8c5368ac507e649144218aab153a10fc56e924b117256941928ab925a2090c546443f94da210c54e8c75022a584421f852522ce106221fd611036a06cc1bb9177022a4914b35869328fa240476e40dd95a6132c06e843f13e20cf4575443f887e2b144f294fb14cd10fe8aa89ed14da036439940dd899604a406e843f10ca1e3455840dd899603742cb87dd158a2b24533869d092e1a8a3eeca7715c229c457593f50fba37c206ec4cb10ca165c53b8ac1158a23a4533869d0d46346c45388cd01ba3e9cab39367033a000a53bd42b22aa2b72265ca7f1506298434e83f31086346c7ed8a7506560ce40688a7914ee3fc4539443f887e2b145648a670d3a37c424bc8431a36233454b833901a22a947f88a88887f10fc5388aeb10861a745508d1b06560ce40688aaf1fe22a4221fd1550b62165c5718a6d10861ccc4878757153a03443ac8699092e52ec9aa94a50f9e10fc40e84cb15a92ac68b18a6715862ac4ad6923f157d458e8b1915518e9458e57191558b2e243c3514c7594da2ae463a83ad087d27462cb86a290cb29c4575864713a22192897d12f24a925e631089789747066c0cc8ba2a2a721244c75151a2a22cbc0ae8b4ca2a305640ad8cbc8a33492c0cd8518a29b0c846285145907e33728a1c2cb004944e602291c2a25f05649364bb784862eda893c1152b6943961f380ed21c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8647cb80fd032a29bc1908aea91bf162c56647e3864a16ac2c585cd064221ac3e983fb267e03f446f8b1d17c221bc05594b085ff02cc69780b30e26351410ac58b16c23f3200dc9c113520fec05987f11b4e006c2ac82ff200e1f8c48282148fc705fc40e840d064a0eac603824313ee02ac8c58da1297a1aa43388d4085ff45344d442158bce347a00dc5ab13520fec00d821516aa14ec68f87e305fd2d561f1858d07f616ac2e688df06aa21ac7de8b54842b16341fd85ab1b9a14ec0c68d1f05fe085410c401b9ada006a17fcd0d0a9233f200dc5ab13520ca452883fb00361b3c86a9305214e063410c80fd05fd37361fd88df0642314a6d3c0b302ee0fec2d587130b1a0ca45288f1d257e14ec48b8355012606c41d581f09b0316ac99f8db70b9a3fec0ab4d2fa752401a4e0c787030a26a43f8858d07de34bc6c08fdf15f609ec482909a84f70f8c435887104f627026c0cd2f07de02cc7ef8d81178215245d88d958c660c945bd4d8195f6204c6b6837490271e8c1d588129adb006c36dc6cf21aa1b6c38187430c1934be05987131a5e35167e192bf122e04447404d2f805e3f7a5f2cd290a92341a0c6c5ab0fbe3e9c3e98fab10d20c84a1f8b1b031a3162574d3f91f2d05160a287c69013229c4588fa70f56085c4048fc68fe31e1c3f846bfaa7e1afa53cc3c10156090c8c588c514f11fc64d48d6d0b5606146978d4506562db42c787f115d20c846348be50b9e0f8c1e08f7e9af302ac0ca93309adb06143e189a89a8b35143e185c71ada1e543588ed713720c8462e4d6d8b5602cc3898177257e3c742c680e901c6245c29d8213012617340f888710756209499c4d45a75202ca6a1c32b06422e22278c4f1177534be0c9802f144d26a61a08c7292d30174069481387c63dfc4c743bf87e216ac2c6853d203623bc6db886910d60cbc0d0819d1f560efca1f8e2f10261c7416c92fc82c3163c1f885ab10d221ac7d387d31f2e08647cc816104050f4e2d5858d0b9e21a47d393f519010d063c381851a5e2e5c0598d43185a0d041e98b2912d216ac2c681c3192241447d394ad0b9e21c43ed81571f2d0d061e98b29068216ac2a48823191218cc5f489a91901350e05983d31652210c64843d386820f4c61693a9200e28dc2a18c89066e18cc5f443d387a64e5464d43d3868214ec29e8ca31e3a0ccc51b434187e216ac2c685cd11de21ac42487d31f5650fc717871b06822ca421f946b18590d061d59271068232041e983b305b22fa42c08c2c9a5f06145cb85ab195a5074648443f87c60fc42d5858d0b9a1e8c7de886a82af017421f820081a7080c06982010062055a0eac1d5039e4cea63ac6e90ef10be60d082f8989f144c75f4beb99461d2c75f8caf0e7a3202596c74b1d7e1cf465a47178e2e0d42558c0d901ae30ba128c29504a254124fec24b13f90c4e1898700925714f45ae48db8e7a2922102cb2d0b9d0616102818518e5104e08a85c3271e58441ea81a9035a245c20980cf11b506160c280b3040a0454b0895e5035206b43e28321064a2f52471c7d31f5624aa102c205030a238c6518c81107e51c465748e3844a02cc5588f73035e238c04f817b0a7632bc59481f10756405a102c18528e208125f2c32b064a307a102c205030a2a0c05942058b8e35d40c280b3040a3f0c95f80e901c6219a102c185040a02ca557caaf0405238e558817b156206bc04f81f2840b04549c795e92c220f6c1ea81ad064231ac10283252bca2bfa102c5a90656238c62e8c3f040a313a471c5a907de3eb46e886b724fe554445c83ab24d506164718c7311c6061451b492ba8d638ba0c2c1851256223a0c2c8e3195e2f9459481852bf12f9610f8c9091c7238c5e5c32914812dde470930695d731642a48c4691c7238c5738185830a02ca471c3290f0e2bac7e6832b064a0f8c80389fb14ba28741e086331382292c43588e295d70ca43c383ef15ce401c01783e30b4e43bc4c788ef10d60eac4e089fa95cf0ca47e642e38e7a492c91b938c840b492c45a905081bf166c06f82e306ce229c45887c70f560812407c34307ea4c9c40740fb8eee03ec6ba4ae3923e0c62171c6a501be0b8c1b349ad813e07a44d6427784ee35b477b82851dcd2b8652b8d92852301c425841c1802200340e0427987d20f8213bc27704f20a446bc42779e2e09dc6d34a5794ae1ea256ece031be607346a24adb9b2a588422d8d8a92fb25f46964ad59a8658424d1c1c313451e461ee82c90f212b4632b823294e329c4653832518311b6608b86d906352b2632984b09347522c4d145998b3256aa562c0930abe34ba561c0ad0ad12b062dd82130a712afe33c8b7709052ae647a86c5261d2ade055958c95634c6c38989ae90cf0b0c2bd8579044608841ed810d135e219c0a84aaf81a24bd2555c8b90fbe4efa553c6d317950426084931c954b15642f34aa3a8125292550c32f06422f9254ed49f0d052a6e056856503f52a6669d874b1b9a3afa1d4c1a107524fd216bc2d70f8d25f62a38d0282c3050c0b0800282af055c4be4a978a824fb2546c11102712a0e546809f1505047e056811e94fb0b1453e416b878205aa549c135058e126e088802482d7126c0b590229523045ca4f4a8da71e58441ee81a9035a0b0c1bb929495130d0c1d695ca950b045c3334a83ac22) (q (ReplayFast.packedGroup 6 0x163c1f883530166040407a81290b56132417e81c30722055c1d5814526723f8429d881d10021e0a1c8c6c70b1e0fc407a8391025216ac08084c905fa0d4c05981c3028a085c3ac86991882317ca15854318d6500462346c781ea0d4c05981010992070c2ac87290d8e02cc2ac87ad032a3e5c411cfa70ee11ca61c880f5016604042ac85ab0e523e5c0ca8a150f5b02ac99847299f4e41446284217914e22c47d387ab042d1b1e400887482af16341f885ab06a602cc0bf84c90386055c2e6853b28f61c6c3ab88011046229a0abc58d07e216ac434886b1f4e1f4c7cb815704310e4639488bd06a602cc080939507e21eb439485ab0992070c2c686c707223e5c10c853b10022c6c0abc95502ad22f619a832f183d0e462d5915f10d23e9c1c88c408f5b1ca41a980b302024e5426481c30ab21eb419a880116da21d62c683f10b561dc4411c7832b6d2006059817f0fa61f6c40f88b3267250fc1d58d408f5b16ac264858d0d8e3e5c40483f110d221ac3e9878317be0ce458c4217842e1e0e7d38219045a055a394c3530166040407a9395025216ac0bf82fd078202ac3c187ad131e0cd429d81f7032a3e5c7d387288f5b21ac3e98fab0b1a1d64a3581608f0716ac0e1858d0d8e3e5c0ca81f70a76051458d47298ee22db2363c58d0f5903d607a82538b1a202207ac3f104a603d4059810102fe24441f28783078216ac434886b1f4e3eac10c80fd0d9a1ca47ec874b17c61b1c1ed90db24e103d608082531ace02cc0bf89110b421e0c2ac84bb25ca1a9c02480f50e9e3f2416586cd1fb2565c86f4253922204043c18253125a3e9c40083330ee227ea129c0b304a60fc41e085ab02fe171c7cb8219032a03f466a81f503e21b342ac80a5013211440c9802505963f643c7874b189e3aca404c5ab0b9d200658d8a2918d6087c62847838b5643140598911078204040bf886910d63e9c7cb819503ea15640c993f518823eac3c18cf68e53237c39490e08ba7150c5a44101820202cc4048fc30af215f495885d3200a20045c54809a00a174c6844801866a2f3a2e9c0b3020220042e992f71f8520062c685d3122202cc1e08801104614ec199932f0cf2235c05888092841208e40085ab0b9a21ac7d58333125a208c1b3896090471e5c52f48098492569a400c92d0b1a16ac4048c6b0b9a1e5c62045d3925a401440088090ba62ce43a58ebf066a23722e9c8010ba614ec0598101200a3c742c6882319ee0cf452448238f2e274a2e9c53b016604040bb8be50ba6097a404c53b016604040bb8d6d15d6174e78e85d312212006059810110022024a5385ab0b9a1e5c19a8cf690130cd469e48018b1a31ac1f8904718ea31a21c8d3f518bd0dd65b28a6f1695058619a8b6c820340140808b8b0202058458d42d98f2e2c4a0b0c10118b20d4c05981c305fa16346bd8101125a05141f885ab117a14ec2d58aeb18d620046b6414587e216ac2e693111b6e21ac3e98fd102c2055a080d00505b22bec16c81010b1a40141ba8843028a21ac5de437593aa401408082d90b8e1e5480183750b1a21d42e642d98202163440485ab0b9a21ac7d5875910d23e9c1f888ef1f2e0b643e3839116812026080873f8b1a16ac117c5cd10d605163e98fab0e7d0406802810115f640146e68101925a04042d5858d0b8e0c343c7814516de2d0448787590d321c1c38186790d6e284c585414596da50745a941019c1a04042d580b30b8e05143c7822f07e21dc47d388b5043203f44048be5148e3392404c0ad0272034468d86990e06552c694422f9af629520a2ce0d0b5614ec1a980b3038614f42a48c13104608bc1f887711f2e103410c805d065e0eac0a291e7101108be6bd8a5f2c7608ba706c9d5020108be29d8d7b01664cbc48883c1016207e2069c5ab1046304c1f887711f2e103410c805d028a03f44588fd90f560aec3e3822f0722034a0a2cfb926ca1c7416c81448203210c19a8d1c800f04040034d7b9af640145c58e0395f637364218bba9b4f4fd46204d7b866635ea6b6cd6d18bd35ee0938b1a9adb14f462c4d45a00a2e2a488d013122228726a0c71b28f534be19b833315fd34265c58be18666282a5ded3b11779244619b891096e706847f04b3984be524429e942b19c924b62e389d52741137e26f8680920b0ccc4fd41adac1606b40d481130802027c05589048703150c29e8cfe85f70e0417d4911865e28a2481d087167123fe75f8e310a263a92464c8c915bd1c4649687111222240c47f4b5585260a5c7454acd88ca3a6a53dc4012a9129b61998bdc93fb3c646bd49c184923422464c5050e963afc395ca6d15d91b1e36683e511be0c5c18e86c721121cac4644905a286544a46fc3df13fa247a260c4c10a612336475820690eb21ac7d58bcf0f062e2a3f1c6cf0961179e33c848686231c4c0bb92bf01c603a448b8213012607c217fcfcb0fbd09ee04f8a7a842b253c0fc401b8036064c3f889a9030a08540598bc70f0e16ac17f827b062241445b98d3486230fbc9c283dd16c60c441928c1485ff4ea413dc32118bd085600d8d12831b2dcc828401b8f0e27044d483fb0b561fc42e3801b0b160bfc0c68d6d0f1e085413d85ce842b162c1fd8b6f119a38bc34c88750e0506362d580b3042a237c3f1853b031a0c8463585e720a106361fd85ab031a) (ReplayFast.packedGroup 6 0x80c018814302ce030400541459f4e22d4082c83d2acd034e0a2840f03ee04140698253057f56b462c425381ea30da069c10501a60696ad688431a19034e08280f501a6210c65e40d383861cfc29e80d3034a163c40440d381a60c844d440d3838603d40698cd2834b163c1f885ab10d221ac16b8fa7045a1f4c7cb89690431034e2c780d2820b2c6c0828b5c826f0eb45b94105864204147d3881d26721ca409b4105826e16342d58f97032a041440e88692a3e173480d8549167a55745a44105965220347cb81950b560fc410c81370b1a1b9409481c304a6173480d8549020a0dd43688b4106860eb42e090b8820b22d402e87630ec2190c08287c7034a0e6c1a387c8820b0afc160810484a721ac4388fab104a547c48141a587361f1c1a281a483ef103c2d581450b1a094c2e881f7082a315cac187d10fa63e9c4358f972036412c0ca8c5d2aba311220ac5ab02521054624894b279621a443594ad06563e9c3e985ed1f2d10562d595830fa6207c435951f279630e20fbc145081e0cd4693858d04a617442d595830fa21f4c7d3886b06423e5c2e6901b032a15240fb8c8714de32820fbc2530b1a174419795830fa6207ca8f886b0fa23e9c7cb819520364ce41d584151a7a1b842018109183e02ac09c936d03ed105620a8cea8ba316ac2e885ce82af055c9e542538dbe055c12946df81ea2cca2f6c2010dbe080a2e8c58f01ea21a443588711f4e1f4c4128f9704024ce40ca8153075617b42e88c3506722f522e8c33517e1055e43888252a3e055a207c02107d217442074667973a0cd45bf45c59a862e520a2c58d0a7617142d585cd10d621c47d58825028a547c2f58902845f443c59441458a7616342d585cd10d63eac3e98129038603d43c1820301a208bc0a289a9064a199c5ea414585fa05123c1c0f5165e0d9c58845c58042103c2e285d1ab5a2e144218bb28b8b008429d80f50ba221ac7d58970881f03d45bf8b9b10862bca1f4c02115f50c0e1f885ab06aa0eb40abd08b19ed037e8ae819080430b8c20285c502ae03d406f8da90606103c2d088a529e64bc43c48f9b2866046c02490bb1a2e160c5bb802086070b8c20280df1b5203d41f488a5024a101498c8405221606a418140df81be401451343f985660f121c8d03126bd0c0eaaa95d11aed0b8e0ab82e301be064c2ac84bb035e104407a931b023617ec0f981f5172202941e242e386060b8c80283f903090b8e199830305c6037c0ab8f9d07aa170c1c88223032a29241a183ad214116261118343075a5952181cc6b0666037c515832106050fe63d68c4085c70fe417185a701be16245148b4718a116262c78a2b040a314a1fccb1b05c7169c17193170b1e037c98a8a5085c72dbc3b888b91f560b8a1bec7ad16810c0e8028a38835b150c525413781ea2cd2089c2dd1e51037ea38900501be06b462040df82ae57a41818137200a06141be811318c2345406f8ca486fb2c5c1908b2485c72d4c1b38b1a835b57a41908bea822757a407a8ccb0226317a09bc1370e7a492c45d8811200a0614426885e826f0fb407a81371a3e334c2c48c6a826f055c1818b6e8227163c1fc83ad0f060c848ba93c901a2323408981ad026d082619a93331981055e1048f7305c61f3c0c985a7200a34343d388b1109216341be81570b911e9e1b38c5885c708247b9880084131f3c1048a5505c60c8e1918c5885c7082480287cf14aa0b8c2d4837d984a270c64542e398b60c8c64e42098f9e0b8c07a85c706fa40140c287a7032606bc35a878f17ee05d41048047219921d6008817516f208223d3c1850a7a16a43d348018f9e064c2d3853d200a1e9c0c2437d8f9e40141be47cf88260b8e80282e30c0331642fcc32119350b8e17190052b5a0612171c2e3200a21dc4fd43938c02406a1becc8306f90b5e1f9886910d621c445a87d3104a17e410194a507260b5a3b8d24b16810b8ea388801200a0b8caf487708f0716a498c83eb07b606bc98d858f0f9e1e8c0a9853b259a1e0c0f94771830a1dc462a832119291dc63b887ad18760c8463c4801a00a06141718b5f16761eb4af48b568f5b492ca9188be8ee3316c6738d0f07da16261d693c885c740140c282e32b061f443e988b5103e21ac80d81850b121dc498c83eb035e4c6c0c2951f081a310c1d585a9254a4ec439b853b128a07e43c1c09f135d1dc6a8f8c7b064230f2171d0052bd20b8c5b14729875a2d0206fc2bd07ea037a32fc65f16dd0b8eb08819516de0b8c5898321163d1b1e0e091b1204a03e232fc73d16810e46802818482031a4438140f587221b1c32f835301ea061470183530cbe0402363d3950165197e1a980f506820c841a980f50036169c62890511f4e369a1c8c35301ea06141a08fdf06a603d400d8505068216341c883211ad90e461a980f506820fec00d8db703420c8462041579ada0c8c8e7410181ea06145c540f581ea02cc0809005272a2bec0ab80f5200a37320abcd4501eb03d41c88157016604049ca832f161503d61c881570166040407a93950d8e2d8c5a0865f27e91b1e05993950ab21eb40ca8f970cbf1f7c7d5865e872302cc08093951636055e0ab858f07e203d41a980b3020213240e183910ee221d411688010a7636021c8c58f07e213241a980b303861dc41168fa71b023e5c29d8d7882af))) (q (ReplayFast.packedGroup 6 0x3f4a568afa84b716a42c5800309e2199c1638b29161623c45a0825b0b9214ec2e9830d235a006c25d85bb166a0d0c1d78ff5089e17ec70986df114e1d5c38d836504d213fa36fc3fd2cb517262d4858b0b923c2c43488b524962d8c00d8559166a1ffc5ae4673a0be494a333c6d3022e579496245ed826a05a424dc2c7093517462618ab289e313c4001835781da0f9c1038169186249e454943018b1a0fc42d594ad0b9e0c0443588710f423eac412875706ae4ce2278cb6d0bda17442c685ab09e20caca0e8b2289e313c42d585cf10e22094a8f85f9168517462e8800315060cac57845d1800629f42e88a7d0b52507457a45ed96da17b45a985ab279621ac30dcfab13a117e62c685ab0f8117b600182c115f5174694e8afc8b8b257c85f83768a33084c29944f1a53a000a128c27104a103ee07d9010896b16b428c444b8b26266a20ac77b12c91046b0489a2881f17dc53a43f5896a45821f4c9a918e1006e1a9801a829f053c38b434186a60d021dfc1c301650b1e07282c6873f0fd41cf439b8b4224221bac5bb12f50d562dd861a86a3163c3e04347a292258a184c2fd06110d161f38f3c86071e043cb42df8c4225d216bc03712f10b0653e818484bf1f4c7d580d484a70c1c5e942158a76295a104c55903f507de0fb82df1b7907de4d28ef082cf06ac1a8415f81564bd4af28157842a07ea069c0ad293e04fc06280f9008a01240f994a903810306056855f293e04fc06280e9042607cc51e8ac5089610dc3398486811f2f448638bc6806318b43974021826e3102001c021000631442c585ab2712094ca8f8c408043000c060400582f24b940b391350856038c109400381ea055c00183331482539c0af400382ae000c00285ab07e20d9c06988a71f4e086407e813d0276024c51e4005800604a40ab80310a0a00840e180f5173e0d9c19088b111662124412832f2a3e07dc0b386b516f602ac5d28dab124238ec6b0808f0f6600120fbc1ab03622dd45c689171509059e0bc855909763e7489a81f503e60f5c07180931359055e0ab833314a1055e018800302ae03d42c68cc31a1a1c947b18cdc82af05e42ac92e5226a012407185750426234a018c0030042055c0bc816700622f1c2d580d28063059c0ab80030062169c0bc80d387e20d9c16088b10a76454a018c02117c20084069803082cf344c2d3802101ea2eec661813719b9034e001815701a6100c7ce83d925de1b54069415783ee16340ab81930642059c6518a9114d1059e2d582d7065e02ac60a41578b1a07dc0e1815702ce082412f853d0bf1097e2d582d7065e0c840558be882cf059c19991ce82cf16ac2e6833310e220940b34209841214f42a18a9119fd08262d5904e82af055c68641f780422f1c07a802129223d3c2d381f681a70ccc104819301a6297c117d42b14910826010800304be05e47ce83d507b208241f883031a2608bc35282c10a761de2181c02100063e741ea83d9041245642c683f102f20b641b382c1116214ec92e42d9a28a347a104c2090b8e1e3c3588ed70d4a2eea160c3670d4a229c9958fa707562ba212fc0f50b8e097c3c786b50be23b6a12fc0f500420b048ac85c70b1a1e3c16c825f0a7a051468688a70f4d0b662e382d715863b3216bc3f10b8e4c446db835501fa06541d5949f0ad207e2160d1591e9e52440fbc1f70b9908be1908ca5065e045caf28c1684130c849778b9683ef21ac7d58367287e3be45cd416781ea29040afd51f1491055e1c983be8007000c0ab8167024e057c514400382ce055c2d5800301fa0fc4411821882cf00840af815701ee059c5c1934f13fd059e010815702be0ccc4218a0682bf055c00181670b5603f41f882190fbe3e9c40e815f0bd6094a0b3c0c10042000c08b803082bf163c471415782ae241458d41578006045c117415591721f7c43581050b99000e01080f502ae163c001812709e2080c3e9881f06662dfca8f8b808007057c2d581570b1e000c0aa85ce82bf00840018a0a82af008400180f501ee055c0af83f102ce0ccc5888b150b162d842148b0f110634bc6ec831f05421ca46d84167800600840ab80f702be0ccc58a8b1d05b2272a0afc4f11b69055e00189fa82ab163c43587d30722080a069c0211415000e00181550b56055c2c780d302be0c844fa825282bf210c6164157800608ba0aac003004258ac0aa8fdf10862df20aac02100062e3a069d14d1921000e001949f154e1b4c82684b1002a124c3308fb680bb06547f0400b83621042001c05d0006002c0698c690a76055467b83f1075a4f2468e41558b1e1742069cb6d0017017406984c9038605542c7833500160cd42c785ab0b9e21c4a918c40801716ac07a8c2f279652b4434886b1f4e1f4c0058f9682ab16ac07a8335162a055c588405d804201745e740c180422e2a001c0030182057c0aa858f0b162d420aac5ab02aa173443587d302ce31a20afc335065630b2060c0210b89000e069858d018216ac2e6886b10e21f4c412800302aa057ca8f8c3f02cf4ccc68e415f81ea082461a415586061b7a001c0c10b56173443587d307e236dc98882fd099204a40e1833500160c0c7cc820302be05544aa80028183008407a866707d201745c48bb926661f4c40f951f17510176010907080630c845cb400b80ba03d459989491f32) (q (ReplayFast.packedGroup 6 0x4640d6858b141506b63c380030026401a0c2c3bf035a14140c282e2835b06141c981ad0252401c10241ad873e06b2171c12717d50816093878705c657ba0d6c1850f0e0ebc4f04185877e06120d0cb4715a506161948429016608141c9818503420ff43c380130006401c09385c713f61e3c20a82170d6e579c19281ad2a7a28720d0c78700260682214c32907260e7c21489ee840b0efc2d4832909e106363c38127031a0ea40c985a70b1a347c1028b6e89e31e1c00984f087a7049c5b74393873e0e4c5cb832907a510fe39e8baa87a70e4c50541558b561e1c0aa439387260f4c2a4843f0f0e2ab42c690c8845b16ac3c3886910d622d40a2822d1f561d8c3b087790eae1cec39c86890e46216a1c9c3930a9116a60938aec87270e4c3c3858b845e13c21e9c78700060f4c803453d824e2f42278c12714bd10fe0938cae87271e1c2c68b608343049c52f8a5d0d722942093c43f07261e1c09380f501660f8c009802f03421b740c241a1824e10fc4ea839313520ca43c380b30026282c2c6839313520fbc3c381270166004c21f878701ea401c2d380b3149206846db8fe1035a0ecc3198a1c824f1e1c0c6858d09e20e4c0938185087e1e1c1df83a9156a278c0c983330b4e2a5410286dd07ce2992278c393024e06143c3853c824f1e1c0c68393173e049c27885498752064a278c3f107261e1c2c696131575049e1c984f1024e2e7a278c4f10f0e000c21f802f07ef0fdc02945438dc2100ca2e443f8daa10fa093c7871482049c59a453d96d6000a21fc39f077e10fa278c393179626a221fc393030a10fc5028a0a887f0e4c4d4843f200e13c42c6800889e326a421f900710d23e9ca4b9124887f1e1c07a80030652278a214c787019e000a1e8c33d066a288a1d4c787016600bc0014393877e02cc1e88787002600bc1c983a900a6171c9d083f788061b444ca43a987261e1c00983d1005e064c2d3858d07520fdc2e78871104a547c5a043f78b1a1e1c102812716d62eea1d4c3d1058a00bc0c985a70f0e2944828941d1f4e29747ec80fd27fa43ea1c9c3d10726033c3c3801307a200bc0c985a70b1a0fdc19483a916510fde1e8802f0326169c2c6878713f628dc1f782170b9d0e4e3c3801307a200bc0c9839307ee405464d832914a90fde3c3801308520ca41fb442987a200bc0c98a0b146e09a452443f78f0e2e5c0938b2887a31e1c0c68787000626cc3c38003153d00262d38008875f401c00143a9840a32421cfc7870319033e1cf8169131a033c00a80fe873f30c43c483db07ce081c5e4820a819f170c0ba8169131a1abc0674383a6362fdc0d788748703197c5b1435191b6297a1a0c34307ee0ea210cc41f04310c3610992cf00490c260d086a2860314ecb3642c18da62a9c08b908084d34fd40d083ad06860e7a12dc4b91095086639283d084072a9c08b86d30962527c44e418d802602ca00dc1f503f2024c2fd401380362a44009417f803a0eba009c013031a0fec12d801b015a527c07e817e831b006c00985ab04b6163c64893cb10d61f4c73482028027000c5418b9700261f0c001801b15063652009c00315062e5c1f782c1031a1f0c12d800300362a0c2c78bab042e1bf45e080132cb22f1a0c6c00315062e5c0018a8307de2f442d4818d0006006c54182c704b6163c2e290bf12be004406885d122ea09a4a48421790d6568c438418d84b6006c056858f0b9a21ac3e9911d040505fe2d582190fbe1f4ca3a813e820f06bc0f9401b8006063494e83090b56096c083858f0006070c64483fb060232ec00d843f0a7614f41c0821702fe1d647dc86990e3635a47704309820e0634181d4711761041e0c68003253a096c001810706060c241a987f10a8610fa184c25b0606041c18485ab06190c264d4832b19a10c0e083818d28e228d2083c25b0006041c00d83410b4e150c1814107831a096c2c7810706a226a4367830929590d4608385ab04b60c362c789f4820f000c08382c185822e7a083c003031a096c2c7830d0a76150c2a481071ee62eac5e08f632ca6547c38d881f0fa608040a98d68820f14ec001818d04b6163c5348bc719da3d8cb2988a522161c6c083838305850c360c6830d07de0d447b98bab265a547a1a8c25b28e22eac5e383ad0b4e1e8a186d471172d0c0e1f78812831b0c0c683818d0606000c1868a7d1a0a17e45d8430d8606341c181818d1912341435c8cfc86070c0c001830d14fa063412d858f1a7a2f442d585cf067221ac4388c210fa620941018f99267233ec0688153075a29cc6694303861a063418185a906a2096a181c25b000629f42d4858f179e173c1818cf6831b199c2148d07085213c42d48bb11912063467e44f19506000a214c667061b000c541825b0b1e0c344d484291d8e2f42214c9a907fa34e45cf8bab107e006a186c0031506096c2c7830d17a23b1c657430d80062a0c18683ff0b52096c2c785cb0852173c56c886919362a945f5430d8b522e5c5dd8bab20a20d0c36f425b80060d5c001825b015a527c09f80fd01d6039454185c5217e17442c68afb16c616ac1f8931112565864134c5fb07562a6a12dc00309e2096c2c6929d28e209a418643af878229dc811430d8d9e4a145678b28821b2294885810d03520ddc97a425b96922d4c5b7858b00062a0c12d8269abca) (ReplayFast.packedGroup 6 0x64cacc820906ea112c26c4375855a0f12104c021032603d43c785bd06ea13ea07ac0cf0042064c21580f50412000c35a8359073614fa07ac42b011a00840c987950f1e1be407a86a70ab20eda215c08d0042064c2af842b02f207ec0aa8679078910ae00183590d6a10ac29f808d02aa19e4220442b8042064c2af808d0f2a19e41e281fb02f213c21cdc5bd02aa4ba4186408d811a00840c980f504131a9c97894c925c903d600183590d79023601081930abe02340bc84bb0736437a046c00306b21ad4046853f0042064c0468f730b7a05549748208811b03d4067802103261e3c2de8375011a1a9c97892e508564fac81d437581620f12046c00301ea00840c9878f06b2157c3ca86b5078a09c404685bd06ea24fc296848686eb00840c9878f1ee61e54104c6cf06e9023601081930abe033c0e186e508a638ec6b08ec91d9e12248608e6d005a185c04689190f6a3afc43f87670cd618ec76c40f58042064c104853d019e082405880f48a7f35d476d453d89aa112e2d084bb0ab2112a27dc0210326157c05380b11a56344427886a725e24b94064903a89e3000c1a284d98d6a0d6474842098042064c26a81790411135600186b506b25664748449f8006399c5ff40f5893e000c07a8a24859b16f4201893f06320b3449d449f800650f210acae1042a2b343d44429800610a2225c4fb0ae911060678021032628ec50744298d6a0d6479c43b78b7a1ad449a817925ca40ec3ba83d508810c36186800328990d160018bf8861b000c512832114650b6e0018d02852320b4148901c84c700742e8421980060a5460d41a1990a31b42258c76819f033c091c59f0042499c0c940fb8e5e1aac8fa40cf8006033c3c78d7503420b1401081932b7600bc09386d32b3203ec1ac86b51e720f1424f8281061a0f6c1a2831881f712ec9e18ab30ae9033e0d0802103260edc9d0402180424b6419740218042033c5208333186d033e06780fb024600841d78a40829f1e3495c41378972164c10c402180421ddc95c80fa80a71e143bd8d3c804303ec06780212cce014c09b90050a0a023c45c8fab06664a8c5c59015178104de5248a5f141616e4200858880a7033cb33859f0b5e014c09b8cfb029e498c672414fa546229c19b83331f4e22d45fd8c412aae098c16d4021819e0084802814f0b5e014c09b822d867a33da0a7c7b71415014e5248a8914bd008607d859f045a03ec2db859f019e008402990050f6d046619e833318d1014e5058119082900862d78021026e3392010c5af0972164c95188a7102e122c2c2814f00a610541998020882b297419a8a2881f7000c07d8ccc87fb000c54c43d38006306a07dc0cf02aa03ec1e943f7800633ca07dc0030eee35d407d876f19e60e8c5e643d3800600bc1e983590666405463243d3805e0f4c19983a887a70554067850507ee1e3c3a581851f26405435a43a9800631921cfc0031799033e067839f25b231cc19483a8877f1e1466843af867a33421d4c39f25b2033c520439f819e0e4e0a2832f8006030c52d414580063332067c0cf065e06840a291790ac6326a067c1a10f2605140d080cf073e0cbc1c9439facd2289a1c9d2a3114e32bca758c8086fb342c34f869d18910cbe0678ae685fb3ed411182f987aa510a171c77b1a51085e194802e819f033c0a2c14505f22e5c10b8bc1202a40d210bc145042e2f443bd81a10b3e12e43928593254622b4423900f20c22ec429d82e285f3282c0a2c1a1042e0be40a290152bf505162d783530d6a0ca46578c9b0ef612e4392859325463b6c4538333116a051440b8c2d25863b2424590190d6e17549be42f9946e0be480a8fcc85f3085c52f877b0b5e06841a98a2d14aa229c45684b90e4a164c45a8847102e403c2da92c30916292c35b853f26fa4b5c26c42e389aa107c5dd42178342008c10b422d8ac64a4210bc88f042d087e20f8ea0842f068401181ad94ba0cac51b41a1805e0636001868a830b000cab74155805e049e00193aa81eb0cbc50d40b3800632a2019c0031a4900be0018a5a8027000c69d400987aa088a001c185200a000c05981ad0f0e03d40c283e30012004c0178fe31172431a017c2e300271e1c00180f501660614019858d001206b41f1942b02aa3f8c5a0400981661e1c009818c80070e7c1df8127005e068410f800300122ad2093c0030012049c1df8abc805f00cc0048217000700240938787000606b40178b2d0319085e1df8a6483432904004c39f045a0bf400482170f0e0efc1d481a121dd085e17c8548801306b417e858f0f0e002410b818d8066049c0c68a5e85fb02cc09380330f0e06b41be8b6e85f3049c2a28aec85c700cc57d422d81661e1c0d6822d273a0b8c4359587202d0b8e1168787035a4e744388825024e1e1ca8f8cfa845b06b42d38787006608b42c685cd10d222d43b8421787e6085a116c3d300670efc01942058d12216a019c0b3006608140c28787000604640d6883f1755081601981850f0e000c08c853c806708142c682e30dca06b401981551f560ffc3c3942b0006061417e8cdd13961d5c116871b066e32d42c08bfa85c706b40198787285617e467b4033830a1e1c00182c5035a0b8c17c81270f0e32dc01987590d320cdc47c8bfc85c706b42d381270f0e04dc67d4205873e27bc0c287870006)))) (q (q (ReplayFast.packedGroup 6 0x1c4c261816d03da156496686b506b2168ca9b83550922129c85382370e02172c1549590846f1aac176823711ce0acc1e9416d843204f408882f9027e03b40b681f2869f0864163813f027a03ac0768111004a1c4c24f816d259a07cc2e5834f0ab240443ca863506b23b6a0b6c4c302da07b42d18bf48b97130c96685c99c820f5c179449f843204fc07582c7027a044401285d1022e1ee4176849f203a2284159449f843204f408b813f238e0bbc17680eb058e044401285d122b6130c38980ed183a1a0c24f82150ab2249c2d1835904ee17241aa42198b760b1c0568093013e02ac13d914703de1c4c26192cd1c82407c29983d7069e113410c83478d06199475b42198c1a331c810870081f70b1c13d809f0426130c05580930036172c10c92cd1c820f5c1a780fb0ba50866163827b013e084c93c801b0b46172c261809301560d1c0f5901f0432161425187012c06174e1ac8345868a3a4210cc66708f602ac3558ab70d0208622e5c0ab058e1a0c04f82130036199435a83590f023cd22e4c5cb0cd617342e485d30d3a107c3928f451e921c34ae6401b8ab2006a3dbc3d729b11d060f189ac89eb13d4b28447b812602ac135409188f6010c21a4001872e1c2caba87410002227c3fd80908f531fb442885508f4f57a408247a58b5e06644ac47a38ef624cc1cc94a48007000c5c947a1800625f23cfc00314e11e5e0018aa081bb000c06e435980060d62332c0030cc91e260018ba68f0f000c6264783800633d23c0c0032b311dfe001947e8187000c06147798006513a3b8c00319b51d86001943a8e7f000c614472f80062aa2394c0031a31154600185508aa7000c2a94717800631f236fc00319651b760018ce08dab000c64b46cb800634b235cc00318651a9e0018cbe8d47000c667468b80062b92335c00317dd18ee0018bda8c67000c5a7460980062cc22fcc00316b1174e0018c0a8b9f000c58345cd800630122e5c003183117260018bfe8b8f000c64745c380062c9a2d5c003194d16a60018b668b4f000c691458f800633c22c6c0031a6d162e0018caa8b133bd40fc458189821b2ca2b45499d5e3a5c3d28dfe8a8b121c29e84828a7f1dec5b7453d8ac24852283c6ab2b7913ee2db85e11136177a278c78516d9136606281332b3d112e1f9877b29c911062d99611022a2cdc2ef435b8b72299c1ad43758eee22aa1adc5df28e21e3218ec609123e0c721a6c6e50d421ac47a243438862485c0218d3e81b70d0c57f80db16050d0e06b80d917ad0d0601c8682861f000c9688b30860301b422842bf87c60f04ad4830f118219c41a6860c8577000c5b441778252033c01083c1178605dc0c9834b257e30c407380ff042602640f84265913a0696252920a826f167c9f24105800604140868b69026e0cd469b4137800634b409b81a5179a51441908ca8834b000c6968137199a346400183f126660d6c19087d1057632a47ec8fa7272104de0018d3b1aea346400189db19e50436086810528e204dc5e38b6319960fc419a8d312cce328c1328d12826f51c42db8137034a0afc19a84d8857f16dc3729667251e2174798853b0602099412d8d0c834b069410fc33519a10696b338161864231ca09bcb3502c216dc3c5928f10ba520429d8b5316ba04dc5a4410d820a04345b1898910c10436082810d043e49940d287770bc214ec12d82e2843f4d144218cc2821b04140b0832104062ca2082c10506ea043469a8b63000634b42db821f0f3e56b442e8d20843f000c69685b70f162174a408d130d6a34842f887d7043e3402086c00306ea041415f8b6918ca34ec0868d3706564e84654410d80060d045e68a7d021a32a41928c1a8683000c1f8834319521b44a1c898b01fa09649ff87df1f4e20742f587770ede1cdc1a08cf28687000c1348cf2857f04141a182bf248a51c41958cae857f04141ba83430882112c2db84f10b6e1e1442e929d057d13c642e87852b5a0cac64d444b8f0a2f444518cfa88832c6c5b7832b253a2ca21a1c375020a11041a19471150631aa1a1c44b0686599c94e8c6889b3217469387252b5a59b43bb92b486873cc41a189f1179d0d0e2db885d06860c066568c9b251e1c9418043438b6e21741a187770bc214ec12d89f11a4d0d0e2db885d2b5a0d0c1928c0c88972f4469e83f1068630841928203195d11065b689f116dd10ae283935d1d7d0ede05686828737027c17c4375820a334c1ba8cd1186e0cac94e8c7286eb000c4f88ccc86874bd4af280d101fa4e0c88b93fe820b04143ae86e50f1a1dfc76041058eba041417fc78f1aea3b02082c75d020a4d1459a8c3719a20bfc5418b9e85ff166c1018c73064a277c5578bf2820b041458d877b2b5a499462c41058eba041417f8b63131256b49328d2085ff4994541877b04060bfc1ba8afa85ff0bfcad68ce485ff0fcc1d683430e7a492cac088b91176326c3d0881124bd04161f9875d0f1a014c5b68d310b362a0c5e795ad2b4a349c2b192430b3a3b342bf82ff02090dd65a087291bb90be61bb813e841300840c9931b05f24c620aac6b50c1e292c5148a5514a2107c3528f5281eb1d9c167893a811b00840c9892f0042064c04680f5041205546ba830d25ca11ec225430d80061ad41ac8eda82ab055410480cf0042064c51d830c8413000c04680f50042) (q (ReplayFast.packedGroup 6 0x3cca1abc583092224ec1aa430f80c21dfc10b83c70851089e39783570da904e609a8217200a04e4030868b026a401411383290b85089e09a830f024e4e1c6ba9005044d0c3e80287770576089e3b0866482730ca41f44135805e30ac09c8135042e018435382270eee40443bd93870025089e06e86650c6504d60178135139a3f4c3c14139805e045410b80610b2e03741c18fd30f0630ac21a86090d461b7c3bd83b5151605548ba8fdb103e1ae40688699061e0b1c09c89290082089a21ac02f042e045403080dd07063f4c6ba806101ba00bc08a821707063f4c3c1859918560aea1c1c13519a2163c80889cd193e16642d3877d0b510bc62cb846c842f0cbca38832f0aae018406e82bf065e1e0c1128135042e40442d487871fb5085e197811502760cbc0d08225022a034410b840125de1b4c98e83df07b212f43c78f12842f162c22585c283430c841d441558ef6539c206406180c215742ac8f73061a01842ae85d080c306bc10b8f730e2e055403095390a81055610b8f7306c501860aa85e90b12085c38b9431035e4c6c0908be726320f741ea83831ee610d4af485bf0a82160422684ab0e921c2403041558bd2162498c83db263606bc0f992cd0d2501862f0877702a6241c03081f9075605540d083291495055610a82a90df60bcc07b905902a9018626c81e905e2182c03047279e020c1c79b42f185e209c473183911b8a37046e587271b7d162610b871707064c6c7b995e9035e16fc2a083630b021a148008837120e0f142c44837a6320f541ed81af03e643744e4838d07891c5e2df885c8d2702943574217a862085c059430d9aea0c3210bd5e9042d1746af4832e886b3dcc0d78837035e4c6c08d86af0986174480f844d128a44ac4a292890d0a10d2214cd750f1e10a2257c0b7295e113c2574135826a401432d4135826a401400d869301b9155e1638115271e58441ee81b3036a180ca868a7e86770f8c17a833b05e104d638b80ed1dd2045416396110aae04d430180a11ec11c5e91a857901da3ba408a90d28d271b9438b8693065609ca38bc32b0b851a4e2cd87850eb222cc412832b15161c5a33ec67d0d261a0a411ce451afa0734792481782b63f92409cadb2c42119c22e8f56901f352471981d71c5920362bd91e8901345dc96484348fff38dc3ff8d5c900313ac88347ff838a381a3f8ce39038a3822373c6e71d75187e3e78e6d0c3e397a3e7c6230c423a823e4d215071a05ae317816a8f8f1e548088e948a7b14f481344c7a416131a3e1cba3032e2ed23e0c3bd076a2fea0e9c6830429072656e81c9038a074c71941c99ab207246a447b38f0a34123c9c9af1f69086e1f8821a8e8b15f48d1473d8afa46622a0ca4324cd12e62b192ba896b4b6406e42bd8b1a0af452e8b6d24f62f3c634879321ea1f7c7d583671a391256668815d16b50af652e858d057a33dc5b6819b076a2974a38924524f632b46938d3d18d24fdc39e880f19a10af62c684b519ee27342dc92451a7a2db465684050b3e49eca798c69041a0af424a8cd0896b150425c8b6d0b1a33dc3c984b48d8b0fcc474466787ca353409b88a5129e442a332c59b2b55196e19a832b0e7d17b6024917e86b751c416d86e50f1a17b41ad4657928e16e42cf8a3d02ea26bc8c34635a05624c22f6c4410bc10d3620f834c8b8f15042e345d38266055a2e3c3b902ba54ca2e2c5f32a9916ee5e7869d177516ae34f8b148b471a7434f8b828a9742cc5dc450996321a945a8439b8332066c5d4436b876233da1abc717193e0fa2186c78f06190d161978780857f070c3bf424f8cf20ada10cc6290c5e1c1a0d8c7290576210c1d4416d87c60f84a2d805501d61eda0b5c04d086d03ee93987b32251006e00d8357020a03ec0b681b102d6462c9ab88c50caa19ec15f813d061605fc24d416b81f605b409e811702d506c607d816d293e42fc2e2811702fe05ae1e988f10a9503ee05680ab01f60d1a08fd103211a46fa07dc0ad0156024c16392790036080c08288ed07c605b404f890d070a54c413d80fb19aa232c25f941907a60794362836b2146463c14140fb815a02ac04982c724f2006c08288ed07c605b404f890d071254c42b4953f08a21a0428482da803705b416385bb0362047c00d816b013e02ac13d8713098603ec2f9844d15821d148d08657137a093a0b5c2c702da06c400d85bb03e20d5c2d1816b027a04fc08880eb06ee29dc26183590d6a08643c780df06aa124449d8da10689086676d86db1ae905ae0b681b1058e006c8088795061a05b40d881f90f2a404410c816b14f106c616381b0849f40443ca8781085106c60d8821303560e6a0b6c24f06ae05b42d545778d9615dc1fb45ab820a0f0424fc3d3064a02ca14bd53f21e5093e333824f02da0a5c0558105186203b41f385ed040d0a5e12783c484e716ac34e85c6849f0f04808879507a60a5c12789fd153a045c3cf424f852e0f0480883d30f2a0b1c056827b03c61a0cb288273098a093c36c879e852f0f040b682c71ffa0a5c13d81e328324d4cb2881170cb6402214bc3d3052e1954a23813c852f1e5480888f1253a06143a58f8f052e36b21a7c70121321c1a11bc69d0f0a0fc47ed416d82da06c40f181ab05f108662af86830cca3b420b6c2190b7604fc09e834f01d603b408b811105f2) (ReplayFast.packedGroup 6 0x27121d7cc6719690d36a5b8cc4843f33446628359077e087c50483f108762aec1d7860f19861a744e888b10f560d3459a8105066a3f6c4378fc70aba30dc1d580d109a2134c74d81b30c690d362cf9235186e167c6618cd1198a4a442b38cbb12460d3221dccd106b2070c21d8335186e49ec24a421f86b2112c21d859f19a2087c61b9235092b0cf4520443b957610ec59a444ba00a31cc2258b3508260232225c1fd06521e9c307443d889633121f7c3f307de334c9758c72840b1b9466287210e3a164c4bb8359087a29041948c732cce32d4669890f19f224cc96193650c86081221ec3f1198a0d6421e844b9576233cb2e443d83fa04342d9855d101a4a3c66993d10fa23f1c2688eb4887733149dd87db116633441df8df1198510d666887251a4d10a60398a771dc110162ae81f2830b16c47f040e1865e08944df93f701ba10442b580e10f1e06143a58d751f1903861f28225221610142149451037a508caa788cd01c21a5487f4429a21601bc45243f5858a363453d40c1a8a25332002c00501810e3e09a83fc8707100c36b8ae286db033487342f3a6f61caa142c2ad0d0509be049874084bb34f492b8cf6849b028491242499dba09061e78c50841f1f0c5d18cd8838f02f48739240836b17dc3a341b38ace257c05685d3027905ce1b383a882b33eac1b38728824330343928bf28237046c34f869d17ad046e68e86a517b9040e31d85cf10861732031c6532605012e2588103004e0034025840508020fac1ea83db00c204d406e85bf022a0874535811b0242155485184ad0416160c29c826f0d0a10bc0ac9459036609c40b98dfb1be637fc6fe8df9078e018c1a982490fce37dc311823e82e705cc4bf41b381760f2ca5a4173849254e41c64159a146082c08a80dd02b203740428e01137638c46ab81c7071e3a1a0acd0a321ae04e43bb89fb2cba2952090c04b043a515a08dc1350096040c022804d007e087408a800d080a10042df8505095a160c29c826f0235040e02583db02b204840814159826a16fc25b84930a290486025840100c204d42df8505022a048410e86af14d6130c05a853904de05646dd83c7119e3a3c7428e710ff235520acc5bf0096087435784c30a72101409a901f024210041378a6b240a018408a80b50a0a424c08dcd4b061e1e3408d81591f81046e08d81598df641647b3411b9d4a1b9421e883910fe3aec74c8e751aae3adc322828522c9040e08d85ef0d5d012e0258061271e05641f2810282b3040c1f180f7072236d2092c15902ba2d72028ccd102b21252025d229036a06cc0258061026a03742df84b1214612b47ca8115023604941b685830e7a505c0288a6b041e45dc293824d048202ec59f825d142e3f04902920d120205cc5438e0084bb01841e5424180c204d40259229036606d42df8f9509620db425685830e7a29ac851820f22ee149c1268125282e045408d80510d5e0bcc12090a30b7e3e54258836d024a505c107813503661abc3bb8a6b022a046c02883df04ba1c0434c91c71376292c1c190590542472cb0e8acf1641097609a84b122ee29ac8518061078e24040d986af048a083c3bb85bf095a1cf429d811506da04940da825d22360fd41c6425d842e3f0412e4241848a0ae4a718f750482261a179c24507560ae47ba88ce849b12c408a811b00a20494a0b86af07be037421486830df60f2c179824d20a63a1a126d571049a4fa2214c4b1024a505c35782450eee045408d805107be1e3437d8671141a085c55c901d055e1c641d5871b239654745a98b5d0b222b2c5a043f5832a03740a981d90f9a20848e5840c87d31dec683438393d62d12179c18b1115085ea6b91e0809704d42df938f216a088c08d80510095083e86b813480a3167c4b79444809704d485a85bf04460db46648a6b271e40141f0806101ba085c8bb90a31f2a435c028804b28b23a1a028c42f09ce17dc529404b8f1a01440258047008258f47e086fb20b20bdc1078f15141d01463c680511d0e02ec46789c121e254fc313952c80a33f0437d82f301ee014405e94372a02283a000c64b00010db609a940d0a4e429210bc21707c108ae3388f04842f04d485a8cc9004e29ac2df94f304464014030850507060fa48bb90a307960f1c830827104920d4c1b6836f0a4e3afc115901d207e0a842f9842f1f82085a115c27107ea08ac7568e7d1db239ac3248d32845709c43728643085239cc7578e6104561c2c31092810fce215c439887d0d12184c75586fb1d5110a632182710852396c032844310761fec88444298c8610a473f8065088620d442b823f0c2210bc3e744298452190c372870b0c424a043f3885720ce4e0443e84430d12184c0328e7b0df639e21face091bfe382c6fc8df70c860194221862123aa20d21f4c78d070704d4187d0a321ad0a3635a80bd041e183c70d425d9496089e19e8d04842f187c10b8e5f1cc239b4324843b20ce37dc4148bae842f152411f864929ee1f9a0b9c271051904e61da8a48826b04e49ea818d026904e609c8227097616840b9830f092642a410b8061036a0f1c28186030706101426d893b12a2544412e43838efe35d4ab0430f8b7e16120b9c5bf088a15cc4c88172844f01843bf8135042e0c3c09383590d6a0f1c9c386cf0eee0e0c99494cd0e4e089a1c1c57107ea))) (q (ReplayFast.packedGroup 6 0x1c463c594808e1316cc237880d0a611bfe7ae8f4908aa3dc236bd08d02163eea36ac3e305ed1b3604980ad20c22034b28827b0216298a35cd651078909be1a3812303d2167c10583d720f607bc071880d04dd0a660f481ef03c60d1c35c81e903de078c1a386cd0b72088c200803d00820f741ea82988d9b16e411183db1f6a027c4d7880d02a11ae62dc822307b64184b0088d48aa706d48d044539aea2a8c99c830d0e6e207c25d84528a8f245c89a43478a8e00bc00d8547005e18240568a15068d151e06183c488a7290c34a408b88a6022a212c4530aa5069e2298424810302040d3446388c6069a232c465034d118623081a6884310840d3407f80fe069a233c547034d117e22f81a688bb11740d3445b88b6069a22cc459034d115e22b81a688ab11540d3427588ce069a000c275000115062ae8540859b1b4416646a787e24cea2a5c4770a9518d690b8634849f02bc12746a38386414a32bc1690cad1a7e094812282ff04a40464017802e05fa207c605081d024631480908d2b166c7e5441b8f16106a349c77b1a3d19f67ed840d118e2c8a335c77b195d18ee2cf907b007e3efa2fcc5930b3617e2304c7970e7e0c9431d45a3a41a0efa2a6c54d034d10ae21588908a9703742b19040810b02140d344f38b46152a14dd42d078d06fe14d81bf0c6e4884279813d005d13ce31b804f204e16d42f1846b0bb513962f188088537485427984e51ffa0a6c31b9221204e11ac30444f3a04e11ac7fe829b0c6e48842798608837f18dc9109059037e3ff4027866b02ef04a406e874f02ee424a335c63724421a5a0dfd02708d63ff414d8637244219f40df866b03ae21b2335c1bf204e11ac7fe829b0c6e488441141d7929e318a0dfc67d204e11ac31b922103ae1a5c335894f037d19ae335867d8c6e488482c466ba04e11ac7fe829b0c6e4884631842d129e3522332c3bf09561c12324c6530c8706942284633a0a60f34743461381420254012460983f6318c06e46038fe2357a2f7c011002e02e22f5c67d042916260e6828919be39220ebc58903ae393a2f4c1f101ba233ca5a45d382ae04fa10ac2150912069a0e9c1d3034d17463798f268b9f4384a2d45cd85561a0a2e1cedd1a3a3ae42d4c6ef1d6d047e08f81508b4f1eec564867a8b33024c419458f897e14022c5cad523dd16266c981cf1a9d160631790728ae70fc40ee45579a521c94669435186a229622a4d0e318d5150e1fb868b0762051228ac77b14bd13460de9062890f121c1de89e4890f1f04547444b827227ba043c087034d10f62438813034d107e38582d687d31e8434543bf89060d6e7e081a6869b1c440d34303883e069a16dc5011a2e4db2134c6f10dde3b42113c3c31aa9069e0d38c47069a2ec41138d0709a233f20d3c2271a0e0d345d883e9034e32241ad8aaa834f089c68383e904d2292c1a68bb105b649ec5a483bf058a3f8c1ea83e3034e0c0a1dfc8b90fbe207c9de9567294a0e6466b435b99fa09a452582db24f62d242cd82271a0e0fa43e98fab25a221bc4f68758869b089c1348a4b05b649146448321188e1d541ad4303903a17ac65d426988962ec4802843c844f09a416d82270f160d3468242278606292c113938704d10c0ea38826984d2311c16d83351a0a599c1908c8884d3150c5a4851504d21ddc181426985b6150c5a483bf1a0a599c6448bb107e21b3c4a990d5253e1b6c3828cd728660f6c1ea86a91a024644328868104d208cc2d7933b19761c345db45158a2a2ec22a1cbb105b649ec28a43bf877e292c1968542877f1e14181c3030a920efc682454985b61e2c76043bf87e233f44218c4703fa1a7419c83bf1fb6300406883ab06ba4b9a2a1d0031911149e19e80d91a3914562258a4a89cf1dec99c44d193b2335a25ec5b31299058e0b18ab1144112de81c8b4d01ae31220e4c1c901b912561de83b90cd5112e113844b169233f466b937f0fa23e9c3e9881f087a0b6cb338d070f46559a225c2db0252048c22580dc87d31d741f4444b85b6335c1948c8908960cf4682966718ce341a225c7b30652322416d966707d110f61948c88819f49ec96c80ce82ab0fcc0aa443b886650d421843efa00a40721dfcb490f0a346a1d7c13d0d2e00ba1adc74b1d7e4604683434d86b60cf4525432388064aaa18ec6cd06390c261628542843f006c01742058b3e41ec10594d700ce42da003c161040a1c940948359000e2d740918ad6840b0d6410283291936599c69482e30b62245467242058e4a0582003c2050be2001c56b816106b2567410f8d28840b08141ac821facce2932102cd2902c20b8c3d68ce4800f001c50494311499001e68683f10a0a04a40468b5d03860584391871f06b203649bf87d11f4e22d419b8121040a34a417189330b624d9cab38d1b0e66001c3b142058f16400c37f8323193505860b0877706b24ae410f835902c2081455d9345196a1ddc8018c7321aa1cdc367844b141216d41f78cc5064230dc19281210dfe54f42f88309197508160e180bd069a2cd20b0c161089608141df8a40840b0d6410f81610b720fbc225843d13ba2cd20b0c21f1412081459a843b06b249ec61b816106b2087c0118cd30b3e0ebc55d9267040510ee10f8a09040a2cd4520808d077f2aec1df8a09200a27121dfc359043e0ebc669878b2006) (q (ReplayFast.packedGroup 6 0x1ee417a435b858a0c6c18c8d7f0fb10c4e50f83d520150c36186812900ba1a7c0d4951701ee424c02480470626005c10a95850bc2005c10a835b0c4a1bec2f5435b802e1d9436981d2862700f4a57430d80ba1a7c0948697007a1d52165cdeb1bda116c6f4425ba1e624e2122c045212506366e08dc708c23712097c5271d6d049e34f805d831a049c094832f02fe005c0d4805d048a064c09787770ede05141cf83a307ed0916094805d0da257543bb812f82520d143bc82bb2c3a1ca202ec345065e0ff46ba82bb073e004c2d8805d08a5005e09480170ace157c01082bb002e159c094832f028a005c2b385650252157c0c9853b04b600ca010c021032503c67a58f5f08b2367200bc017061a157435b86bd01e204ba0bbc2a3059503c634f81a90386416434b80f1048a07040bb424582521a5c522869f20b2599c122854885970aa43b242458da60c3c84986fb048a01143b282a303e104be00b830d0aba158c35b86bd0b460f04097889d0566244c357905904ae45b2098ceb708ca3a62097c35b241a0acc6ab8131025e1b343b1915b062503c609490592a2e1a5a00bc30d01e21adc38483c10d3e158c35e812920b21a5c35f9545018a42f400b935700e20092078c6b70e120f04186869f0aba1af4094918b144e04a482c869701e2512c57c40f18252416434b80f12a420b2a384c129061a15740c9869f0ac606a419e8cd11a4e33dc5b695ed179d168e15b82b9113a168a186c1270d7a355c35b86bd02520cbc1a28e8703da079c13881c302620c3438482a3055241647188e011d4a39d4731814308b21fdc74c8ebf009224d42248ebd09920e52384c6cd0e12456c1a747639baa117c6ed430d8d7a0c341d790591d6e12ac2328d650e010c3635b86bd035204a419783451d0e19d415183af00e629142ac905921560b341864761818605fa35bc6b70aba0cdc9bc86df2cce280a3a3c1290e32599c507472f8f16435235ec12903de1af4397855d0d3e1d1c3b08f75016e52bc07990568ec304a438c8a0f2cce1b7a3aac0f3016d1d1e39785630d7a1ad475e8741866e0482399cea11d5e115c767472f8d7a1ade09486b68d7b04a435e834503de3a1a35ec6bd0252157434f80a50132415c395c5b50e3a42348cf471da33a420a35ec55d0ac60794397872b014a16d43b5871d0dc2453c87b84ad0b06594435e472b8ac61574397966702521a7c05281a90a920b1451786b50e551cbe44789130d5d1cae75e800714111c9e80295fe8e470f0405f47218aba3fca0d4c72103524014b3480610d5f0ca45f541a98e4204a4802889700c2064c391910b0352533445285b90d5e574c42e86bd8e3e1af2391c5050e391c86802818c8e3f0cf421a471d8e963afc19e825c8e330cdc19e8a6c82573fac09582f48e2f12bc0268cee8dbf04a40c9874b1d7e0cdc84845498252064c3a58ebf0666152236ec6df2b5a1b72384c7091d3a1164754470988be119474b46cd9b66117c6dc46b787a60cdc0174619816202fa285c50b011516ee01983030e51142e3cc87ae89eb07bc0f284f487c3303c58687a5182d0de6ada90d686df12646cb434794a21a9451442cb88a20efa14cc445138d09be35283a883d31dfc74a41e3974248f4867410d8e1a2b4206ac55d021902fe137850b03de0d1c06a91bb251e07a40f780bf053209bc1a381e31782143c14b95392a7e12bc2a0830084df0a6406a80bf04de0d1c0f181ef03d20eaca4087110eee203435c89430c3216ec16591b30d6e2f04287871b2a720dbc1bc8ebf0a820f841c083eb2a391ade35a850f178118660f7834701aa1c4405681e308de1c240c9874b085516ee05680bf05322802287d4991821035605f826f068e078c0f783ab0bc21ddc1b1910b15f62eac2dd83ed1fb502fe05f80d50a170d1c2da885d2a49035628580d5017e1a0a285c619017e09bc1a381e303de143c25790f71d7e064c293850a895f12bc7548ec308aa3a7230cc0bf01aa1a0c75b81e9068e02fc0f7848f0a4f3a642308eb4891f010c21d40d584de0d1c0f181ef07560fc424785b520c215ec2c385e10d721ddc3c580d514861cdc38c827b0216103409d881d01a24f448ba8b6e81ab0d1c0f785e10f16123c13781e30756143c06a81928a1f1b3408244af895e116c2308e96895f3a9c22b8e9a81ab035452f448f817e09bc1a381e303de123c2d9812907e20eac830857d1486178425787370eee1e2c01e905701fa496c3bb8d1f2c3a2dba247c129017e09bc1a381ef0756064c2d7850f09ae17843bb848f2b3e149c07e90568a4f4ff43ef83370fa62c349bf8c088a1f04a40c98347075607bc06ac5af0ef6143a05fc26f068e078c0f783ab015a1c5c0c985af0a4e52043888777101a1ae44a180bf01aa123c287c4e72aa2207435b8fa725aa4ff2247c32907e24ce440e881f1f4e1f4c9fe80fd091e1c74595448f8e7a58749c180d1136e324a06aca5f07e216bc2738fe10d8a554440f89fb11b206740cf850f0e761ce43e98fab0b363f6ca8e87fd01aa1864344848e8e3b1b4c7dd450b9d86142c71a4527815a09bc2938a5d0e3a0ce44f9471d8e3a0ce450c471d87e20eac34e87851fb5149e1d581ef068e09bc38e83f120c2161c2f087770a4e45d238ec337067a2c2238bc34703c607bc38b47199546297a38bcde320c1) (ReplayFast.packedGroup 6 0xab431486a10cee189435b88c30fce419c06e856d0a0a0a8c15686290cee0e9c6c58d7300ca053a1d3c5050cee0ab431482a300fe053c752436f9e061164783431f8e123d1a0d6cd8b245635ca00cc6250c4e19dc0d6867703da0064290917c835b3af40f684e90ae23ae42eb87511d8100660f682ad0c520a8c31286750cee0b2c00c8dd1063604f475c8697035a29743748f46835b0ab409e8697005e061c5184019894624dc00c401f89a6071400f418b911e06b20c3c1ff0cee108431586250c2209c473181870fea215c847823f05a60f3c1a980f7011a0f1a0c3c37503fe19dc156862b0c4a189c33a83fb063e061c0c58eb508c6355a0c3c59d0b6a0a8c15684ab00e6061c2eb903d0eda0cd60298ec0830f0c0c13883a7066a0f0406e818708c601fc7b791091e15061e6cb836f1a7e061c1be43a79e22366c4ae8f84863f19dc0ff83750cea0e9c33b8675055a07fc1ba83fb063e062e156862b0c52189431386750cee062c73783cf1dde28a20c5d0eb055a03dc0798899030e24e42ae8335031603747128d9b0973071472a431f8cee07fc1ba85b505460ab431586290c4a189c33a85d90f1a0c7c5138e6f01e622640c38939066a12d66cd84631ee10e9e2da84ab148a12a429482cb0a5612f43c69043074e289c57b8e6e87f716d42cf83fb0bb60b2c34b43fb8c4a4d4452e41879fda0f047708fa10316061c83b43358e3e183a0ffc3fb0cee18940ff869d0f0a0cd21fdc6750c4a07fc3ca901128350f663748eba866b0ab46cb83d908c60cd21eccf5908b2365a1bac677055a0bc66ab84591d490b7e185889883ff0dd433a8677055a18a42f985f703fe0b7c3a6914f07b10b7e33a858d0cee0c0c314862705e107fe1ba86750b1a19dc18182ad0c52189c0ff868501e20bc412e41ff86ea189c3148677055a108418183fb0d7a18ac73186750b1a17cc2fb82710b6e07fc49c885d0e9a0f1c078835305bd07fe33a8ce319320fb433a858d075618ac3128627086a0c8462b927b1cde3b845ad80d102a607fa221c30713390fee33a858d0eee19dc31386290606349c49c80530b6e490c27d42df8e160b7a1ecc25d01e10ece21a86bc86eb19d433b83030766349c33a83750b190ece33a867706060ab41d5862b0c52189c1d984991cc604f42c68a45022a045c49c8bbf19320fec2c682dd18ae49eca498b5a876719dc15686250766118c6cb43b38c4a19dc33a858d066b0ab47c18f6d0bae04f4185864885e324e4693417983360eca0a7c4430c9a35cc22c8f02823f430496f84a9077d008e08f86e50046053a08fc11f0b3e48d462f8179132e0ef436f8c152686444a0bcc0230b3e48d462f8d3502aa344a0bac0af2ad5047e56f8d31096a167c91a811f02d205d40bc85f10d6a0bc40718a3d04f604f419a80730ace13da08fc4b90b3e082c1eb907b01c612d42f886b50dae04cc13d80ad01264aec0f2811e84db0f641ea826c8daf167c91a85e5066b04f42a486bd00e612ac031845085e305e40b4813f12be04ec033827b03d61b5c2a486fe8047008ca38872f0b3e48d44dc87850e8e037419a8b8718960fc417847478b3e48d419a832b0672309cadc8bd88e5f332c9fb86df25b216dc48590bf0ad9008e0118d308e330f34ae2471786063a62384c4591eb51b7e2cf820c869b11647264275869a443413a46bd9eba366c22c8f4884eb1af413a845b08be368a13acd9104ea3d92366c5b31ffa01e43de46bd9b4a3e2422e8f688d6f357474f84591d55037e039810b094a29dc012816901bd1a8673192510076360a34fc45f1aad16ae7d28dbe8a13142458d86a10b5519fe235920508761142098c1311aad17ae7b68f5923a2394a2afc55f1d45168e1e78a288403161c2bc857b0eae229c45888b327a21eac4128b5f20ea08022b2c77b1841157e76684631ac5152690b9525027d075e09981d689970f949ec879d2c9506860d080b2896f3ea436543b388ce02140ed43a3887a06fc10a430d81a2054c26543099d4a3a6422b8eb6859701cc324426387663f6a003ca09000e183a095c0db023b121c12d40dbabfe017406d83090e8d036e165812b00ba005c06d874b023a098c186905886b70d7c7124263814e098c4a1430d8e9611142d989e90fba130402482128597017406d812b002e520428d91371f7504ae02e801701b604ac40690df0dbd04ae8a7872f112d036e09580db04b70f2c74341638d0a1a02095c48701b70b2c05f80db061a017434f812902564484036918f1392194c965868104b6189c3128e6f2abe0f3c3a08b1b1b9638940b184b682570b2c095830d00ba005c0d4812920ae52e436990a4862b40b48db42cb861a416206dc30d01b6416214ecdc51a7e09d46e340db853a0c3402e869f002e06a409480bf059601b44e480b7052a010c18a80db1bce273c2308dec81b704a403680b7008652e4255835b01b60632165c30d002e04a42a482cb295e010c1d14549825a114e6e28dc308b6371a1d1c017095d0c56096818c853b005c0948ffd087a02fc0358717016d04ae186801702563bbc14e8ffd2b0a10f214ec017061a1c640958eef053a225c162831908061e340298d9e853b12ac21e8e6f0cfd04ae44b8719061a04a414e835b02560c5482b412b82521c6444b829d058a09b46bf812b20ca280a14ec29d26a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc46a84690246253c03a812b2446374c7388305142209f46aa417d810604dc0c083e503fe3532077c2250b15020e06e80ef02fa060c04180850b721cc41e686a30d6a061a0c1c12902460f0c8298d5482fb03bc094817d01ba12541e183d3010635544b594e9114a01a411085bf07f903be0be818303c603bc50e41ff941e1d3cb0a40ef81a20a2414981ff01de1c620ffc29305120f0c5aa95911cb9078e0c1807d23dd061e0908e90830705f406e818301da401430480ed219640142cf81ff078635540f18b008307037401781232446089a0bec727046e41ec80c8865030e051c2cf80dd212a05f42778183079a1a8c3078e90846f2194393802e83ff25ac85b8fb51b9e082a0e7c8811e69061e2cf85b905f905f66a683d50b72167c8c3907b12360db47df4123824601a44ab94e920f5048e2dc8fb50446019c1ea94ee822707bc8f24065826612ac38085c280731c04375858c805300b4144808a803f3d147bb84571eb1006600f80190c4a189c0148f2f1e521d447964029803e102c760401f803218ac31486250c4e19d433b85f30c220cb41b280650bae00a401c8eb901560374152830b28e2398c2e0827102260b743f38fb120ce007c75282df207a24dc3ba939b1f8a3a1a00fc0dd04e2048c77d9111003e066c28281bb1c89048e13883b5222239d201cc30b027a00e408b901c805318ac196875d0cee006431486250c4e19d41388eb9005210e409181870fce221c0e7817d05ad073e34486452229048e0e78029087219dc31386250c5200641b280650c56398c75c832d0cea184413882a502261f9c8338887046e048c282855d0ece007c0ff844a82270b740894237a866048e0e78029087218941b2832d0032189c33a914f144e361c737803d119e048c26c871c839f00a421c86770c4a18a400c862b1cc63ae433a82711e3e053c1528fb3039e3bea014c0191d0e18a41b280650c56398c2eb86770032189c1388e991d7a3a9401d90eb05961b047188dd70fde1ed401480dd039608dc6ab402983861574091918f1132355c07980291b6908de8c7806d0aba44ec1c588ce839f363c0c5417d8dc2062a0a1ca5d13f6282c11b8a5080cb0cb41b286270c4a006431586290cea19dc1388e6302fa09040a180650d42022436087ef0f6a073c16e8c510d3a31a20e7cf451eda48246cb41439cc60a9420a80ab01ba050c7c081cf1e51050e73182dd02863ad20e7cf451eda3c3422a8467039e3d640008e5320923b52120c6770cea189c31286290c560064196836502fa090417082a5118a0d8452e860f1e5a3e0478886e91f0a1d9c52483971f0d0d8600c82e1118a02ac4fc42e1865a006431486750cee01fc170929d1add0b8633b86270c520224169862b1cc6184413886a1047a1fbc3da801900ca090433a8625065a0d940be8e9914ba09c41709209099a365c34e8a4e8483189c314924906c905f6120817d24920b867318f251ee20d846c3816082fb090419e812905c224e42ce84ff032613e423380dd02fa249430342e19a3a349c1818f491b0e10d2120c1292492090468e82e1249a037409180f7207237246e58dc1099a342a170cd1d1eda3d041818d0a848304a473182410246037404282e10a9a0f42120c12901ee090481c869d1b910b867b68f411b260b84ab48dc486cb19d43ca432d8cea1e32170c49905c2314218fc2f11d310b5e18f8d9884c30dbc6b941ff82523c0c7888f071e1e11541b093d70dd23c2c6ef8cd1002e27049c94113822608ec9ba8f1e822700ec84781130d8206b616e8f80830f398c35086bd0d82053e78f8f2108b235f20a1c54d08ce0df449c8c5e81e33fdc7d94089896a3a82032ce891aaa118c741405f83ca06e48fb401f80ca3a4a00cc2710cee18a415682a30c56398c02f8019003e189c35e86a10c4a1adc46187e71f62419c1ba8d831e063cec70e80592222053c282943301e21c2c1ce8e4905ae079c89e401f80be00643158e6305460ab431486250c4e19dc308827121d6007c7a28d831e063d2470e8e4905ba050c1308f4d038a0e547a580170992148c2b6401f80be10e400c853b0c56398c31286270cee17cc13881ad01123e042f5801f1c450226151805f21d606b41b280190c560ab431486a11cc6189c33b861104e2230c16e87ef0f6a20bc19680890386061c21384c90ada148c0ff84d3097107fe7098df504c2389a0c3c1ff030e00ba1b2c05900ae390a196c017010a03720d6c05f003218ac1568e630c4a189c6cb8d9b1a8e0b741b284d3115207fc0c3839280bf18ac15686290d42398c15186250c4e19d433b861104e201fc02f84b5035a365c6c988c3099a1fbc417842703fe061c2c6802f0dd236642558696835b017c2318eb480bf01fc7a08f451b063c0c46182dd0fce1fbc7d887b512ba3d1c2558de700be48b4325854d1e9641242c4407f80fe3d046c1845d1e7501fe03f846308b23d5203fcd8b08aa364a00cc62b055a18a43508e630546189433a86770c2209c40f6801901ba1adc46187e70fde3ec441783a709920fec2c6856f0a0a01fc21381ff005e021419681ac80ff1adc46187e720ce360c79d807f029d0fee0f68019074e18ac7318271055a18a435086770c4a1adc46187e71f620a8c1ba8d831e063cec4ae8863063e379c2da84a721cd0e9e3158e6304e2) (q (ReplayFast.packedGroup 6 0x1e240dd877f1c8d02ce00180050b1a088402e802f0166040c00c80af0cf617f432785c505fe048c3c481bb0ade0fa472b86e91cb1048e00287951279040e002858d07a60cc41d440b3800a0174017807181560eda001c123000a163432d80b302460eac038869902060aec00290110442000c7ed41038c4a017401783e701da040c901820680e305cc00290110b1a3b5c195807082e700143ca412380ba446401740b3816618940b9818502460bfa0c2c0050b8a0612091c17300ba00bc09182af0166001417693cd21860d020c2c0051ad60e0c17f417380ba00bc09182af01660684176813e824702cc02e802f0246447c09f41238166189400286b100ba1a640029011005e040c15d8d1b01a24d643cf4103800a017401786ad05923bfa080c0050f2a40440f440e3800a07da059c005202216343ca941b0e5101c6002827280731ee48dc403380d622da00dc2952b1a5412009c77b0309001602e802f0166006c02e802f034200141388a14800b09e400981a10da2001451d81010edd001600281a100ba00bc10180b2800b01740178033016600e415d80050aea057c97240398342100c36892590e8621e402e802f006602cc2ac8777021207f408180ab00720b3418e891f00e2048a01cc675007218bc10a40b38efe02cc07180dd096e0902071c729016609e4009877f04421de4206881f1f560174017803301c616842de84bb0b0a124c36793050a0612740b940e38efe02cc1108779081a207c3e9805d005e0aec7ed93830d32034409f834f27a63b7439440b381c61ddc13c801303421b6c071877704f2004c86a8221073e1a2c36590f50fc220440cc80b3064a0f4c3bb827900261b3c39b86cb0d160884382867907ee06ec233856f074a0c1c72c40e38d16088402e839f0eee00bc13c801300661b4496d95d50ede1c142bf85790b4a1b2c328819904fa0aec35380e30e9a054c33c870d0a02480427e427d84f2004c3bb876f00ba00bc36887050ca21c0caea827d131650e44d3909e84fb052c3a642798eba0bfa137c2b3105a10f2120c221073d08de44c800d22fd087e02e821e8467057c2244227a3de0794b08422184420e3a0afc04302bd0896050815e84430174a38802e841347e43f984b08187003c006803d13050176104805d01860f1a104c129068a3a1a0ffc3c7057107de3c386b11d71078e3178f5083633dec7a484611ee1060e37d812e82ff07dc6a98c5082fb033c37d82cf0455059e34180191fd1057e024813e82b30bd4514414591a2006434141358e960d4475f412baa4a18e2091c5fb0ab207cc957816704f103be0438d510516356a071c1bb0f1215bc3d08e3281c30ffc3d2408d8ace0372019c033011a1704367812b21aa24fc26d83db07aa0f7409a80e10c0a17d42fe8faf1f2a517c396829102221f2437d8451015e093c24483c10ad5038609a808d0d9e048c38086790ad203841d5815f0efd0386091813501c20234077803302560e7c86a877702b2038c1e084b70d15038e2e0812b127e03bc019808d026a1b3c38086790ad2136c1ed84cb0e5219c414885ab028a3ca477186a501c63bf439f4145a31e04cc3f1413581de04ac2e0893f0c11048e077812b0b8224fc304812b21aa1bec34c80e1011a03bc01984db07aa0f6c2e0893f00061ddc367812305763f6c7f28d1b07561dfc0a980d1015652245468e05056d048e09a80af0d6619bc1258122826b0e7c2b484cb09c61acc10a824b11ca01f4055838d0756038c34581530ae504ae07780330d9e0234095814502fa0f9409a8691007104d636785c129c219e447e82c1026a259c7d7417d81de04ac86c81598eee06c20a2c12b21b21ddc04680e1073e1dc42bb413585a2505c8b7412b81de02343b4955528661acc94f403381de02340198203034100ce04680e10d1600cc1cf86cb0b8e0512091c291056503fe09f80e9027a07cc51e80fb80e613da077c01b011a15ac07081bb0f1238cc071c4110d150236070808d01c60aec07781a100060cbc07d80ed206603fc34c86a912761ca42cb81230eb21d6c3bb871b2b66103c4464123800622cc412840d0eee1b6a07fc0ed20660f942de94bb05ea0bdc49483df05921e4449d87770eea1034364881f04663eac3df871b24321d5c2c3849c81df16f49748777011a0cbc94e80e3057603843bc832f01de03ee1d583110efd03be20683a902b2207a071c5bd01c200cc07182bf0ef2597407782bf2cba1ddc36d81a081c70234345832f003616f41d487290642038c42140ef8eee4ba2071c77725d202ca046c145006603bc34584d5078a03fc04692f50b2603bc34580ff011a0d6407680e30eb609bc39440e381de1a2c07f808d01da0d64456880b01f6038c1d440fb86d20fda071c0e101de1a2c26a83c501fe023407480e30426001490b8779015605fc13887810d6a0d6428285bb115a202c4538d891c960b5492380fa81ff0aec0a280330dfa0fda077c3590d6a0afc0e1899281c351c4070868b065e04d42a183c70ad610441ac881a81c351c4017832f02fe17e415d834506b24e1c3bb8acb0db9033e7ea80190f75020e28d95d914d5002604180e1019e16e42cf82090cae41ec10580e901c60b0c00440e181061d84209802e810703bc070808281df020c09b80ef010604dc0c0816f07ca353406e83cb02fa) (ReplayFast.packedGroup 6 0x1e617b82cf00e20644730807905ee0b3c0388191017e3a1203cc09105ee0b3c03881911d52098c04882f7059e01c40c88043017e14140e18617051e077c44281f5084a0ebc42c807910fe074c320866c83bf0bdc16780710322077c0f1426385ee0b3c03881911ea9074e7848e111dbe417442a84248323010c036846f016d05f60be868282ff0bd40bf417d8a6a194417b82bb0981005606c8b3a801f003c00a80b6818f02c4a9280ab014a09c404183fd059e070c0be82ab055a0a947318e990606074c169939b05ea423c7f6959f09b2031c23087ed062e06444288e8704c637ac7858e2106be0c1463742638a0a15420e9c0b107fa020c13880ab2a4a05f41558e990606398c1678505038603dc6a983cf0f52423a0bec0b12a4a05ee75b82cf0162149a07ac0cb088a03d2065c0f50ca60b3c09181d30d020f04131841504fa07ec0fc82bb0df205ec2968213064205f406588f70692101c17d426381ea194c0e986810e260c3404183fd01223fe4052809901560094230821185ea09220e9c0f5059e0bdc00c81d3017e01b4aaf80712595074e07a86530246074c342821107560b3c313862900323ff4315830d01060ff41a2827d07ee161c3bb86f903c23b845b8961f28aa472c507813f01a2107428791751609084600c8ffd0c56189c167946f1dd609f437c88c506320c842e98a0e83a70b3c07a8653065a048a07ac30d01060b3c17b83af0a5e580c07a8091242a07cc0af804906e641642d140f585ee0b3c1d7852f04fa084407a955f0d0a006439182bb0902074a07ac2f7059e0ebc297827d0e26020c13182bb01ea05ac4a1848084c70c3417b82cf075e14bcb0186510422020c3a4871504c61a0424080bf07160e241f1922e84c70f049f9899e84230b3c17b817b075e14c40ef81f3090201fa0f9c62907a1078e1d7901e801712ec16782f7001626842fd41bf87e24dfc19e961d0fa234f4ab28cf6835f1e1452e416b85ee048c0b38f78825b346c9b2812d0421036e15b81bf0571020e167827d0106112418680db02d6118a041c30d01b605ac1678083025d050e167808281b7078c31681f3028606bc18680db20f2138a06dc1e3059e09f418681f302860bdc03883fd06e21ddc34c84e304860bac1f580db143a27ec1318a4883c7050c167830d03c60bdc038869907fa09f43bb830d0a1e2d74686840914a907ce0a182cf04fa07cc224c6fb0f7246e4058812283e70c3435a8143035e0b3c0f183af025e029c058844924ee0a542878c0c835f0c340f182cf017e1864156812e82870b3c1868465205656bc232830d2052057ca4782cf03f60eac0f981af04fa0ff437d905902851196167827d042a118e37d86250f7252a433d446181ee031c7d0445b92be031409e4457859201c2001c67f0005112636680028047008c00144418dbe000a14cc299000510162028002811b0234001443b891e000a06ac0d50005109e3888002884746cc001437986f2000a210c72b0005106e38e80028833146c0014315862a000a20ac7210005104e2a58002882318ec001440f8836000a201c43b00050ff64978002838f071c00143fba106000a102c205000506ce0d98002861f0c3c00143f78a82000a1f4c53d00050f9e956800287bf242c00143d38f26000a1e8c4e500050f0eb308002876f1d1400143af901a000a1d4c73d00050d8e1b18002874f177400143a58cce000a09bc13700050e7e2208002873b13ec00143958a8a000a1c9c41900050e3e5358002871b248c00143838bca000a1bec95300050dd628b800286df135c001436da592000a1b4c8ab00050d96b35800286c3599c0014359a90a000a1a7d2d900050d16933800286832054001433b9a9a000a198d23f00050cbe89f8002865b4a3c001432ba522000a191d27b00050c867dd8002863b41ec00143119126000a186d17700050c2e2f1800285ff425400142fd8e62000a17bc5b300050b862ea800285bf155400142d58ac6000a168c56100050b3e2ae8002859b156c00142c98b6a000a161c59d00050afe2b3800285771e2c00142938b6e000a145c5b9000509f62f0800284f3177c00142758bb6000a139c5d9000509a62eb8002848f167c00140719d6a01c4056800310ba1524120cea508aa3a62038c003015a027c0558241231e194c2f0880d00e24a3c37c86811f761a14085851880e301c4120c003015a21742a4812e844307d40f980ab017d087e22d8eb6840f121c1e581f78ba23cba0f4c3230005068683e83be830b23843394173884620ac01441039e9636742328f7c82033b748a840ed9c3216ac8a840e38e6a0582059c63301b9025e83080028107020c001405da1ae000a017d2b90005001695d8003800602cc0e180050a860f1c3e340038206040407183e30006001402e802f02e603b46f78185048652ec19d8c030d3206044758095048e20b404b80b30386000c2b88274830b0014080879e82e700143ca80050b1a0aec08080e300064044134879f1a360c347f2410381c60174163802e8203038c02e802f253a0bfa059c1030d15000e00180b30546040c08041238d06006433d410385fe040c0b990028207087c0d040b3800653f4ac283ae800702cc00182ff00ba00bc94e849e80070bfc00c800500ba00bc00180af0cf6193c2fe80ab055a048c2b783e90442))) (q (ReplayFast.packedGroup 6 0x138426384ac819b481402a811502160b841348007019a00fc09981eb064e12a42e180df81ba059c29c8edd041e38c2066d2050216044409f894f008a009407c817102d212a42b683bf02ce0d5202ac11702160444134800700f6009402a80cd01be48140a484a9077e048c09c814305aa29dca9f83b28287001c90282e102920efc0b385390ada33544fc9203273605140a1413982720b5a0a1c3bf024619545678bea82731ba435b40df800e0444066807b00aa042c012826901be03c41f48109077e1a0c12182a90bd104260f1844d0952040e25f856c81e3172c2b684bf0b9249f206fc007019a01ec1708269059e0b540f8843101be4e6c07886eb077e12a49d981030eea0972078c2e1028a1e3206fc0df05521a0a06fc0070dd6347438b8d26819b04cc17a83e90b9a170a03dc01114c101560888115021609a40038327004a0534254805500f6048c0b386830caa45fc35b80cd013e1ba416b40cda6ae090c0dd878d2736496204fcfe70d7a140421a407b877e18d420182d50375015609982f521f20fa41844007800e00c40788055221a060c3dc91d1061101560188007030601543dc91d080ab060c003803100aa2604131405580aa0bc474c902b05be06f202ac2d503ca40ac0988e9921d60bc2018c1830df600c401a82df20560c2201ac6fb00620c2401a8007037a4432018c035000e060c29280770062460c8864031830609a4003807723a219bc01a85250ada01ec330904921da1a6437b82bb0eee015416082c7037a050c0128147029a163c254803102d60eac8e591051d7e3f6c32f40558306001c03b91d10cde00d4292866120920aec37d805480f71aec0b8807a80ab26ac14d81031f225414a3240358df6001c0c1826901060b540f281e720560efc44e90ed056e541428f84a9027a42ba003c18305c209a40b186fb05761bdc120813901ba00d402a830901060b540f781eb013e033444e8301056219bc1218ebd0572001a066c1ef061222744e48295002e287204fc62d21e21ad4271953f1eea0f8c180838504864eda02ac163030604e406e8083006a090437d83bf00aa227401081ed056e541450e905901e60114849842080ab020c37d83bf113a0aec0f8805507821d2c081827f28c9015604186fb077e227415d874b07f2040c12b905906a100d60c1813901ba0b540b1808305760b841348035044e0b042cc84510cde54fc19182c700aa04fc09e82f901d60bbc17680df2a82035202ac32303de07ac04f840701aa0f8c2e74035830604e406e816304821bec1df81d30e66020c15d874b015607ac0f782d50dee1bec1708269006a015406a8ab702420c8c18e820b052a19bc099826d08f5015604f80ab01260e2c3188de10c1a522433183db00aa042413340358126020c0a59253064609ec3e28105019a00d49d141d3813e02ac0f581ef05aa0aec31690f10d6a138c39682e707c650dc27a8a1507a6101a09cc13902c61ddc0c182690df60aec120828d06120b7c34c85232416122c249844f034a1134b08813b027a074c068861305420c8c30692530e360bac68d85970ea622bc42084a106062d72175cd1b16a50a8609e813b007a034434c84e301f223ec1508cc303463432150c59705420c0c5e08ebd0aae0fc4633846d19610a862cb8dae851b060c13481630df60aec37b8241038604e42b68309113a0b040a1830100da45a433782c7051a12a46e88bea851b3afc25f80250c2601048329464828704f408884a903c612fc17c866e827309040b186f705761bec0c1877706120bac09c889d1ba20c6c5f541398d320c240e182df089e3e8c098913b29ae02d402080bb063a050c189831b09c604e4150838b0519050e227913b0386535c18e82df05f637440a142fb889e3eb2175c18304d2058c37d8241061206940b186fb0482060c184807304d20b8415d82b90386064c25493b31d7e0bcc71842b98612088c139840105231abc09a4273a31211340f1424182c60aec0c1902b22b626040bd82df20b204d20b1c18302c609cc4c082411c610a3e858822284e7058c131c7b902460c22120cea505e2355c74c845f240a3adc70081c50825058e3dc86b102c6060c134878d0482078e039864282c7048c21c818305c209a434c877702f60c8c3c681e3253a04ec09e82ed060201c48b489370eea0fac14881631ba219f2124c43500a238920f1c1110c85074e21c806d060201c405c81a52355060e0e9818303c6048c329807884832fb40c541e383a604ba0c1c18303a726040e9902b03bf0b0c19541d38df6085404d902a82f7057c886416b87c63dd405c95f50049058e1d582b1090d050e5948817193503c637d8826818f1bec13e40a5a31e291409e409b8586025a03cc2411d69003e17b8275075e11fc18586850a5d002e038800f01620294201800b086101c60078079016205ec16783af00c20bdc186807102d603d435a80071d4101e600782cf0162020c1868271018e04bc1558e630c463ae4078951901ea1ad2007c079001e050c23a8ea481231be41c7400f859e024403c82f700e202dc020809b025e0ff4167808305ee01c4007959f0ca6058a0bece1706b5058e3408e6f0491026e13e83af05ee14bc25786830ca20aec0b1409180f20b3c17b806900da026c80f857b04e605f42574079861a010c03c863707a1) (q (ReplayFast.packedGroup 6 0x5f61fe802082e318f4334887b046105ae2c0830882d33a940b1c69f1d6d05764f3913a82a30e6c67581971789008e0118192829f05f49b940578de2015a0a4ce49069a353a064c2c90959021e2b6806b85a201ac16a80dd010e0322090c2c3226a1aec2c2804927d5032616a82d100d602ec6ab4087810e021450e406b85aa0b7c1688369000e01ac052814f016704f409d806d20d901ae168806b0d0602cc184406b81660b441b4800705aa01ac09f807b936a0104108406b816601ac03d8121077d01ee1688369020201ac06784ac80d70da405982d1000e0b5406e815100f60524ac983cd0d4604cc01e806b1cc63c7c7948efb1bca3cfc790407b85be0b44161834102a2154c1b480cf0192160c059800717c60574006807b007a011c16d8eb905ae398c31390f305ba195436c8261083a094a0aed3f706d2033c06486e5000e04a407c815d1cc64fbc816820902663ae435082d704c21074221415d81924fdc07c82d306d2033c00381290c561a0432a902d02663ae416b82612296355a0a8c0b305a20c22059c2d106d2001c16a815f136a13ac27690270586040426e8585019202cc9fb8ee101f1053e255814d8e020002087c705021e1c0a0a4c3cd0d46053a0a3c38907160f8c918412f817248e401e8210823f4234097811e82870aec909413985aa0afc2a4412f800e1c02090c13307f5047e8c7908d0e0903b637a830e80b3091c13c40578de63dda016c06d126e4232004c2d11d7200a423e80090d6a00b43778f7a805b058434e812e801300a423e80af059a0b4415f808d005a1c1c3bb82bb0d6a0f3465c800902c23cb2004c057082e34a4ace94d516ba00245e0405780462d8cace8d34805b023401480af19a200b41dd8c1e805b0b4415f8029015e10d435a83c91e5900a601482bf016500a66ab82bf01ba0b44014824d00a200b41548144805b0afc16882cd00520934028813d005a037402b8395057e037416884ab0dd603b202bc13d00b20e5425586ea80a304f405e818f0292091c191811e805304e4138813d027e00b475c82cd057e04a40288045046a04843778e630052015c02d8e5108e23932090c2bf05a202f4166802303fa037409482bc80a30afc01680dd1d720b440288121059a0afc06e805905a203b635a824880b304a4076405180b23344028815d0646342a02cc13d02521bbc0a18e631d7a0f6475b802924c212ac02c805b1ce504e6138813d005a3ae41688129086a398c1ec8029095640ba090c13d0252398c1ec80290956016c70f402d85a20afc09486e5027204f40a3846b08ee1c040908395078e05d2014c02d11861fa401441218d6a47748e683cd1972541c0908f23039e3bb20a3c2bf01662afc09e41459c02050e0e88e86827304e404682d10d6a35846aa83b902c104e615f83c6825f1c94686412b81ba046e16a82cf12b5045623c9524800701b4021800282030b841b440ef88163a1a00ec2c9003a0d642a4409f813e4f4c00e40cd8be61b0a04fc01d027e025c040c2c3242d00760978079003a01c6329812280d701ac8d3403b9b8611546e0401d825e09f437c8777065a01e421c80a50136025c00e8587048e56d408b803b01ba01c406585d3011204fc8e583ab01a245d4071403b84fa1be404b95b501fa449c123809b0eee0cb475a854d17822d7469485b107e20754b0d401d84fa026cb01862705ee0f7c00386f90e5a0a5c35a870f019614cc06e807706ca00ec7fc82a501420ab4553905513ee06dc00e80f902fe1534300403b8df20bdc04d96030c4e1cb4387853306ca01dc35a80cb01ba0d4c14b827105761ddc38d83df0dca025c2be95b5256204fc08590e9267a075c07c82a905a600ec2a68201178100ee73b8e63025200ec11c87eb100a275c19f403b810200ec6c240658c9e048a02ac2190865007e03683088003000400f86830032169a001d1930005007e00084b1027a01b417084b30276032401e8025237e001c00f80f900aa037416781eb0156079422881512ca239042f983d704a9015609e813b007a12c403681c301721bac170916900aa4e6c3ba878c80ab0a9c1218cd106d63a1a00fc0070dd60004258813d00da0b84259813b019200f401291690882050c2778cd103d645240b8925301ba15b421a8831025633dc1d88f2c80030b84085811700aa033403284ad0b06007c0008309000e1bac06e812902be100c04f80f901db07f415e80228003000406fc15f22fd000606681670286048c32a86830216045c02a8065022a001c3bb80010a12037c068813301f204e40238d1d055e0eac63f949281bf04fc76e9231079e2b3c6114001819a059c0a181230caa042c08b805500ca0b842568583003e037408a80070d6e3b540999231050a037c077856d0d7e14141c5810101da385470780011c5103be16f81ba813f001c375830907d20f3c634401f800e0b542a4809f04f607bc05581e50d06594400f826704a2046a04fc2d50a9209a4003813f077e04e40b38683013e1afc0a192b701f1019613484a9019a0154085811104d2001c9d982cb03c617cc07780110866050c07c8065027d050e17082690f1a41fc10540ef84d2099416581110a3a129408a810b000e009426382d50a8e03740dc814309b2011c3ff904501de046a0a1c15f000e170a066c11105c209a406685830292) (ReplayFast.packedGroup 6 0x4c87b908d1d82507c02940db81a61a0ca5c8309060219641bc40d782ce0c2206ac269231e227487b802d1d6e39d41418ebf0dce05c2069c31f00e204c2067c2c305aa025a063c1b3003902fe0a981dc814f34d45e38b6307fe597201fc205007e538c9c991888137130c08140918ada0072047c6f906d102263bb827c80f304441fd4049809201dea4782d122b50126024813d018a01bc4a7844101f220047704075838606ea031c063059a0024a1285f304960acc03a83ef0375018e2b68525242e0efa030c13f03fe095c0048076809f004c06e404d85a2025a01dc32d05761b3c4b9830e80434dec4228bc6802f2d0462080d71491004e00b8427009e005c0268021024e0afc0308063016219e401d821501b60eac03c80890b5e1dec27380130d8a50ac40f819f033a0e0439d898504be3372044c07919f657ac78d407997a2029c2d6843f0d89018e0268021066e013c5bd804d00420cdc2b28c21009a00843728063009a008409383371615018e19b83290b3624cc0968cf90e761ce460392c312821a6c4d8404f809a06a4010404d802e01840c9807f002e01840c9895f01a206cc1d582bf065a008c5e3804f1a422d8c4c485950a9d008600b82bf012e005c15f802108ae0134a4f81b3009e018c1a780fd04fa1ddc1d7895f08b60cb4030807f01a603ac27b8073004a1ae40ca8079114e3e9c45a8089011d01e60108063002e0afc0d9834f04fa0184101807f01a60f8c4af80eb065a115c22d80790b0e527c3bb81e109365234aa040898b5e086a03fc2bf08ae47ba03cc34f008e03e4433840705c9018e0308063048e041203bd2150429018e1c18016809f005c15f809a809b005c4af82bf08ae527c33c803b042a12ac380948f05920bf2010c017084e297c3ae85150b5a00843ae80170cf20afc05882150076018406d83ab06a21b12010c04d00421dec1174021809a005c0308a1d0ef616b43ae8a510b2e00841a892a511723eac3ab875906ce1a64514832514160a2c17e860f07ea28da026c017084e297a01dc017057e02c42f340178076005c044827d009a013c03f843d0df6416481380d4809f02fc1568090809b005c13e803b00c2013c02680bf060217fc2f9865900c6001c55c404f84fa29140678320809b018400b82150136256a01dc061009a00ec027889d204e08dc8ca82b4809f00ec00b804f087a010c03b804d00c2007401080890866141c1c8404f807601e4027917e80f301e400b8089018e416406a40c7802e031a06ac01d019b0f3c0ac4079a31a00ea03bc03b009a005c044807908a60aac899807680f337146e1845d1a7d01de01d804d055e4634158403b809a018400b801d0042022403b84af00fe0aac03c803b1b8901e600b8089095e018400e80210722031c17a4077803a01dc10a83010bfe17cc32c80790722063203ccab9006a1c1203bc36f113a00748c78899148a01dc2af8eef0a2901de00e80cf1dde0a046e88a36809b018400b801d075e013403b80cd03ea108c44280411cc601e47f7918f2a7e06c41c5814f02c101e600b8078819b0074965806d00ce0c4203bc07f042a07e403b8898809b018400b801d03260354026917f01e607e421e80cd1fdd03ce00e819129c610ac842809081ab00740fd80431109005e044806105aa005c97a813f017e07ac18e80d5241a43f41c5810481ab03cc1848089002e4bd416a813f017e07ac08d86810c9e03cc14b80d50df60c3a06ac13f03d603541c590e10daa48c208dc31d00c2557c082401780c2005c16a8a55025603cc3eb811a82570aec09a411b863e07bc76081b7123903ce030808901e601b409f8021038604aa079c08900c22264079811f027d03ce030908d0326114432e840f01e6022408d80351dba0b6208dc061211a226438240f380c20b5404481c30a6e04fc010812a8113022416a811b02ae03cc0f781eb012602ac14b81470c16398c0a7816117e60a1c79640f381120b5408d8aef01e60c7a0abc061004203cc08d80890386104c0ab803d063d055e849841a81e7046c03080a511320084079411b82ae0224030811b026201b408f41578612022416a921681233a9410f8eb48113022401e8061003a008407984d908410226044807f0bda10f2044c061003a008400e80f308a222642f99131042a136401e842080c30b3c048801d02fa018404882cf003a022418680cba04e549482093d9242e10c4217902b1d7200342f983471202141c307912304ee2872044c089012200c4030830d2a4a410490b82cf087a1c042558eee81130cc40308091059e00740448635072102260488061242e4104a9282cf0539018604882cf00c208540e884ae80c30b3c1a283fd039e024400e80cb0d6a018413e8079019e10e429695b500161014044824520b2183a030c2cf04fa073c1678091003a0d142bd82f70a5e10e400586b50112183c04183fd00c2033c82c832115ee03dc0ab81770e81073e167809a814f1dec5e84091857e073c04881fb088a10f4240804d03e5024615f827d084e029c00584390122003a0e8c4390015073e30c82bf2b5e19e407a83c4837b0aec86a40ed800e03b2095c12b026222645228131059203cc7778a511dba001c37a83b7096506e600b8134836f0c0c5284183859e064c0f288fe828f0e2c0a3923106960dda06ac31d01a9)))) (q (q (ReplayFast.packedGroup 6 0xb7c81380df05662274060805e808f007401c82f702020242020c3b7019200e400e804106d215b417b8059018a03e40238027227203741f38081076e00cc29285231d82507c02986e50cca1c0c08786250d66138c13892b10d0e38043018ebf0c3e04943af888910ae19ac11f83071cb5010609e8033805e010402b87030c9e023c04186810c560154760856500720da411983b708161b4c0199631025e01b403c40839d8200bc205808280af00bc760840b00ae020e1568e8680af0104017808f0c4a1a0432980ec80ab023c01c839d005e0154312827d00821bd4a0f91690526416c49e4055a53e0102017c03901ba00bc04180410e0e1c1402a808f04fa01b484686d309560cc41cf81bd0d6a138c09d840705d203940b6402f9d7a0104383808f04fa00bc0358581061200e4047804100ae1c12017c02f0107023c020836904fa05ac383402f84fa45a4020808f0e0a02540de802f211a147419886590da61c1c29d8ec1081601f404194670c1a14fc91986008107038c91982e280af12ac05940418072023c0208271015a0bdc02c827d0d0601ac06e8ec1081601f4103805680830da4020803901ba023c13e8ec1081601f42b682f700b2015e29d84f12466349a020cec104fa023c020805701563b0202bc0950142102c08980650dda3caa020c08f1d82102c3418c1f00ae07dc13e806b0b0200e404785ef015a0bdc02c952b0d060c2488d86b1010601b402083770f6e4502047c0af00720f2c04c408380720f2203fc4eb27b100f6008803d082101a6292827280bf002c2b6808300be0c240438225001603748868eb90b5206ec0a88e3080bf002c184819302d2017c021939308663b0447f85f7220212c202ac68d00fd00d604781930026037401a80ad011e10e4233805500d215b425782ab062a019ca6b809721461bd40bf4069858601a4018805c80d310e402a8013006a02b404780690612004c5d680b680d3015401a808f005e004c06193930171015621c80350026023c02193930fc610cc0da8ebf0a2602d40348e30806b02c40b19041058601740b186292262409c047803520b20332006d0270e0a0154369800d19d1023e21c808f006e05a2047c08f0176116474c40bb806e355a058c439063d023e0098091003a01ac00c8225086500de04793d30026024400e806b011e0284886801301220074035808f1d6e18fc27684eb014209c43728433204e18447318e01266a00dc11e92810359023e21c8013012202c40478308816310e405884b0817310e481683088163004c048801d00d610e4099836901620c2437d80b785560842058c01301220da400e8101058613742c2803127a6129c380408980760aec1ce4005811202c40028afa8163004c540801d0076191c058965d17820b0c5e894a5103e0ebc34a40b180262a0400e83ab077a2dec0578679049e0e8c0ba40a79312029a056c087003a02ea00dc271079a006a020c06d008202b2043c00b010d02b605c8039016d02ae3798eb6813f2d4c6868d1f1776038468940838eee0da2037c77701061a4c01d80ab015a027c05883310fae01bc36795b30a460c7a037c693010600ec3bb80b106620a4c02c806f01564a7c14980dd26b61894ad98773127a58bc340915707b60f5434782ad05560e1c46781c722a237ea058c7770d2601bc041803b073902b604186930eee4e1c0568693010601bc05587e3007603741b0947920d241bc8bf837d0d9e06f4a93814907b60f5406490a30ca2083c1ab80190796137c31940ad94a21ddc13e80ab21d61ddc0418693270e00ec03780dd010a06f48b48523041e353a055c69301061ddc90940838f0a3472037c77700dd01fe316810c80df002c13e40398016004c037845700720854067921504fa1e3400e895f087a523c3bb80c7078a4cdc137825925a607a4375873719a20e8467b406f801600744af8457027a00e421e8215112a033c002845b01f2441c90a948f085100e6005801303be002c22b801d08b604f44af80390442011403780fb14ed01be037800b08ae007401c80ff020901be005801d07520ebc13e80131cca0dd201cc00b08ae007422d813d12be253c0378039020e0d1404181ab07fa03d4109858706ee057c35a800b04fa1ddc06383ab003a257c068807f1412153c071407f801609f43bb80c7075600744af80d1002601fc2a785091da501fe0058013178213cc7c58f53099e38a201cc00b04fa0ea400980ab007240dc8358653019100e600580ad069e02ac00e895f08ae04f44a7801300fe00e40e086c71dc213dc315936a815b02ac00583c5018d02ae00580c7078202ac14983df020902ae005801306c5002e15f82d50156004c820800b01a502ae15f800b05aa0b3c0b4895b0261002e0f2800a81270e641cb8e2a8017024c16a80ab022a002a055c2bf059e004c8c781670305002e15f8309001607bc15f82cf000e3a647188eb91d6e185406a40938016004c22b80ad01260b3c055908d000102ae0568457002602ac34181390611002e005801320060cd2005c00b08ae07bc04cc0ef1d81002e07580b10132002c13e82c300260afc08a80da81d703ac149827881d70cbc00581b88163442c009833481330264005c2cf00160e9c21c896c813309f40588013013203ac184816700ca507c14840eb85aa045204cc0990162) (q (ReplayFast.packedGroup 6 0x400480131dba355c7439569000a0ab400f400f947e003a010c0130111007600082c904460f741ea83db231200240098243145e484471f9059008a0a3a002c0010009006e33c80088033002c2b64011800229240cb8a0a801b036429f400980260472002c2170169000e054809d0049000601080010eee00cc13e813d00520062000cec1001a0b240108009048e00b4000803b05fa009c134800500060854057803901ba00747d480a71a41000e0008021007600240138269000a0fc412385870df2000c85180fd08ea04fc068801122ea2dbc9b19366802304fc01c80dd075610b40eb880e801b00b4010800107860e3c37c82988013008416482750002003423890ad0076009c17e803906da09e43bb847d027e034485f86fb0012110400880dd013e2e641de949316c63ea457d4011800242fc16482750042003413c86fb0012110423e813f01a204f407e867906da00ec01c80dd05fa009c6038b7b07e20f849b387df0fa621bc585400d859209d4017802100020db401682fd217e006c00880a305f20684015800d28c100be16480010216124ca3b813c803700041648275003600ac2398018805700b4000813d094a120a00dc001217e009401082c904ea00e406e82fd256200ac064870108e6111c09f802f01f2138c106803104d61a8c1e6801b030d00c616482750002032423982fd00720182017c60d0d561aa40c2402b8592008400090bf004a09e413a836d005a00ec01c80dd05fa009c37b8009088224340d080af005e03e4015402f859200e41f185851d8a13141e59488805b008400082c905fa42fc0af9215220e10dc314862f0e0200b413a8479001204f409f84410216129c01280f922ba3b82016c02102be000416482fd086e0864314803b04d200b4222800e805b00840af800105920bf421b821904d218a43178701005a02bc8618ecb095635c2016c001004200ec0af82c905fa10dc013821904d2001412386290c5e45b490a803901ba42fc01690651842305460680e1161500860108001059a0f0c222838f08320ebc8eb8117213900b68fc88b72145008601c802703760082015cedd013d008601c80dd004e008471840298066000423584710cc9009e01c8001004e47ba00cc0190052355a013c0af004e096a014c027000202bc01c825a804f0004057801d8072121a00ccea5000200e403e8027003a00b4168813d027e006401783bf005601dc10e802900c6012417291d8805f00e481f802f05520f2a017c07d1cea193402d80010252494420e850a80330064718402d803238c403e8001005a00bc1618d71027d00be0008039005d00b60168026805f0bfc1b681ba805b00e41e5402b80020b3403a40278072037400c8e3100fa04f409f894f0289006600c801d03963a1a00cc07d00320a2473192250002009c16880190512398c03e802d038a00ba013c0190512398c0ca807d007200da00cc19500fa00e400c802724a200ac0188037887a480c0e4403180fa0004168802f807238041bd8050805b023400040198032007601c80dc8033073475a807d027e07147528e0101a2000416882cd00b604a404587b110ae3ffc01c80450032002405e818f0d32523c12b802302823a6473185110a1a188c0b98229034e16443cd848d10310066000835306fe0dec731829f047e188c3108f7b08ee3d22006c14b0e01000e09e8001100e0c82000c01d001a00bc0018033012a09a40168019014a047c0004019800600cc00680190c2600e400e800704d200bc084813b005a45a405082df0a4a00dc07c80010e020a947fc876500623afc6e88093190100c601c801d05be00dc0018033001a00643098007012a00bc29280a104d2042409d80f9005a00043808ff901e202f41a982ad054a1b9413881291ba23a340188e5c806f000c019800d0032184c01c801d0136001c13480470b0a1244017802d22d2025410686b50002494c11587008033000c019801d04d200bc023810b092600b42594003805e007401c8003048e04fc09e80c501d201cc084802480070064017813d09560074001805d000e0532001c13d003200bc2558003003a00e416182690ada3b0433285232b66014a00cc02f027a00741658269007200bc052813d00e6007403884ab207a0b7c32990eb001a006409f8ec108163a1c151804105f223d40b2912d24a500c630e82dd067e200c11d402f806200bc09187b900ca003400184b1006e0aac09982108063000c18480370062015c01b800d055600c437d8003042100c60198036801b00343418031008600cc02a8057826640b202ac00d0d06010c01986fb0072000c03d4043806200de001831e8063007400686830072194c05991fd095618943818269059500be0018308801b0074006802f04d2021c001803906120694059400d8262000e00e80570006003402a801d240a057c2018433036a3afa001c00300aa007490280df02be05ec20184330dd617cc2fa86e3200a4d0c228805e801b000c02a801d240a057c201825c80070154813801d00fe48140068043087654940018433010e00dc26481b504e23afc7318dff083e3aba006c0df008e007400682690062152409e870109ba129c2c2400d803a037c3eb800d00d5015606f8143003a015402bc06b0a91015602a801d0a920b7c06f800328e2017a02ac01d0a92) (ReplayFast.packedGroup 5 0x292200ac003000229743c28a5113a222cc41284848027000c069401180060e4a007c0c300790036000817c8013000c0294007800201b4a6b40058592000426e84ed0241000e008800d0006001401d8b412882001c1998c40800f0b240088005009e0bf4006800919ca056c1948c812b5a3f941628497196900160068013158e00041648011010a004c6ab8005032600843a584d10d5e3afc71893b505e5001600880850006003c6ab830d0002004400680130c6a2eb474c8db520ae019c00280071d8201bc1818014801f000c00780010006003400b8db4801f000407b4003859200440068013048e09d41a08cfb158e0074672963f196a0f9419d80d100060b34672800f19b9000e164801f07560034123834119f6004c563801d19ca58fc65a813702de0f9419d82750012006400d80271f8a039c0018024804f0ccc0084025a316002200fc00105920034123834119f600440098ac7003a3394b1f8cb5026e05bc0c0815307e609d429d82790eee10340ee8821010a1f3416681d90326065446a937a803b0b24000824704ea004400982fd05be4fdc01a8085119e0f1c7428d5501862662008c00114920036000800d0022008409a40118592000400683ed002627bc225830d002227ec123827904ea0d041b6877714be319c505803f00d2007406583be803b0b24123836d04ea01a413c86f900950046000830d14aa59740ad93bb0eee14543ea827d0f9a14ec479801103b1003e0428028801b004c06e8001004a004c006834106c20aec01d824704fa02144798d57175a51e482b400d859200041da8025061a0fb4009800d048e09e413a836d0eee14ec042800f1a5207746338153178204dc01f83c71aa9003e1648085048e09d429d82790eee0ed41f6884f0592021412382750a7609e43bb838d000e007c66180bf026d0036012800d059a006c222800e801b00941868085003a161c013806f001a0b8c014c30306863a62013c085076a0fb4004957d004e207c7d580290a9a597442781dd16a62cd4565875902a6055438d869927e62c6a014cb5d2c3a343200ec2c9076a009418683ed002609e43bb957d103e009c00e8b5d0666567462c8fdd1989007616482750a7602141da82790eee55f441087cd03b6065c0ca881f1f560fb42c9965d193e1d5c57d8b350e364ed400e8876804f34a4b2e8b6e804b00041648013032600843a5883f11923afc1da819b004a0e0454b83330b3634a463582c306b20bf413c853b02f21ddc89787cb1fba334a012c0010592064c00980211192066c1da883f048e09e413a87770a762a2c41087cd02f2076417e81531a5204dc20b8cd2803f))) (q (ReplayFast.packedGroup 3 0x8c23380851ab200140094007859209d4006800100220db41c68127000e0cec18e83e502ba004a003c00d0002000c1c681270026003c9c991f7000e035c0c440118022000c00c8d268023003402e8015024e0374008801700330cf40064017800634f45e783a503463342008c75d002100560118015033216bc00b8fcf0e6e0034001878d229e223a00bc8530fca43d200ac00d024e0372006c00300020034802818a80170b240058274801b005406e800d000227ec0008a0b000600040d780030002294452e80170c36207a00bc0030002297419c93390756294434e8d1b01a2005c1d68f9f143a0d7452040178002) (q (ReplayFast.packedGroup 2 0x340028007067a2db2003c00700160374006937f0fa6207c001800d151608b2003c003001a0cf468e4001801a000c000937f0fa6207c19e888f02322f3c67b82c5037e547c5f68d8d19a10016003804d001e00040068003024e001c06180b500da4e4c04b800506120194258400f801a049c06e8007061a) (ReplayFast.packedGroup 1 0x87770012400c0068003111d00060068003000a091c00c8d1d16da0ca42048cad0d32401400040058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38935 : (runProg 6 (evenMask 217) (s38935,get4 s38935 0) p38935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h40 h60 h62 h80 h88 h91 h96 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have good : Claims4 f s38935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z694 u13 13) u16 16) u30 30),Z4770,(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,⟨(R u93 Z1593 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z156,Z3800,Z156,Z156⟩,⟨Z997,(R (R Z4934 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1866 u104 104),(R (R (R Z5529 u60 60) u91 91) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2678 u124 124),(R (R Z7422 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z305,Z4134,Z305,Z305⟩,⟨(R u24 Z1151 24),Z5075,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2187,(R (R Z5776 u60 60) u124 124),Z2187,Z2187⟩,⟨(R (R Z2889 u88 88) u104 104),Z7585,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z502,(R Z4496 u91 91),Z502,Z502⟩,⟨Z1352,(R Z5210 u91 91),Z1352,Z1352⟩,⟨(R u109 Z2319 109),Z6839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u32 Z3274 32),(R (R Z7809 u40 40) u104 104),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4800,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1725,(R (R Z5416 u60 60) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2531 49),(R (R Z7265 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z1023,Z4965,Z1023,Z1023⟩,⟨Z1949,Z5573,Z1949,Z1949⟩,⟨Z2750,(R (R Z7450 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),(R Z4218 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u32 (R u24 Z1203 24) 32),Z5105,(R u32 (R u24 Z1203 24) 32),(R u32 (R u24 Z1203 24) 32)⟩,⟨Z2220,(R (R Z5840 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u62 Z2963 62),(R (R Z7697 u40 40) u104 104),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z531,(R (R (R Z4610 u60 60) u102 102) u124 124),Z531,Z531⟩,⟨Z1382,(R Z5248 u91 91),Z1382,Z1382⟩,⟨(R u109 Z2362 109),Z6863,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R (R Z4835 u60 60) u124 124),Z908,Z908⟩,⟨Z1789,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3974,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1051 29),(R Z4996 u91 91),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2121 109),(R Z5621 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2812 u39 39),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z406,(R (R Z4301 u60 60) u124 124),Z406,Z406⟩,⟨Z1254,(R (R (R Z5135 u60 60) u91 91) u124 124),Z1254,Z1254⟩,⟨Z2246,Z6735,Z2246,Z2246⟩,⟨(R Z3023 u60 60),(R (R Z7741 u40 40) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4698 u60 60) u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1453,(R (R Z5295 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6993 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,Z4904,Z960,Z960⟩,⟨Z1832,Z5498,Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z4046,Z270,Z270⟩,⟨Z1114,Z5046,Z1114,Z1114⟩,⟨Z2166,(R Z5688 u91 91),Z2166,Z2166⟩,⟨(R u103 Z2833 103),Z7494,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z477,(R Z4386 u102 102),Z477,Z477⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨Z2279,(R (R Z6790 u16 16) u80 80),Z2279,Z2279⟩,⟨(R Z3234 u61 61),(R (R Z7775 u40 40) u104 104),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z594,Z4737,Z594,Z594⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5326,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7101,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z4777,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u32 (R u24 Z1611 24) 32),(R Z5389 u102 102),(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨(R u113 Z2517 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z162,Z3820,Z162,Z162⟩,⟨(R u24 Z1001 24),(R Z4940 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1870 u104 104),(R (R Z5548 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,⟨(R u24 Z1158 24),Z5084,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2198,(R Z5797 u102 102),Z2198,Z2198⟩,⟨Z2893,Z7599,Z2893,Z2893⟩⟩,⟨⟨Z506,(R (R (R Z4503 u60 60) u91 91) u124 124),Z506,Z506⟩,⟨Z1356,Z5218,Z1356,Z1356⟩,⟨(R u45 Z2330 45),Z6845,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u32 Z3284 32),Z7818,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4810 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,Z5426,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z7284,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3874,Z183,Z183⟩,⟨Z1030,Z4974,Z1030,Z1030⟩,⟨(R u103 Z2021 103),(R (R Z5578 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2764,(R (R Z7455 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z353,Z4230,Z353,Z353⟩,⟨(R u32 (R u24 Z1209 24) 32),(R (R Z5112 u60 60) u124 124),(R u32 (R u24 Z1209 24) 32),(R u32 (R u24 Z1209 24) 32)⟩,⟨Z2229,(R (R Z5851 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2982,(R (R Z7707 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z539,Z4658,Z539,Z539⟩,⟨Z1386,(R Z5254 u91 91),Z1386,Z1386⟩,⟨(R u45 Z2385 45),Z6873,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,(R (R (R Z4846 u60 60) u91 91) u124 124),Z923,Z923⟩,⟨(R u103 Z1798 103),(R Z5474 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),(R (R Z7354 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3990,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z5001 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨Z2818,(R (R Z7471 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z441 65),Z4317,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1278,(R (R Z5154 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2253,(R (R Z6764 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7745 u40 40) u104 104),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z569,Z4708,Z569,Z569⟩,⟨(R (R Z1463 u91 91) u124 124),Z5302,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R Z2456 u40 40),(R (R Z7011 u40 40) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u91 91),Z4911,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R Z1840 u40 40),(R (R Z5503 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2650 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z284,(R Z4073 u91 91),Z284,Z284⟩,⟨Z1131,(R (R Z5051 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2175,(R Z5693 u91 91),Z2175,Z2175⟩,⟨(R u24 Z2844 24),Z7500,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z486,(R (R Z4409 u60 60) u124 124),Z486,Z486⟩,⟨(R Z1330 u30 30),(R (R Z5184 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2289 u124 124),Z6799,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3244,Z7782,Z3244,Z3244⟩⟩,⟨⟨Z605,Z4744,Z605,Z605⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z5337 u60 60) u124 124),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u49 Z2495 49),(R (R Z7137 u40 40) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,Z4785,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5403,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z7218,Z2522,Z2522⟩⟩,⟨⟨Z167,Z3825,Z167,Z167⟩,⟨Z1005,Z4951,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4176,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1191,Z5089,Z1191,Z1191⟩,⟨Z2207,(R Z5802 u102 102),Z2207,Z2207⟩,⟨(R u113 Z2928 113),(R (R Z7609 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z510,(R (R Z4579 u60 60) u124 124),Z510,Z510⟩,⟨Z1363,Z5229,Z1363,Z1363⟩,⟨(R u45 Z2334 45),Z6851,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7843,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4817 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u102 102),Z5437,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R Z1037 u88 88),(R Z4979 u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5591 u91 91),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7459 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4242 u60 60) u124 124),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1214 24),Z5122,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2237,(R (R Z5857 u60 60) u124 124),Z2237,Z2237⟩,⟨(R (R Z2995 u124 124) u126 126),Z7714,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z547,Z4671,Z547,Z547⟩,⟨Z1416,(R (R Z5274 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2398 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z930,(R (R (R Z4873 u60 60) u102 102) u124 124),Z930,Z930⟩,⟨Z1815,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R (R Z7371 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z4023,Z247,Z247⟩,⟨Z1091,(R Z5024 u102 102),Z1091,Z1091⟩,⟨Z2152,(R (R Z5647 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2822,(R (R Z7478 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨(R Z455 u77 77),Z4354,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1304 u91 91),(R Z5161 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2265 u60 60),(R (R Z6779 u16 16) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u62 Z3169 62),Z7749,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z579,(R (R Z4725 u60 60) u124 124),Z579,Z579⟩,⟨(R u29 Z1477 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z7069 u16 16) u80 80),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z4920,Z989,Z989⟩,⟨Z1852,Z5516,Z1852,Z1852⟩,⟨Z2661,(R (R Z7412 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z294,Z4102,Z294,Z294⟩,⟨(R Z1142 u88 88),Z5059,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2179,(R Z5698 u91 91),Z2179,Z2179⟩,⟨(R u24 Z2855 24),Z7547,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z492,(R Z4422 u91 91),Z492,Z492⟩,⟨Z1342,Z5193,Z1342,Z1342⟩,⟨(R Z2294 u124 124),Z6809,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3260 u125 125),(R (R Z7800 u40 40) u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z612 u80 80),Z4750,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5348,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u49 Z2505 49),Z7169,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4790 u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5408,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z7243,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3852,Z175,Z175⟩,⟨Z1009,(R Z4957 u102 102),Z1009,Z1009⟩,⟨Z1943,Z5568,Z1943,Z1943⟩,⟨Z2734,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z340,Z4187,Z340,Z340⟩,⟨(R Z1196 u88 88),Z5098,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2212,Z2212⟩,⟨(R Z2942 u125 125),Z7622,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z519,(R Z4599 u102 102),Z519,Z519⟩,⟨Z1370,Z5234,Z1370,Z1370⟩,⟨(R u45 Z2338 45),(R (R Z6859 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z904,Z4825,Z904,Z904⟩,⟨Z1765,(R (R Z5445 u91 91) u102 102),Z1765,Z1765⟩,⟨Z2574,(R (R Z7303 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨(R Z1041 u88 88),Z4987,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z2084 45),Z5610,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4262,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1219 24) 32),(R (R Z5129 u91 91) u102 102),(R u32 (R u24 Z1219 24) 32),(R u32 (R u24 Z1219 24) 32)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨Z3011,Z7731,Z3011,Z3011⟩⟩,⟨⟨Z560,(R (R Z4683 u60 60) u124 124),Z560,Z560⟩,⟨(R u32 Z1425 32),(R Z5281 u102 102),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2412 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3730,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R Z4891 u60 60) u124 124),Z936,Z936⟩,⟨Z1822,(R (R Z5491 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z7379,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,(R (R Z4037 u60 60) u124 124),Z262,Z262⟩,⟨(R u24 Z1099 24),Z5041,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2159,(R (R Z5674 u91 91) u102 102),Z2159,Z2159⟩,⟨(R u103 Z2829 103),(R (R Z7483 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z471,(R (R Z4359 u60 60) u124 124),Z471,Z471⟩,⟨Z1315,Z5173,Z1315,Z1315⟩,⟨Z2272,(R (R Z6786 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u62 (R (R Z3182 u30 30) u61 61) 62),(R (R Z7771 u40 40) u104 104),(R u62 (R (R Z3182 u30 30) u61 61) 62),(R u62 (R (R Z3182 u30 30) u61 61) 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4733,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z5321,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),(R (R Z7075 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,Z4924,Z993,Z993⟩,⟨Z1859,(R Z5525 u91 91),Z1859,Z1859⟩,⟨Z2673,(R (R Z7417 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4111 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1146,Z5068,Z1146,Z1146⟩,⟨Z2183,(R Z5704 u91 91),Z2183,Z2183⟩,⟨Z2871,Z7558,Z2871,Z2871⟩⟩,⟨⟨Z498,(R (R Z4458 u60 60) u124 124),Z498,Z498⟩,⟨Z1346,Z5203,Z1346,Z1346⟩,⟨(R u109 Z2313 109),Z6815,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3267 62),(R (R Z7804 u40 40) u104 104),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z616 u80 80),Z4761,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5358 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z695 u13 13) u16 16) u30 30),Z4771,(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,⟨(R u93 Z1594 93),(R Z5384 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z998,Z4936,Z998,Z998⟩,⟨(R Z1867 u104 104),(R Z5531 u91 91),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2679 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z308,Z4136,Z308,Z308⟩,⟨(R u24 Z1152 24),(R Z5079 u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2188,(R (R Z5780 u60 60) u124 124),Z2188,Z2188⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7589 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z503,(R Z4498 u91 91),Z503,Z503⟩,⟨Z1353,(R Z5213 u102 102),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R (R Z6840 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3278 62),(R (R Z7811 u40 40) u104 104),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4806,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1735,(R Z5422 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R (R Z7267 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1024,Z4966,Z1024,Z1024⟩,⟨(R u103 Z2015 103),(R (R Z5574 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2751 62),(R (R Z7452 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4219 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1204 24),(R Z5106 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2223,Z5843,Z2223,Z2223⟩,⟨(R u62 Z2964 62),Z7702,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z535,(R (R (R Z4611 u60 60) u102 102) u124 124),Z535,Z535⟩,⟨Z1383,(R (R Z5249 u91 91) u102 102),Z1383,Z1383⟩,⟨(R (R Z2381 u102 102) u126 126),Z6864,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,Z4837,Z920,Z920⟩,⟨(R Z1791 u39 39),(R Z5453 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7324 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3980,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,(R Z4997 u91 91),Z1065,Z1065⟩,⟨(R u109 Z2122 109),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2813 u39 39),(R (R Z7468 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4302 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R Z5137 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2247,Z6742,Z2247,Z2247⟩,⟨Z3037,(R (R Z7742 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨Z565,(R (R Z4699 u60 60) u124 124),Z565,Z565⟩,⟨(R (R Z1460 u91 91) u96 96),Z5298,(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7001 u40 40) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z968,Z4907,Z968,Z968⟩,⟨Z1833,Z5499,Z1833,Z1833⟩,⟨Z2626,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z275,Z4050,Z275,Z275⟩,⟨(R Z1120 u30 30),Z5047,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2170,(R Z5689 u91 91),Z2170,Z2170⟩,⟨Z2835,Z7495,Z2835,Z2835⟩⟩,⟨⟨Z478,Z4402,Z478,Z478⟩,⟨Z1323,(R (R Z5180 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2281,(R (R Z6792 u16 16) u80 80),Z2281,Z2281⟩,⟨(R Z3235 u61 61),Z7776,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z599,Z4738,Z599,Z599⟩,⟨(R u93 Z1531 93),Z5330,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7106,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z4781 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5398,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2518 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z164,Z3821,Z164,Z164⟩,⟨(R u24 Z1002 24),Z4947,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1871,(R Z5552 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2688 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4167,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1164,(R (R Z5085 u60 60) u124 124),Z1164,Z1164⟩,⟨Z2199,(R Z5798 u102 102),Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z507,(R Z4510 u91 91),Z507,Z507⟩,⟨Z1357,(R (R Z5219 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u45 Z2331 45),(R (R Z6848 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3298,Z7824,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4812,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,Z5427,Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z1031,Z4975,Z1031,Z1031⟩,⟨(R u103 Z2022 103),Z5580,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2773,(R (R Z7456 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z354,Z4234,Z354,Z354⟩,⟨(R u32 (R u24 Z1210 24) 32),Z5114,(R u32 (R u24 Z1210 24) 32),(R u32 (R u24 Z1210 24) 32)⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨Z2992,(R (R Z7708 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z542,(R (R Z4662 u60 60) u124 124),Z542,Z542⟩,⟨Z1413,(R (R (R Z5255 u60 60) u91 91) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6875,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,(R (R Z4865 u60 60) u124 124),Z924,Z924⟩,⟨Z1800,(R Z5475 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z7359,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5014,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2146,(R (R Z5640 u60 60) u124 124),Z2146,Z2146⟩,⟨(R u103 Z2819 103),(R (R Z7472 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4341,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5156,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2255,Z6766,Z2255,Z2255⟩,⟨(R (R Z3048 u91 91) u124 124),(R (R Z7746 u40 40) u104 104),(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨Z573,(R (R Z4710 u60 60) u124 124),Z573,Z573⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),Z5303,(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7013 u40 40) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,Z4916,Z985,Z985⟩,⟨Z1846,(R (R Z5507 u60 60) u124 124),Z1846,Z1846⟩,⟨Z2651,(R (R Z7407 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z285,(R Z4074 u91 91),Z285,Z285⟩,⟨Z1139,Z5053,Z1139,Z1139⟩,⟨Z2176,(R Z5694 u91 91),Z2176,Z2176⟩,⟨(R u24 Z2847 24),Z7516,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z488,(R (R Z4410 u60 60) u124 124),Z488,Z488⟩,⟨Z1335,Z5186,Z1335,Z1335⟩,⟨(R Z2291 u124 124),Z6800,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3246,(R (R Z7797 u40 40) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z606,Z4746,Z606,Z606⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R u49 Z2497 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4786,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7219 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3830,Z172,Z172⟩,⟨(R u24 Z1006 24),Z4952,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5558 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z334,(R (R Z4178 u60 60) u124 124),Z334,Z334⟩,⟨Z1193,(R Z5090 u91 91),Z1193,Z1193⟩,⟨Z2209,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z511,(R (R Z4580 u60 60) u124 124),Z511,Z511⟩,⟨Z1364,Z5230,Z1364,Z1364⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6856 u40 40) u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7852,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4821,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u102 102),Z5438,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨(R Z1038 u88 88),Z4981,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5593 u91 91),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7460 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z380,(R (R Z4243 u60 60) u124 124),Z380,Z380⟩,⟨(R u32 (R u24 Z1215 24) 32),Z5123,(R u32 (R u24 Z1215 24) 32),(R u32 (R u24 Z1215 24) 32)⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,⟨(R Z2997 u126 126),Z7715,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z551,Z4676,Z551,Z551⟩,⟨(R u32 Z1418 32),(R Z5278 u102 102),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2409 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨Z932,(R Z4875 u102 102),Z932,Z932⟩,⟨Z1818,(R Z5480 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7372 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z4027,Z255,Z255⟩,⟨Z1095,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1095,Z1095⟩,⟨Z2156,(R (R Z5651 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u103 Z2823 103),(R (R Z7480 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z459,Z4355,Z459,Z459⟩,⟨Z1307,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1307,Z1307⟩,⟨(R Z2267 u60 60),(R (R Z6780 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7760,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z580,(R (R Z4726 u60 60) u124 124),Z580,Z580⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5313,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R (R Z2461 u16 16) u40 40),(R (R Z7071 u16 16) u80 80),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z990 24),Z4921,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1853,(R (R Z5518 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2666,(R (R Z7414 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z295 u102 102),Z4104,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1143 u88 88),Z5060,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2180,(R (R (R Z5699 u60 60) u91 91) u124 124),Z2180,Z2180⟩,⟨(R u24 Z2858 24),Z7549,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z495,Z4431,Z495,Z495⟩,⟨Z1343,Z5194,Z1343,Z1343⟩,⟨(R u45 Z2297 45),(R (R Z6810 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3261 u125 125),(R (R Z7801 u40 40) u104 104),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z613 u80 80),Z4752,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R (R Z5349 u60 60) u124 124),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u113 Z2506 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z750 u13 13),Z4794,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5409 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z7245,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1017,Z4961,Z1017,Z1017⟩,⟨(R Z1945 u40 40),(R (R Z5569 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2742 62),(R (R Z7446 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4190,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1197 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2215,(R Z5810 u102 102),Z2215,Z2215⟩,⟨Z2946,Z7624,Z2946,Z2946⟩⟩,⟨⟨Z522,(R Z4602 u102 102),Z522,Z522⟩,⟨Z1376,(R Z5238 u102 102),Z1376,Z1376⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6860 u40 40) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z905,(R Z4826 u91 91),Z905,Z905⟩,⟨(R Z1786 u39 39),(R Z5447 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3883,Z192,Z192⟩,⟨Z1042,(R (R Z4988 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 Z2110 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2808 u39 39),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4294,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1220 24),(R Z5131 u91 91),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2242,(R (R Z5867 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3016,(R (R Z7733 u40 40) u104 104),Z3016,Z3016⟩⟩,⟨⟨(R Z561 u91 91),Z4692,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1427,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1427,Z1427⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,(R (R Z4895 u60 60) u124 124),Z941,Z941⟩,⟨Z1826,Z5493,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,(R (R Z4038 u60 60) u124 124),Z263,Z263⟩,⟨(R u24 Z1107 24),Z5042,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2161,(R (R Z5675 u91 91) u102 102),Z2161,Z2161⟩,⟨(R u103 Z2830 103),(R (R Z7487 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z472,Z4367,Z472,Z472⟩,⟨Z1316,Z5174,Z1316,Z1316⟩,⟨Z2273,(R (R Z6787 u16 16) u80 80),Z2273,Z2273⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R (R Z7772 u40 40) u104 104),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4734,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z5322,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7076 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R u24 Z994 24),(R Z4925 u91 91),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1860,(R Z5526 u91 91),Z1860,Z1860⟩,⟨(R Z2675 u124 124),(R (R Z7418 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4118,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1147 u88 88),(R (R Z5070 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2184,(R (R (R Z5706 u60 60) u91 91) u124 124),Z2184,Z2184⟩,⟨Z2877,(R (R Z7580 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z499,(R (R Z4459 u60 60) u124 124),Z499,Z499⟩,⟨Z1347,(R (R Z5205 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2314 109),Z6817,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R u32 Z3268 32) 62),(R (R Z7805 u40 40) u104 104),(R u62 (R u32 Z3268 32) 62),(R u62 (R u32 Z3268 32) 62)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4765 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z696 u13 13) u30 30),(R Z4772 u91 91),(R (R Z696 u13 13) u30 30),(R (R Z696 u13 13) u30 30)⟩,⟨(R u93 Z1595 93),(R Z5385 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z159,Z3817,Z159,Z159⟩,⟨Z999,Z4938,Z999,Z999⟩,⟨Z1868,Z5544,Z1868,Z1868⟩,⟨(R Z2680 u124 124),(R (R Z7435 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4138,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1154 24),Z5081,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2189,(R (R Z5783 u60 60) u124 124),Z2189,Z2189⟩,⟨(R (R Z2891 u88 88) u104 104),Z7590,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z504,(R (R (R Z4501 u60 60) u91 91) u124 124),Z504,Z504⟩,⟨Z1354,Z5215,Z1354,Z1354⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6841,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨(R u62 (R u32 Z3279 32) 62),(R (R Z7812 u40 40) u104 104),(R u62 (R u32 Z3279 32) 62),(R u62 (R u32 Z3279 32) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4808,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1736,Z5424,Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R (R Z7269 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z1025,(R Z4967 u91 91),Z1025,Z1025⟩,⟨(R u103 Z2016 103),Z5576,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2754 62),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4227,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u32 (R u24 Z1206 24) 32),Z5109,(R u32 (R u24 Z1206 24) 32),(R u32 (R u24 Z1206 24) 32)⟩,⟨Z2224,(R (R Z5844 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u62 Z2965 62),(R (R Z7705 u40 40) u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z536,(R (R (R Z4612 u60 60) u102 102) u124 124),Z536,Z536⟩,⟨Z1384,(R Z5251 u91 91),Z1384,Z1384⟩,⟨Z2382,Z6869,Z2382,Z2382⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,(R Z4839 u91 91),Z921,Z921⟩,⟨(R u103 Z1796 103),Z5469,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),(R (R Z7345 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z4998 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2816 103),(R (R Z7469 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4310,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1260 29),(R Z5148 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2249,(R (R Z6749 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3042,(R (R Z7743 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z567,(R (R Z4700 u60 60) u124 124),Z567,Z567⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),Z5299,(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u109 Z2424 109),(R (R Z7009 u40 40) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4908,Z969,Z969⟩,⟨Z1834,(R (R Z5500 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2647,(R (R Z7404 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z276,Z4054,Z276,Z276⟩,⟨Z1127,(R (R Z5048 u60 60) u124 124),Z1127,Z1127⟩,⟨Z2171,(R (R (R Z5690 u60 60) u91 91) u124 124),Z2171,Z2171⟩,⟨Z2840,Z7497,Z2840,Z2840⟩⟩,⟨⟨Z480,Z4406,Z480,Z480⟩,⟨Z1327,Z5182,Z1327,Z1327⟩,⟨Z2283,Z6793,Z2283,Z2283⟩,⟨(R Z3237 u61 61),Z7777,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z600,(R Z4739 u91 91),Z600,Z600⟩,⟨(R u93 Z1532 93),Z5335,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R Z7120 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4783,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u32 (R (R Z1629 u16 16) u30 30) 32),(R (R Z5400 u60 60) u124 124),(R u32 (R (R Z1629 u16 16) u30 30) 32),(R u32 (R (R Z1629 u16 16) u30 30) 32)⟩,⟨(R u113 Z2519 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z165,Z3822,Z165,Z165⟩,⟨Z1003,Z4948,Z1003,Z1003⟩,⟨(R u45 Z1880 45),(R Z5553 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4170,Z331,Z331⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨Z2204,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2204,Z2204⟩,⟨(R u113 Z2921 113),(R (R Z7607 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z508,(R Z4511 u91 91),Z508,Z508⟩,⟨Z1358,(R Z5223 u91 91),Z1358,Z1358⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6849,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z7832,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4814 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1758,(R (R Z5428 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2553 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3876,Z185,Z185⟩,⟨Z1035,(R (R Z4976 u60 60) u124 124),Z1035,Z1035⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5581 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7457 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u24 Z356 24),Z4236,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1211 24),Z5117,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2235,(R (R Z5854 u60 60) u124 124),Z2235,Z2235⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7709 u40 40) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z543,(R (R Z4663 u60 60) u124 124),Z543,Z543⟩,⟨(R u32 Z1414 32),(R Z5257 u91 91),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2394 45),Z6883,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4867,Z926,Z926⟩,⟨(R u103 Z1808 103),(R Z5476 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),(R (R Z7362 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4002 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2150,(R (R Z5644 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2820,(R (R Z7473 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),Z4342,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R Z5158 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2257,Z6770,Z2257,Z2257⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7747 u40 40) u104 104),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z574,(R (R Z4711 u60 60) u124 124),Z574,Z574⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z5304 u60 60) u124 124),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R Z2458 u16 16),(R (R Z7015 u40 40) u104 104),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u91 91),Z4917,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1847,Z5511,Z1847,Z1847⟩,⟨(R Z2652 u60 60),(R (R Z7408 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,⟨Z1140,(R (R Z5055 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2177,(R (R (R Z5695 u60 60) u91 91) u124 124),Z2177,Z2177⟩,⟨(R u24 Z2849 24),Z7519,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z489,(R (R Z4411 u60 60) u124 124),Z489,Z489⟩,⟨Z1336,(R (R Z5187 u60 60) u124 124),Z1336,Z1336⟩,⟨(R Z2292 u124 124),Z6803,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3258 u125 125),(R (R Z7798 u40 40) u104 104),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z607,Z4747,Z607,Z607⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5345,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u49 Z2500 49),(R (R Z7146 u40 40) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4787 u91 91),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5405 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z7222,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z173,Z3847,Z173,Z173⟩,⟨(R u24 Z1007 24),Z4953,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1917 109),Z5566,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4179 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1194,(R Z5093 u102 102),Z1194,Z1194⟩,⟨Z2210,(R Z5806 u102 102),Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z7614,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R Z4594 u102 102),Z512,Z512⟩,⟨Z1368,Z5231,Z1368,Z1368⟩,⟨(R u45 Z2336 45),(R (R Z6857 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4822,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z5439,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1039,(R Z4982 u102 102),Z1039,Z1039⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z5595 u60 60) u91 91) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4250,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u32 (R u24 Z1216 24) 32),(R (R Z5124 u60 60) u124 124),(R u32 (R u24 Z1216 24) 32),(R u32 (R u24 Z1216 24) 32)⟩,⟨Z2239,(R (R Z5861 u60 60) u124 124),Z2239,Z2239⟩,⟨(R (R Z2998 u124 124) u126 126),Z7720,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4679,Z556,Z556⟩,⟨(R u32 Z1419 32),(R Z5279 u102 102),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,(R (R Z4886 u60 60) u124 124),Z933,Z933⟩,⟨Z1820,Z5488,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R Z7374 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z4030,Z256,Z256⟩,⟨(R u24 Z1096 24),Z5038,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2157,(R Z5666 u91 91),Z2157,Z2157⟩,⟨(R u103 Z2827 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z465,(R (R Z4357 u60 60) u124 124),Z465,Z465⟩,⟨Z1310,(R Z5164 u102 102),Z1310,Z1310⟩,⟨Z2269,(R (R Z6782 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u62 (R (R Z3180 u30 30) u61 61) 62),(R (R Z7769 u40 40) u104 104),(R u62 (R (R Z3180 u30 30) u61 61) 62),(R u62 (R (R Z3180 u30 30) u61 61) 62)⟩⟩,⟨⟨Z581,(R (R Z4727 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1484 93),Z5314,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R (R Z7073 u16 16) u80 80),Z2467,Z2467⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,Z4922,Z991,Z991⟩,⟨Z1854,Z5520,Z1854,Z1854⟩,⟨Z2667,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R Z296 u102 102),Z4106,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),(R Z5064 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2181,(R Z5701 u91 91),Z2181,Z2181⟩,⟨Z2867,Z7551,Z2867,Z2867⟩⟩,⟨⟨Z496,Z4442,Z496,Z496⟩,⟨Z1344,(R Z5196 u91 91),Z1344,Z1344⟩,⟨(R u45 Z2302 45),Z6811,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3263 u125 125),(R (R Z7802 u40 40) u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z614 u80 80),Z4755,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1564 29),Z5351,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z7180 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,(R (R Z4796 u60 60) u124 124),Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5411,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7249 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3855,Z177,Z177⟩,⟨Z1018,Z4962,Z1018,Z1018⟩,⟨(R Z1946 u40 40),Z5571,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 Z2748 62),(R (R Z7447 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4194,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1198 u88 88),Z5101,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2217,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2217,Z2217⟩,⟨(R u62 Z2952 62),Z7629,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z525,(R Z4604 u102 102),Z525,Z525⟩,⟨Z1380,Z5243,Z1380,Z1380⟩,⟨(R u109 Z2356 109),(R (R Z6861 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,(R Z4829 u102 102),Z906,Z906⟩,⟨(R Z1787 u39 39),(R Z5448 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z193,Z3885,Z193,Z193⟩,⟨(R u29 Z1044 29),Z4990,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),(R Z5618 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u39 39),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4296,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1221 24) 32),(R Z5132 u91 91),(R u32 (R u24 Z1221 24) 32),(R u32 (R u24 Z1221 24) 32)⟩,⟨Z2243,(R (R Z5870 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3018,Z7734,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u91 91),Z4694,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u32 Z1430 32),(R Z5284 u102 102),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2420 109),Z6952,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z957,(R (R Z4898 u60 60) u124 124),Z957,Z957⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z265,(R (R Z4039 u60 60) u124 124),Z265,Z265⟩,⟨(R u24 Z1108 24),Z5043,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2164,(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),Z2164,Z2164⟩,⟨Z2831,Z7490,Z2831,Z2831⟩⟩,⟨⟨Z475,(R Z4374 u91 91),Z475,Z475⟩,⟨Z1317,(R (R Z5175 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2275,(R (R Z6788 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3211,(R (R Z7773 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u16 16),Z4735,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z5323,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),(R (R Z7078 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u24 Z995 24),Z4932,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1864,(R Z5527 u91 91),Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R Z7419 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨Z2185,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2185,Z2185⟩,⟨(R Z2887 u104 104),Z7581,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z500,(R Z4475 u91 91),Z500,Z500⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨(R u109 Z2315 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3272,(R (R Z7806 u40 40) u104 104),Z3272,Z3272⟩⟩,⟨⟨Z671,Z4768,Z671,Z671⟩,⟨(R u29 Z1568 29),(R Z5362 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3555,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4775 u102 102),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5387 u60 60) u102 102) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u113 Z2516 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,Z3818,Z161,Z161⟩,⟨(R u24 Z1000 24),Z4939,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1869 u104 104),Z5547,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2681,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z328,Z4162,Z328,Z328⟩,⟨(R u24 Z1155 24),Z5083,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2197,(R (R Z5787 u60 60) u124 124),Z2197,Z2197⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7597 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z505,(R (R (R Z4502 u60 60) u91 91) u124 124),Z505,Z505⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨Z2329,Z6842,Z2329,Z2329⟩,⟨(R u62 (R u32 Z3280 32) 62),(R (R Z7815 u40 40) u104 104),(R u62 (R u32 Z3280 32) 62),(R u62 (R u32 Z3280 32) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R Z776 u77 77),Z4809,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1737,Z5425,Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R (R Z7270 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3873,Z182,Z182⟩,⟨Z1029,Z4973,Z1029,Z1029⟩,⟨(R u103 Z2019 103),Z5577,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,(R (R Z7454 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z347,Z4229,Z347,Z347⟩,⟨(R u24 Z1208 24),Z5110,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2225,(R (R Z5847 u60 60) u124 124),Z2225,Z2225⟩,⟨(R Z2970 u60 60),(R (R Z7706 u40 40) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z537,(R Z4618 u102 102),Z537,Z537⟩,⟨Z1385,(R Z5253 u91 91),Z1385,Z1385⟩,⟨(R u45 Z2383 45),Z6871,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R (R Z4840 u91 91) u102 102),Z922,Z922⟩,⟨(R u103 Z1797 103),(R (R Z5470 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2588 49),Z7346,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3986,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,Z5638,Z2133,Z2133⟩,⟨Z2817,(R (R Z7470 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1261 29),Z5150,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2251,(R (R Z6756 u40 40) u104 104),Z2251,Z2251⟩,⟨(R Z3046 u124 124),(R (R Z7744 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z568,Z4706,Z568,Z568⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R Z5300 u60 60) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨Z2435,(R (R Z7010 u40 40) u104 104),Z2435,Z2435⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u91 91),(R Z4909 u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1838,Z5502,Z1838,Z1838⟩,⟨(R Z2649 u60 60),(R (R Z7405 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z281,Z4070,Z281,Z281⟩,⟨Z1128,Z5050,Z1128,Z1128⟩,⟨Z2174,(R Z5692 u91 91),Z2174,Z2174⟩,⟨Z2841,Z7498,Z2841,Z2841⟩⟩,⟨⟨Z483,Z4407,Z483,Z483⟩,⟨(R Z1329 u30 30),Z5183,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2286,Z6795,Z2286,Z2286⟩,⟨Z3242,Z7781,Z3242,Z3242⟩⟩,⟨⟨Z601,Z4741,Z601,Z601⟩,⟨(R u93 Z1534 93),Z5336,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R (R Z7129 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z722 u77 77),Z4784,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5402,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7210,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z166,Z3823,Z166,Z166⟩,⟨Z1004,(R (R Z4949 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1894 u39 39),(R Z5554 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2713 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z4172,Z332,Z332⟩,⟨Z1186,Z5088,Z1186,Z1186⟩,⟨Z2205,(R Z5801 u102 102),Z2205,Z2205⟩,⟨(R u113 Z2927 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z509,Z4563,Z509,Z509⟩,⟨Z1359,(R Z5226 u102 102),Z1359,Z1359⟩,⟨(R u45 Z2333 45),Z6850,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),Z7842,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u102 102),(R Z5434 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3877,Z186,Z186⟩,⟨(R Z1036 u88 88),Z4978,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5585 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2782 u126 126),(R (R Z7458 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u24 Z359 24),Z4238,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1212 24) 32),(R Z5118 u102 102),(R u32 (R u24 Z1212 24) 32),(R u32 (R u24 Z1212 24) 32)⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7711 u40 40) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z545,(R (R Z4664 u60 60) u124 124),Z545,Z545⟩,⟨Z1415,Z5271,Z1415,Z1415⟩,⟨(R u45 Z2395 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R Z4869 u102 102),Z927,Z927⟩,⟨(R u103 Z1809 103),(R Z5477 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4015 u102 102),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1088 93),Z5020,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2151,Z5646,Z2151,Z2151⟩,⟨(R u103 Z2821 103),(R (R Z7476 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4350,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R Z5160 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2260,(R (R Z6771 u40 40) u104 104),Z2260,Z2260⟩,⟨(R (R Z3050 u91 91) u124 124),Z7748,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z575,(R (R Z4712 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1473 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u40 40),Z7017,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u91 91),(R (R Z4918 u60 60) u124 124),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1848,Z5514,Z1848,Z1848⟩,⟨Z2660,(R (R Z7410 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z290,Z4099,Z290,Z290⟩,⟨Z1141,Z5058,Z1141,Z1141⟩,⟨Z2178,(R Z5697 u91 91),Z2178,Z2178⟩,⟨(R u24 Z2853 24),Z7546,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z491,Z4419,Z491,Z491⟩,⟨Z1337,(R (R Z5191 u60 60) u124 124),Z1337,Z1337⟩,⟨(R Z2293 u124 124),Z6807,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3259 u125 125),(R (R Z7799 u40 40) u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z611,(R (R Z4748 u60 60) u124 124),Z611,Z611⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5347,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u49 Z2502 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4789,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5407,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7240 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3850,Z174,Z174⟩,⟨(R u24 Z1008 24),(R Z4954 u91 91),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1934,Z5567,Z1934,Z1934⟩,⟨(R Z2731 u125 125),(R (R Z7444 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u103 Z336 103),Z4186,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1195 u88 88),Z5096,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2211,(R Z5807 u102 102),Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z7620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z518,(R Z4595 u102 102),Z518,Z518⟩,⟨Z1369,(R (R Z5232 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6858 u40 40) u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4823 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u102 102),(R (R Z5440 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2558 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3881,Z190,Z190⟩,⟨(R Z1040 u88 88),Z4986,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5597 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4254,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 (R u24 Z1218 24) 32),Z5126,(R u32 (R u24 Z1218 24) 32),(R u32 (R u24 Z1218 24) 32)⟩,⟨Z2240,(R (R Z5863 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2999,Z7727,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4682 u60 60) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u32 Z1424 32),(R Z5280 u102 102),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2411 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,Z4888,Z934,Z934⟩,⟨Z1821,Z5490,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z7378,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z4034,Z261,Z261⟩,⟨(R u24 Z1098 24),(R (R Z5039 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2158,(R (R (R Z5669 u60 60) u91 91) u124 124),Z2158,Z2158⟩,⟨Z2828,(R (R Z7482 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z466,(R (R Z4358 u60 60) u124 124),Z466,Z466⟩,⟨Z1311,Z5172,Z1311,Z1311⟩,⟨Z2270,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z2270,Z2270⟩,⟨(R u62 (R (R Z3181 u30 30) u61 61) 62),(R (R Z7770 u40 40) u104 104),(R u62 (R (R Z3181 u30 30) u61 61) 62),(R u62 (R (R Z3181 u30 30) u61 61) 62)⟩⟩,⟨⟨Z585,(R (R Z4728 u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1485 93),(R Z5318 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z2473,Z2473⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,Z4923,Z992,Z992⟩,⟨Z1858,(R Z5522 u91 91),Z1858,Z1858⟩,⟨Z2670,(R (R Z7416 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4110 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1145 u88 88),Z5066,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,(R (R (R Z5702 u60 60) u91 91) u124 124),Z2182,Z2182⟩,⟨Z2868,Z7554,Z2868,Z2868⟩⟩,⟨⟨Z497,(R (R Z4457 u60 60) u124 124),Z497,Z497⟩,⟨Z1345,Z5202,Z1345,Z1345⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6812,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3264,(R (R Z7803 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z615,(R Z4759 u102 102),Z615,Z615⟩,⟨(R u29 Z1565 29),(R Z5357 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4799,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1723,(R (R Z5412 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R (R Z7257 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3857,Z178,Z178⟩,⟨Z1019,(R (R Z4963 u60 60) u124 124),Z1019,Z1019⟩,⟨(R Z1948 u40 40),Z5572,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2749 62),(R (R Z7448 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z343,(R Z4206 u91 91),Z343,Z343⟩,⟨(R Z1199 u88 88),(R Z5103 u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,(R (R (R Z5815 u60 60) u102 102) u124 124),Z2219,Z2219⟩,⟨(R u62 Z2953 62),(R (R Z7689 u40 40) u104 104),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z530,(R Z4606 u102 102),Z530,Z530⟩,⟨Z1381,(R (R Z5244 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2359 109),(R (R Z6862 u40 40) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z4831,Z907,Z907⟩,⟨(R Z1788 u39 39),(R Z5450 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R u29 Z1050 29),(R Z4995 u91 91),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2116 109),(R Z5620 u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2811 u39 39),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4298,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1224 24),(R Z5133 u91 91),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2244,(R (R Z6723 u40 40) u104 104),Z2244,Z2244⟩,⟨(R Z3020 u60 60),Z7735,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z563 u91 91),Z4696,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R Z1437 u60 60),Z5294,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2421 109),(R (R Z6984 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z959,(R (R Z4902 u60 60) u124 124),Z959,Z959⟩,⟨Z1828,(R (R Z5496 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,(R (R Z4040 u60 60) u124 124),Z267,Z267⟩,⟨(R u24 Z1111 24),(R (R Z5044 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2165,(R (R Z5679 u91 91) u102 102),Z2165,Z2165⟩,⟨(R u103 Z2832 103),Z7492,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z476,(R Z4376 u91 91),Z476,Z476⟩,⟨Z1321,Z5177,Z1321,Z1321⟩,⟨Z2277,(R (R Z6789 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3216,(R (R Z7774 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z593,Z4736,Z593,Z593⟩,⟨(R u93 Z1493 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7099 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3462⟩⟩,⟨⟨⟨Z150,Z3799,Z150,Z150⟩,⟨(R u24 Z996 24),Z4933,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1865 u104 104),(R Z5528 u91 91),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2677,(R (R Z7420 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z302,Z4128,Z302,Z302⟩,⟨(R u24 Z1149 24),Z5073,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2186,(R (R Z5771 u60 60) u124 124),Z2186,Z2186⟩,⟨(R Z2888 u88 88),Z7582,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z501,(R Z4494 u91 91),Z501,Z501⟩,⟨Z1349,Z5209,Z1349,Z1349⟩,⟨(R u109 Z2318 109),Z6833,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u32 Z3273 32),(R (R Z7808 u40 40) u104 104),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z4769,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨(R u29 Z1569 29),Z5377,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38935 ok38935)
