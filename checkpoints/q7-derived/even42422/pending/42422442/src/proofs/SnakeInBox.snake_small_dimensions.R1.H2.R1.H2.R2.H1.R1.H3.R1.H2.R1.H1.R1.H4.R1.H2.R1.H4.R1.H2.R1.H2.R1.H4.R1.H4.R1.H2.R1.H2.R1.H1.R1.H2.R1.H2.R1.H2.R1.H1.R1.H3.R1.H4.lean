import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s21231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564055535656) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 963856087936253980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 891802896575283236) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108541542600)) (node (node (lf 79791760533807327459983364) (lf 7526956208386795044880) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 963875879145439272) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249731208) (lf 17181081620) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17248919773)) (node (node (lf 87420906365067) (lf 963849490866487312) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 8265105211006091182126) (lf 16308936883) (lf 16308936883)) (lf 103367511432038389123694614) (lf 3211559)) (node (node (lf 7822230220957683957892) (lf 864774696573861912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 738675560435449868) (lf 3825639449) (lf 3825639449)) (lf 6376054815) (lf 89619861667856))) (node (node (node (lf 1597579) (lf 864786790463569966) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 6641611579735509680158) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1044936279022436408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676909)) (node (node (lf 900803498022609028) (lf 6641539514444890226704) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739125901) (lf 7527082324569524437036) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 135251071254566) (lf 114912724033677) (lf 114912724033677)) (lf 2105569)) (node (node (lf 1140973577) (lf 6346391613663047041048) (lf 1140973577) (lf 1140973577)) (node (lf 103916265447589) (lf 7527136373262611120182) (lf 103916265447589) (lf 103916265447589)) (lf 712777) (lf 3440961)) (node (node (lf 118208171548823) (lf 8265105198911463276568) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558540946620442) (lf 882790748645785614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1876131) (lf 819738699561877528))) (node (node (node (lf 11074084997) (lf 900827140743299136) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 7379562407478526738462) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 140750777180230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1108019665060905138)) (node (node (lf 81000834017446539126980612) (lf 7084324422609508073488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 918828887218683948) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339913230) (lf 135255500439656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3227913)) (node (node (lf 14161207443) (lf 83568118530072) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 954868679756595264) (lf 34638307581975) (lf 34638307581975)) (lf 778267) (lf 3359055)) (node (node (lf 7896026205551422750854) (lf 6420241642551826022428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 1071941933398343700) (lf 4094074925) (lf 4094074925)) (lf 7852564517) (lf 878300893853155356))) (node (node (node (lf 4764852231) (lf 117653516173379) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 864785690750451752) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 101164197019656) (lf 57729259970569) (lf 57729259970569)) (lf 16577781975)) (node (node (lf 112711552966797) (lf 7896017190651223769104) (lf 112711552966797) (lf 112711552966797)) (node (lf 532527) (lf 7896026214343152943150) (lf 532527) (lf 532527)) (lf 5704818709) (lf 3326231)) (node (node (lf 117108525670547) (lf 7527055291976643887128) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 698139315229851656) (lf 135801968320663) (lf 135801968320663)) (lf 6510321693) (lf 3539297)) (node (node (lf 828746454143238280) (lf 810733700068573212) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 13154607172) (lf 4228309039) (lf 4228309039)) (lf 7449927719) (lf 86865915215902)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112161125400616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 774706000279437342) (lf 1302559) (lf 1302559)) (node (lf 140750441906360) (lf 1107975678689460260) (lf 140750441906360) (lf 140750441906360)) (lf 15906726091)) (node (node (lf 79791760605869320014209028) (lf 5829873768000938803216) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772000427) (lf 123151745400872) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 135249997512726) (lf 15772262603) (lf 15772262603)) (lf 140753864720572)) (node (node (lf 96217938927759) (lf 702645107438092312) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 3424565)) (node (node (lf 47830836387863) (lf 900803493592891416) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 891797947766325260) (lf 106115288719541) (lf 106115288719541)) (lf 14967038111) (lf 878307490117713936))) (node (node (node (lf 1089541) (lf 1008901980485435427) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 783713201815928862) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 140749837656120) (lf 117111478853765) (lf 117111478853765)) (lf 7449731119)) (node (node (lf 9597722763) (lf 711647911196475408) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 7084369473998944649260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 135252279214136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3162371)) (node (node (lf 114908697059465) (lf 7084261376612771282968) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 8265060179407863906358) (lf 134702322458773) (lf 134702322458773)) (lf 6510256153) (lf 3178821)) (node (node (lf 100615985488019) (lf 6641539521041959993372) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 1071941932995690510) (lf 1548443) (lf 1548443)) (lf 1892515) (lf 83568118751256))) (node (node (node (lf 13221601413) (lf 954870336271843392) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 7896071241543333707806) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 1108013062084804712) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443662517)) (node (node (lf 95118293049483) (lf 7822194185559232315408) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 1008900880974069804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159329734800) (lf 135256305746036) (lf 123159329734800) (lf 123159329734800)) (lf 3457291)) (node (node (lf 29139004465171) (lf 6641602569237720039448) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 8265096213702441074752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810635) (lf 3539285)) (node (node (lf 1677910037) (lf 8264916049926136627228) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 738675561106538518) (lf 12953559213) (lf 12953559213)) (lf 15638241477) (lf 878307490923020316))) (node (node (node (lf 9597689991) (lf 963886874261880899) (lf 9597689991) (lf 9597689991)) (node (lf 7046766631) (lf 819750793317302312) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 17180983304) (lf 110514274869385) (lf 110514274869385)) (lf 7986913385)) (node (node (lf 7527046286980976582794) (lf 7896026197850478526480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 368681) (lf 864786791201767470) (lf 368681) (lf 368681)) (lf 1098999269653364932) (lf 3473693)) (node (node (lf 117108525703317) (lf 8264925054926368129048) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 882790748243132424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843421) (lf 3482023)) (node (node (lf 237595) (lf 7527091322972686172188) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 1704091) (lf 12953575599) (lf 12953575599)) (lf 16577798375) (lf 107212987547678)))) (node (node (node (node (lf 1335429) (lf 117660831105064) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 900806791724859422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 891803996086911014) (lf 680003) (lf 680003)) (lf 15772246187)) (node (node (lf 84122371432581) (lf 6715317483540607893520) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417261) (lf 6641611587432091074604) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 101166076067876) (lf 1679437) (lf 1679437)) (lf 17249001695)) (node (node (lf 711647915559436422) (lf 6715317487938654404632) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 7896071253637961613364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1108003719927611542) (lf 3506487)) (node (node (lf 47832446984211) (lf 7822338305145354944536) (lf 47832446984211) (lf 47832446984211)) (node (lf 105565532897460) (lf 1098963530625744908) (lf 105565532897460) (lf 105565532897460)) (lf 140752589668572) (lf 1008885487811190800))) (node (node (node (lf 4630585349) (lf 864790088998453300) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 7084360459103108497438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 1071964473856475204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 909421)) (node (node (lf 13624270987) (lf 783705503087001616) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7379562415175108132908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 135253084520516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227907)) (node (node (lf 114358941237384) (lf 7895918115857467949080) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002839869819446395028) (lf 900825483825446976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 794649) (lf 3162439)) (node (node (lf 118208171532423) (lf 711654508266242076) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 698140415546802196) (lf 1466539) (lf 1466539)) (lf 1990851) (lf 963853888912908312))) (node (node (node (lf 7231862348606289805445) (lf 954873077803057219) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 8265060166213724373022) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 140753461534830) (lf 4899528773) (lf 4899528773)) (lf 16443416757)) (node (node (lf 95117487743109) (lf 7379481334988652527632) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485289) (lf 6715425586424339398702) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 8560181054193896308774) (lf 14430150867) (lf 14430150867)) (lf 3162383)) (node (node (lf 29139004465157) (lf 774702704026288152) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 8265105227498765598796) (lf 101717107957911) (lf 101717107957911)) (lf 1826971) (lf 3473755)) (node (node (lf 1677893641) (lf 7379481341585722294300) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 114359612391446) (lf 12685058205) (lf 12685058205)) (lf 15906676901) (lf 918841536836894748))) (node (node (node (lf 10134610055) (lf 5756068777307456864272) (lf 10134610055) (lf 10134610055)) (node (lf 2751766537) (lf 963865983540641832) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035269) (lf 13959790604) (lf 128107132035269) (lf 128107132035269)) (lf 7852597305)) (node (node (lf 25840603766799) (lf 7822284257551779889168) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362412049) (lf 7896107279136445759534) (lf 4362412049) (lf 4362412049)) (lf 9003002017000365523092) (lf 3440927)) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 1071941932593037320) (lf 35737953558553) (lf 35737953558553)) (lf 1810637) (lf 3449251)) (node (node (lf 1302683) (lf 864776895597117468) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 16375832692) (lf 12819292319) (lf 12819292319)) (lf 16040911047) (lf 963877533244899358)))) (node (node (node (node (lf 1335431) (lf 810742494416699427) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 7379472335485979164702) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 1098969578946330662) (lf 1728707) (lf 1728707)) (lf 15906726093)) (node (node (lf 684626317392527492) (lf 7822122127965194256400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 7822203208151649861676) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 17181212708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140753999085758)) (node (node (lf 783713206178758790) (lf 702645109988229144) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025331) (lf 1008905279020580916) (lf 134702591025331) (lf 134702591025331)) (lf 712789) (lf 3473723)) (node (node (lf 87421443301523) (lf 963853888912998424) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532881048) (lf 698140415144149006) (lf 105565532881048) (lf 105565532881048)) (lf 106994141370981130044981282) (lf 107212584583192))) (node (node (node (lf 4630683653) (lf 864791188510081078) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 7379517371482252951582) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1044943975603830854) (lf 1630279) (lf 1630279)) (lf 16577896691)) (node (node (lf 42333143965709) (lf 963849490866176016) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468943) (lf 7896071249239915102252) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 15839395948) (lf 61028197523471) (lf 61028197523471)) (lf 3482023)) (node (node (lf 10134659219) (lf 819738698689347608) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 918839882334961728) (lf 31339772796967) (lf 31339772796967)) (lf 1007709) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 864776894657396764) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 882790749048438804) (lf 1548349) (lf 1548349)) (lf 7047258149) (lf 89620666974236))) (node (node (node (lf 2617319431) (lf 954875276826345539) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583015338118) (lf 8265096195010743402526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 76974940848136) (lf 4899528713) (lf 4899528713)) (lf 7986667575)) (node (node (lf 112711552868493) (lf 7084360451406527102992) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362461225) (lf 7896017207143898185774) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 936857587298123844) (lf 14430134419) (lf 14430134419)) (lf 3195157)) (node (node (lf 86321931657363) (lf 6641611576436974796824) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 85221547401228) (lf 135802102669479) (lf 135802102669479)) (lf 999920077649821850) (lf 3408225)) (node (node (lf 101715094462601) (lf 8264925057125391384604) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548445) (lf 140747891458070) (lf 1548445) (lf 1548445)) (lf 1892455) (lf 954870333855924252))) (node (node (node (lf 13355901063) (lf 6641512492847125954576) (lf 13355901063) (lf 13355901063)) (node (lf 57727112224777) (lf 864791188308672552) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 134149948997646) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1007731)) (node (node (lf 43433863536651) (lf 918813494055895056) (lf 43433863536651) (lf 43433863536651)) (node (lf 1466419) (lf 963865983540903982) (lf 1466419) (lf 1466419)) (lf 5839052823) (lf 3195173)) (node (node (lf 6641530511650192507012) (lf 7896026202248525037592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 698136016963354636) (lf 35737953542185) (lf 35737953542185)) (lf 6510338135) (lf 3383707)) (node (node (lf 10478164998020038606868) (lf 7822338307344378200092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564831) (lf 2097307) (lf 1564831) (lf 1564831)) (lf 15503777959) (lf 107213926793256))))) (node (node (node (node (node (lf 548869) (lf 107215269134376) (lf 548869) (lf 548869)) (node (lf 990895282651873428) (lf 1008892084881047580) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 1044925283906158628) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638249672)) (node (node (lf 79791760605864921497911300) (lf 684626313432203280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1008911876090232872) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 140751448211476) (lf 1663051) (lf 1663051)) (lf 17248919741)) (node (node (lf 96216999387275) (lf 7896161305839299887120) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 7084369478396991160372) (lf 12282388627) (lf 12282388627)) (lf 135804116164807) (lf 3227943)) (node (node (lf 7822230220957885309060) (lf 7822284261949826400280) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543145) (lf 747682759690207244) (lf 4362543145) (lf 4362543145)) (lf 6375989279) (lf 107212047712272))) (node (node (node (lf 1335443) (lf 900815587817930787) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 6715398556030482104350) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 1071957876786708536) (lf 117111747322053) (lf 117111747322053)) (lf 15906480301)) (node (node (lf 1138699) (lf 6715326490739862650896) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 810742496161595436) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 108863999754296) (lf 130306155323533) (lf 130306155323533)) (lf 2105537)) (node (node (lf 1140957193) (lf 6420178589958019465240) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 864791189248278582) (lf 101716973625493) (lf 101716973625493)) (lf 712729) (lf 3506497)) (node (node (lf 100615582834823) (lf 711654505716105244) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 891797947900542990) (lf 1564861) (lf 1564861)) (lf 1925351) (lf 864774695835664408))) (node (node (node (lf 13221568645) (lf 105558351306816) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 7527136360068471586846) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 127557308735592) (lf 127008023060679) (lf 127008023060679)) (lf 2007157)) (node (node (lf 86321394720907) (lf 7379472327789397770256) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 7822338316140471222316) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 17181769832) (lf 114912724066449) (lf 114912724066449)) (lf 3260681)) (node (node (lf 14161436819) (lf 954846689523728408) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 963875879145553984) (lf 65424633159703) (lf 65424633159703)) (lf 104576584825608356753915930) (lf 3457359)) (node (node (lf 1253401) (lf 6641602571436743295004) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1107970730417373204) (lf 4094074909) (lf 4094074909)) (lf 6778560549) (lf 819740898585133084))) (node (node (node (lf 2617434119) (lf 117660831105102) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 954857684640038952) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028745) (lf 13959757832) (lf 7047028745) (lf 7047028745)) (lf 16577781943)) (node (node (lf 6346382602072256233604) (lf 7084369458605781860368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385041) (lf 8264961095818015064110) (lf 385041) (lf 385041)) (lf 64327135043605) (lf 3375389)) (node (node (lf 117110136283283) (lf 783709903281045528) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 10402988040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820749) (lf 3162467)) (node (node (lf 101165338640520) (lf 7896017197248293535772) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228309023) (lf 13154345028) (lf 4228309023) (lf 4228309023)) (lf 7986798663) (lf 878301993499017246)))) (node (node (node (node (lf 1106053) (lf 112163272884264) (lf 1106053) (lf 1106053)) (node (lf 10551816850382935736334) (lf 783713199668396062) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 140748495478820) (lf 565315) (lf 565315)) (lf 15906726059)) (node (node (lf 84122371432583) (lf 6346382602065745772560) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 963886874261880872) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 7231952421693516349462) (lf 13758980235) (lf 13758980235)) (lf 140753327849660)) (node (node (lf 96217938911371) (lf 6346382606463792283672) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 7527136372163099492404) (lf 31339638464533) (lf 31339638464533)) (lf 1108007568553951430) (lf 3522869)) (node (node (lf 47832447000599) (lf 7822320290746845429784) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 114359612309516) (lf 101717107974297) (lf 101717107974297)) (lf 1826975) (lf 954842291477438480))) (node (node (node (lf 872488965) (lf 1008901984982138926) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 7822203200455068467230) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 891820488761327684) (lf 125907571875973) (lf 125907571875973)) (lf 16040943791)) (node (node (lf 11476770955) (lf 7822131135164449013776) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 7822239236948668891180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 17181376568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3187075)) (node (node (lf 114908697043081) (lf 7526983234382605828120) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 1008906378532208694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 696393) (lf 3195205)) (node (node (lf 118208171532435) (lf 6715326497336932417564) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 1098963530759962638) (lf 1564851) (lf 1564851)) (lf 1990891) (lf 107212584894488))) (node (node (node (lf 11074183301) (lf 963875879145463872) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 8265006123018195828766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 140753058881640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 134706483601589)) (node (node (lf 112710479093899) (lf 7895981161854204739600) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664260750) (lf 7896161321232462676012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329702032) (lf 17181884534) (lf 123159329702032) (lf 123159329702032)) (lf 3178765)) (node (node (lf 29139004497941) (lf 6715389545532692463640) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 8265105220901695832128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1810587) (lf 3490135)) (node (node (lf 31337759301641) (lf 6641611578635998052380) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 747682760361295894) (lf 12953559197) (lf 12953559197)) (lf 15638241445) (lf 900805692213452828))) (node (node (node (lf 10134560903) (lf 963886881576763476) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 864786790262095912) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 140751448113160) (lf 128107132035271) (lf 128107132035271)) (lf 974953)) (node (node (lf 7527046286980775231620) (lf 7379562399781945344016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362444817) (lf 7822284274044454305838) (lf 4362444817) (lf 4362444817)) (lf 990909030104334484) (lf 3522845)) (node (node (lf 99516071190661) (lf 6715425574329711493144) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 891797947497889800) (lf 1515577) (lf 1515577)) (lf 14832804045) (lf 3252619)) (node (node (lf 253979) (lf 8264961085922410414108) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 15570526312) (lf 12953575583) (lf 12953575583)) (lf 15638257863) (lf 954849988058832926)))) (node (node (node (node (lf 1597573) (lf 123156241842216) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 954849988058611742) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 114360350629926) (lf 1614019) (lf 1614019)) (lf 1071986469458493610)) (node (node (lf 110510650499205) (lf 7084252365015470014480) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 6715398563727063498796) (lf 3020251173) (lf 3020251173)) (node (lf 42336231399437) (lf 13959987236) (lf 42336231399437) (lf 42336231399437)) (lf 17249001663)) (node (node (lf 783705509597364358) (lf 7084252369413516525592) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 8265006135112823734324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108007568553853078) (lf 3522871)) (node (node (lf 47832447049751) (lf 7896125281440327368728) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 1107970729880502284) (lf 864792845495992472) (lf 864792845495992472)) (lf 843877) (lf 702645109250031640))) (node (node (node (lf 1409392645) (lf 878307492533633076) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 7527082316872943042590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 1098986071620747332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909417)) (node (node (lf 7453250302387237781643) (lf 810727101253877776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7527136367765052981292) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 127556637229126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3260675)) (node (node (lf 114358941221000) (lf 8264852997332330070040) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 7822320312737077985344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 598041) (lf 3211591)) (node (node (lf 118209782210711) (lf 8264852999531353325596) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 10403086356) (lf 1466523) (lf 1466523)) (lf 1990819) (lf 963877532842246168))) (node (node (node (lf 1105927) (lf 954873085252239432) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 954849988058923038) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1108019659154571380) (lf 57729259987013) (lf 57729259987013)) (lf 134705544077493)) (node (node (lf 112709673787525) (lf 783705505234534416) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461229) (lf 7084360467899201519662) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 140751448358950) (lf 16309199059) (lf 16309199059)) (lf 3211535)) (node (node (lf 46731190509573) (lf 7822194189957278826520) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669491) (lf 1008922871206674510) (lf 135802102669491) (lf 135802102669491)) (lf 1728715) (lf 3539291)) (node (node (lf 3825410057) (lf 7527055294175667142684) (lf 3825410057) (lf 3825410057)) (node (lf 1548469) (lf 1044920335768289302) (lf 1548469) (lf 1548469)) (lf 16443547845) (lf 85767142006812))) (node (node (node (lf 11208351879) (lf 5829855753602429288464) (lf 11208351879) (lf 11208351879)) (node (lf 7046766629) (lf 1008901980485435432) (lf 7046766629) (lf 7046766629)) (node (lf 114912455598217) (lf 135249326424076) (lf 114912455598217) (lf 114912455598217)) (lf 958521)) (node (node (lf 43432789811215) (lf 7896071233846752313360) (lf 43432789811215) (lf 43432789811215)) (node (lf 532521) (lf 7896125293534955274286) (lf 532521) (lf 532521)) (lf 1098999269653250196) (lf 3473695)) (node (node (lf 117108525670533) (lf 8264952076524132401176) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 1098963530357309448) (lf 4362543159) (lf 4362543159)) (lf 14832738461) (lf 3187075)) (node (node (lf 1269907) (lf 7822284264148849655836) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 16509747227) (lf 1564855) (lf 1564855)) (lf 16040911015) (lf 1008895937332641822)))) (node (node (node (node (lf 1597575) (lf 878300894926897196) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 7822194193255813709854) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 1107976778201088038) (lf 1613893) (lf 1613893)) (lf 15906726061)) (node (node (lf 900799099506311300) (lf 7895909104260166680592) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234829) (lf 7895990184446622285868) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323595) (lf 101166210285606) (lf 130306155323595) (lf 130306155323595)) (lf 140753998954686)) (node (node (lf 1187857) (lf 7822122132363240767512) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 8265096207105371308084) (lf 99517816152213) (lf 99517816152213)) (lf 5839167513) (lf 3350935)) (node (node (lf 118207768879251) (lf 1008889885857792024) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 10403037198) (lf 516157) (lf 516157)) (lf 1892581) (lf 774702701744513048))) (node (node (node (lf 4630814725) (lf 900827140072210486) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 7527091324072197799966) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 1071965573368102982) (lf 47834058006599) (lf 47834058006599)) (lf 16443662515)) (node (node (lf 42334217707533) (lf 1008885487810969616) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 8265006130714777223212) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 15973613678) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3547567)) (node (node (lf 12013707411) (lf 864774695634141208) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7822338327135587500096) (lf 31339772698647) (lf 31339772698647)) (lf 761883) (lf 3391821)) (node (node (lf 7896026205551489900690) (lf 85767141785628) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 891797948303196180) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 107212853018652))) (node (node (node (lf 4764803079) (lf 954875284275494988) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 8265105202209998159902) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 78074452492296) (lf 57729259986953) (lf 57729259986953)) (lf 13798700558169410289718)) (node (node (lf 95118293049477) (lf 7379508356586416799760) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154452497) (lf 8264952088618760306734) (lf 3154452497) (lf 3154452497)) (node (lf 1744981) (lf 8560181070686570725444) (lf 1744981) (lf 1744981)) (lf 3277077)) (node (node (lf 99516071190675) (lf 6715398552731947221016) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 90170356359204) (lf 135802102669463) (lf 135802102669463)) (lf 1810525) (lf 3473761)) (node (node (lf 101715094446217) (lf 6715425576528734748700) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592311) (lf 11007123492) (lf 4362592311) (lf 4362592311)) (lf 7047274567) (lf 963856087936163868))) (node (node (node (lf 13356032135) (lf 6715299469142098378768) (lf 13356032135) (lf 13356032135)) (node (lf 3825541129) (lf 1008906378532012072) (lf 3825541129) (lf 3825541129)) (node (lf 936859236700815496) (lf 135249460641806) (lf 936859236700815496) (lf 936859236700815496)) (lf 1007723)) (node (node (lf 43433863667727) (lf 7822338300747308433424) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691421747) (lf 1008901980485697582) (lf 3691421747) (lf 3691421747)) (lf 7986667543) (lf 3309861)) (node (node (lf 7822122132367603810436) (lf 8264961083723387158552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 698139315498287116) (lf 35737953542169) (lf 35737953542169)) (lf 6510338127) (lf 878285499884830736)) (node (node (lf 10478164998020038606860) (lf 7896125283639350624284) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 2097275) (lf 1581121) (lf 1581121)) (lf 860201) (lf 95668450738216))))) (node (node (node (node (node (lf 548871) (lf 109962102112296) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 8265096193911231774748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 1071946881670430756) (lf 140750441922748) (lf 140750441922748)) (lf 15638233288)) (node (node (lf 79791760605869319544422404) (lf 7822104113566684741648) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 963880277192015912) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 101165136543766) (lf 5302231115) (lf 5302231115)) (lf 140753864851676)) (node (node (lf 87420906365063) (lf 8265105194513416765456) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 7379517383576880857140) (lf 16308953267) (lf 16308953267)) (lf 135804116164759) (lf 3309863)) (node (node (lf 1237015) (lf 7896071238244798824472) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 828747552983023628) (lf 4362543129) (lf 4362543129)) (lf 1843423) (lf 878296495001272336))) (node (node (node (lf 1597587) (lf 107214061289518) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 7084333437505344225310) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1098979474550980664) (lf 112713432342661) (lf 112713432342661)) (lf 1067481769849749676)) (node (node (lf 1006739467) (lf 7084261372214724771856) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 7896017206044386557996) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 13960151096) (lf 121509793800333) (lf 121509793800333)) (lf 17248821441)) (node (node (lf 79724190736521) (lf 6641539518842936737816) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 7822284278442500816950) (lf 134702591025317) (lf 134702591025317)) (lf 6510256201) (lf 3522881)) (node (node (lf 118207768879239) (lf 6346391615862070296604) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 114359612325902) (lf 1548467) (lf 1548467)) (lf 1990887) (lf 900803493190197272))) (node (node (node (lf 10000375941) (lf 107215269249088) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 864777995108745246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 130855843618926) (lf 118210990497927) (lf 118210990497927)) (lf 7852433461)) (node (node (lf 95117487743115) (lf 7527046280379342618640) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780147877691534) (lf 8265060173910305767468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085524113) (lf 135255768875116) (lf 123709085524113) (lf 123709085524113)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 963853888912687128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1008911876090347584) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827037) (lf 3539279)) (node (node (lf 13745439023113) (lf 7084324429206577840156) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 10403102742) (lf 4094009373) (lf 4094009373)) (lf 15906709733) (lf 878301993364799516))) (node (node (node (lf 4764917767) (lf 123156241842254) (lf 4764917767) (lf 4764917767)) (node (lf 3825541159) (lf 1008900880973791272) (lf 3825541159) (lf 3825541159)) (node (lf 114912455614661) (lf 127552476479496) (lf 114912455614661) (lf 114912455614661)) (lf 16577650871)) (node (node (lf 7526974222789667537028) (lf 819734302253563920) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362444841) (lf 7379562416274619760686) (lf 4362444841) (lf 4362444841)) (lf 102762974726246480931749908) (lf 3391773)) (node (node (lf 86321931657349) (lf 7822203197156533583896) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 738675560167014408) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 3285391)) (node (node (lf 101165338624136) (lf 8264952078723155656732) (lf 101165338624136) (lf 101165338624136)) (node (lf 4228243487) (lf 13288824902) (lf 4228243487) (lf 4228243487)) (lf 6912794663) (lf 864777994370547742)))) (node (node (node (node (lf 1138821) (lf 116559171977256) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 819741997224230942) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 828753601303609382) (lf 581699) (lf 581699)) (lf 16040943819)) (node (node (lf 110510650499207) (lf 6420169578360718196752) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772016811) (lf 1008922871206674472) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 140751448227862) (lf 15772246155) (lf 15772246155)) (lf 134156258083004)) (node (node (lf 96217938911367) (lf 6420169582758764707864) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 864790089736650804) (lf 64324987297813) (lf 64324987297813)) (lf 999917328870719638) (lf 3359031)) (node (node (lf 30238650327059) (lf 7896107267041817853976) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719513) (lf 1044920335097200652) (lf 106115288719513) (lf 106115288719513)) (lf 1843297) (lf 954870333050617872))) (node (node (node (lf 1409359877) (lf 1008901980485607470) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 7895990176750040891422) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 114362363895876) (lf 125908377247941) (lf 125908377247941)) (lf 16040911023)) (node (node (lf 13624254603) (lf 7895918111459421437968) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 7896026213243641315372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 108864805060676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195139)) (node (node (lf 79724123619464) (lf 711652309242986520) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 8265105215404137693238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 696345) (lf 3293509)) (node (node (lf 118209782145171) (lf 7084261378811794538524) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 1107970730014720014) (lf 1564843) (lf 1564843)) (lf 1925315) (lf 954846689523949592))) (node (node (node (lf 13221666949) (lf 1008911876090257472) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 900806792127774750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 1099009161364930670) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443547861)) (node (node (lf 112711552835723) (lf 6641611572038928285712) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 8265096202707324796972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 8560118003799113007142) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 46731190542357) (lf 7084324427007554584600) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1008918473160114252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827027) (lf 3359067)) (node (node (lf 1677910025) (lf 6715398554930970476572) (lf 1677910025) (lf 1677910025)) (node (lf 1581245) (lf 882790749182656534) (lf 1581245) (lf 1581245)) (lf 16443613413) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 1008922871206674499) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 900815587817930792) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 78074720927756) (lf 114912455614601) (lf 114912455614601)) (lf 974905)) (node (node (lf 7527046286980976582788) (lf 7527136352371890192400) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 532525) (lf 7896071250339426730030) (lf 532525) (lf 532525)) (lf 1098999269653364884) (lf 3359007)) (node (node (lf 117108257235077) (lf 7084360455804573614104) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 114359612276744) (lf 35737953558581) (lf 35737953558581)) (lf 1810645) (lf 3342711)) (node (node (lf 221203) (lf 7379562406379015110684) (lf 221203) (lf 221203)) (node (lf 1581247) (lf 15838961772) (lf 1581247) (lf 1581247)) (lf 15638257831) (lf 954870333990141982)))) (node (node (node (node (lf 1138823) (lf 123151745310760) (lf 1138823) (lf 1138823)) (node (lf 122606218043535) (lf 1008893184392364062) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 1044926383417786406) (lf 1630403) (lf 1630403)) (lf 1941613)) (node (node (lf 110511187370117) (lf 7526974222785304559632) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094009381) (lf 7084333445201925619756) (lf 4094009381) (lf 4094009381)) (node (lf 12249124504285601153092) (lf 127554355527716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16577847487)) (node (node (lf 783713206245908618) (lf 7379400274593406222360) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593222676) (lf 7896107282434980642868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 9076798001593970114710) (lf 3359035)) (node (node (lf 84023517438318590189256710) (lf 8265060162915189489688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717040857240) (lf 140747891376140) (lf 101717040857240) (lf 101717040857240)) (lf 843843) (lf 878287699444989976))) (node (node (node (lf 2483134469) (lf 963869282075697204) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 810734799580200990) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 140750642962500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 893033)) (node (node (lf 1155085) (lf 864770297587630096) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 864785691690139692) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 135253218738246) (lf 43435743043599) (lf 43435743043599)) (lf 3350935)) (node (node (lf 1543675923) (lf 774702701744554008) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7896107289032050409536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778333) (lf 3227975)) (node (node (lf 118209782145159) (lf 774704900767809564) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 738675560972320788) (lf 1400987) (lf 1400987)) (lf 8929278100447367282850) (lf 1008889885857701912))) (node (node (node (lf 1006706695) (lf 963880284506996808) (lf 1006706695) (lf 1006706695)) (node (lf 127005875298439) (lf 963857187447881758) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 140753864188020) (lf 40136939708425) (lf 40136939708425)) (lf 1103514964915290292)) (node (node (lf 95118293082253) (lf 7895990169053459496976) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485265) (lf 7527082325669036064814) (lf 3154485265) (lf 3154485265)) (node (lf 14295916691) (lf 8781695115361749106744) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 46732801187861) (lf 7895981166252251250712) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 1008923970718318670) (lf 135802505339063) (lf 135802505339063)) (lf 1728667) (lf 3318163)) (node (node (lf 84122774184073) (lf 7822203199355556839452) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1071941933532561430) (lf 12684992669) (lf 12684992669)) (lf 16443547813) (lf 107212853329948))) (node (node (node (lf 13355835527) (lf 684626310882066448) (lf 13355835527) (lf 13355835527)) (node (lf 31338833158153) (lf 819754091852234792) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 17181016076) (lf 128106595131529) (lf 128106595131529)) (lf 860217)) (node (node (lf 43433863553039) (lf 8265006115321614434320) (lf 43433863553039) (lf 43433863553039)) (node (lf 335889) (lf 8265060175009817395246) (lf 335889) (lf 335889)) (lf 1761367) (lf 3522847)) (node (node (lf 117110136348821) (lf 7084369463003828371480) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655849) (lf 1107970729612066824) (lf 3825655849) (lf 3825655849)) (lf 1810589) (lf 3219847)) (node (node (lf 1269899) (lf 7896071240443822080028) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 16510050422) (lf 12819226783) (lf 12819226783)) (lf 16577781959) (lf 1008893184392585246)))) (node (node (node (node (lf 1204363) (lf 864785697394393132) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 7895981169550786134046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042086981) (lf 140748629696550) (lf 55531042086981) (lf 55531042086981)) (lf 130307900154029)) (node (node (lf 900803497552822404) (lf 711647908646338576) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 8264925065921484406828) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 13960003622) (lf 112713566560397) (lf 112713566560397)) (lf 140753462083774)) (node (node (lf 9346855575561) (lf 7895909108658213191704) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 8265105214304626065460) (lf 134702322573477) (lf 134702322573477)) (lf 794711) (lf 3375425)) (node (node (lf 87421443301511) (lf 7896161310237346398232) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 738675560569667598) (lf 516147) (lf 516147)) (lf 1925349) (lf 878296495538143256))) (node (node (node (lf 9463472261) (lf 963870381587324982) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 819741998834958366) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 1098987171132375110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577880243)) (node (node (lf 42334217805837) (lf 6420241635954756255760) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 7822320301741961707564) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423038629232654) (lf 16510484598) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3178761)) (node (node (lf 14161191059) (lf 900803493189976088) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 7896125303430559924288) (lf 65424767508503) (lf 65424767508503)) (lf 778315) (lf 3457357)) (node (node (lf 7896026202252887867526) (lf 954848888546983964) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 114359612375060) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 774704902311346204))) (node (node (node (lf 1543626759) (lf 1008918473160097859) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 783720896249823272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 90169080578056) (lf 7047028805) (lf 7047028805)) (lf 16577880279)) (node (node (lf 112710479093893) (lf 810727102998806544) (lf 112710479093893) (lf 112710479093893)) (node (lf 385065) (lf 7084369475098456277038) (lf 385065) (lf 385065)) (node (lf 5704933445) (lf 9002902928456405270596) (lf 5704933445) (lf 5704933445)) (lf 3211543)) (node (node (lf 117108257235091) (lf 7084333434206809341976) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 130852286586990) (lf 135801968418983) (lf 135801968418983)) (lf 6510321749) (lf 3490145)) (node (node (lf 84122707067016) (lf 7084360458003596869660) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592303) (lf 11141341222) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 963877533110681628))) (node (node (node (lf 1122313) (lf 7084234350616960499728) (lf 1122313) (lf 1122313)) (node (lf 7046897705) (lf 105558351282216) (lf 7046897705) (lf 7046897705)) (node (lf 1044945627757707400) (lf 101165002326036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17248985325)) (node (node (lf 81604190059559036492267526) (lf 7896125277042280857616) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 7896161322331974303790) (lf 12282405043) (lf 12282405043)) (lf 47834326425623) (lf 3326245)) (node (node (lf 7822230220957885309074) (lf 7379562404179991855128) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 698140415009931276) (lf 4362543157) (lf 4362543157)) (lf 6510338079) (lf 734172510832263184)) (node (node (lf 85837127663780156267462668) (lf 8265060165114212745244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 747687708499165220) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 128108541542600) (lf 107214061027368))))) (node (node (node (node (node (lf 548883) (lf 109964249595944) (lf 548883) (lf 548883)) (node (lf 8117414155484147122316) (lf 8265105201110486532124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 1098968479434702884) (lf 140750441922744) (lf 140750441922744)) (lf 16040960235)) (node (node (lf 79791760605869320014209030) (lf 7895891089861657165840) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11611234443) (lf 1008918473160097832) (lf 11611234443) (lf 11611234443)) (node (lf 5302214667) (lf 108861718052886) (lf 5302214667) (lf 5302214667)) (lf 140753864851644)) (node (node (lf 96216999387271) (lf 5829873772398985314328) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 8264961099116549947444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 135804653068487) (lf 3391797)) (node (node (lf 30238650343447) (lf 8265006119719660945432) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 882790748511567884) (lf 3825541145) (lf 3825541145)) (lf 1827031) (lf 878300893047848976))) (node (node (node (lf 7158066364012550996100) (lf 963865983540813870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7379481342685233922078) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1107986673805738040) (lf 125908377215173) (lf 125908377215173)) (lf 1957999)) (node (node (lf 80396297311661228071944203) (lf 7379409277394614468624) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 846771849111306380) (lf 8264952087519248678956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 127555697705016) (lf 130305886822541) (lf 130305886822541)) (lf 17248821441)) (node (node (lf 114908697059469) (lf 6715326495137909162008) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025301) (lf 8265006136212335362102) (lf 134702591025301) (lf 134702591025301)) (lf 794709) (lf 3547567)) (node (node (lf 118209782161559) (lf 6420178592157042720796) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 1044920335231418382) (lf 1548459) (lf 1548459)) (lf 1892547) (lf 900827138058944536))) (node (node (node (lf 11074117765) (lf 954868679756505152) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 7822284265248361283614) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1071984265065775208) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662549)) (node (node (lf 112709673787531) (lf 774698305979777040) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 963864884029276204) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329734856) (lf 135255903092846) (lf 123159329734856) (lf 123159329734856)) (lf 3326217)) (node (node (lf 1220629) (lf 1008889885857480728) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7896161332227578953792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810643) (lf 3391829)) (node (node (lf 31337759301653) (lf 7822194192156302082076) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 10067337238) (lf 12953559221) (lf 12953559221)) (lf 16443580645) (lf 864776894858919964))) (node (node (node (lf 4765048839) (lf 123151745400899) (lf 4765048839) (lf 4765048839)) (node (lf 2751782921) (lf 810743593928343592) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 135249057988616) (lf 128106595147973) (lf 128106595147973)) (lf 1112522164304265398)) (node (node (lf 7527046280383705464964) (lf 7822239221555506102288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020234769) (lf 7527136368864564609070) (lf 3020234769) (lf 3020234769)) (lf 134704470204565) (lf 3440925)) (node (node (lf 99516339658901) (lf 7895990173451506008088) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 747682759421771784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241755165) (lf 3457393)) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 13288562758) (lf 12953575607) (lf 12953575607)) (lf 16040927463) (lf 878307491057238046)))) (node (node (node (node (lf 1204357) (lf 116561319460904) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 864777994169024542) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 882796796832153638) (lf 614467) (lf 614467)) (lf 16040943787)) (node (node (lf 110511187370119) (lf 6641530507245635469328) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 1008923970718318632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 91270471270436) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17249001711)) (node (node (lf 6420178585566483398790) (lf 6641530511643681980440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 7822284277342989189172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1108007568553951382) (lf 3424567)) (node (node (lf 47830836371475) (lf 918817892102406168) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 1071941932861472780) (lf 106115288703129) (lf 106115288703129)) (lf 193520556818524) (lf 963877532305375248))) (node (node (node (lf 2483101701) (lf 1008913530592428078) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 8264925058224903012382) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1044942876092203076) (lf 117111747289221) (lf 117111747289221)) (lf 131407344877742)) (node (node (lf 11476787339) (lf 774698303698042896) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 127556503011396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3219847)) (node (node (lf 936828446616682632) (lf 7822131139562495524888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 7527172407557188288576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 794697) (lf 3342661)) (node (node (lf 100615985488007) (lf 7526983236581629083676) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 140747891392526) (lf 1564827) (lf 1564827)) (lf 1925283) (lf 954870333587488792))) (node (node (node (lf 13221798021) (lf 1008913531800387648) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 918821190637289502) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1108016360619688046) (lf 1646665) (lf 1646665)) (lf 16443547829)) (node (node (lf 86321394720901) (lf 7084333429808762830864) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 8265105209906579554348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 8781478932684030279718) (lf 5704933395) (lf 5704933395)) (lf 3244301)) (node (node (lf 46732801155093) (lf 7527046284777389129752) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 8265096220299510841420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1827019) (lf 3391835)) (node (node (lf 31337759285257) (lf 7084333436405832597532) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 891797948437413910) (lf 12685058221) (lf 12685058221)) (lf 15906676933) (lf 918820090991370268))) (node (node (node (lf 13355786375) (lf 1008923970718318659) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 954858784151683112) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 90169349013516) (lf 128106595147913) (lf 128106595147913)) (lf 958569)) (node (node (lf 1171471) (lf 864770298527350800) (lf 1171471) (lf 1171471)) (node (lf 368657) (lf 8265006131814288850990) (lf 368657) (lf 368657)) (lf 1098995421161226388) (lf 3408159)) (node (node (lf 117110136316053) (lf 7527082313574408159256) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 1044920334828765192) (lf 3825655861) (lf 3825655861)) (lf 14832803997) (lf 3424633)) (node (node (lf 1286299) (lf 7527136358968959959068) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 15973179502) (lf 12819292335) (lf 12819292335)) (lf 16577847527) (lf 963857187447791646)))) (node (node (node (node (lf 1204359) (lf 123158389325864) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 7084324430306089467934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 1071947981182058534) (lf 1663171) (lf 1663171)) (lf 7315497005)) (node (node (lf 110511187435657) (lf 702640711941718032) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 7379481350381815316524) (lf 3020201997) (lf 3020201997)) (node (lf 12249124504285601153036) (lf 135250937036836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 140753999085790)) (node (node (lf 783713206245908614) (lf 7526974227183351070744) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740197) (lf 8265060178308352278580) (lf 101716973740197) (lf 101716973740197)) (lf 6510272597) (lf 3391803)) (node (node (lf 84023517546404981246148614) (lf 954846689524039704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532897432) (lf 698139315632504846) (lf 105565532897432) (lf 105565532897432)) (lf 843811) (lf 711652308504789016))) (node (node (node (lf 4630618117) (lf 1008905279020490804) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8264952079822667284510) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 114362498113606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317522370664)) (node (node (lf 24740957921293) (lf 900799095143464976) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 52232104501263) (lf 15570960488) (lf 52232104501263) (lf 52232104501263)) (lf 3449251)) (node (node (lf 82814444134824463330082835) (lf 783709901133512728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 8265042170506912530496) (lf 1499191) (lf 1499191)) (lf 761931) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 783712100156768284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855787295240175770) (lf 747682760227078164) (lf 855787295240175770) (lf 855787295240175770)) (lf 7047258181) (lf 878288799225069596))) (node (node (node (lf 1543577607) (lf 1008916274136809539) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981531652258) (lf 1008893184392675358) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028807) (lf 140753998405750) (lf 7047028807) (lf 7047028807)) (lf 2023543)) (node (node (lf 112710479126669) (lf 6715425569931664982032) (lf 112710479126669) (lf 112710479126669)) (node (lf 385069) (lf 7822230230848925761582) (lf 385069) (lf 385069)) (node (lf 16309215443) (lf 9076843020541638803512) (lf 16309215443) (lf 16309215443)) (lf 3522835)) (node (node (lf 83418980840614172431630340) (lf 8264916047727113371672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 8265105231896812109908) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3375457)) (node (node (lf 101715094462613) (lf 7895990175650529263644) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548461) (lf 1098963531296833558) (lf 1548461) (lf 1548461)) (lf 15369543845) (lf 954848888547205148))) (node (node (node (lf 11208417415) (lf 6346364587667236257808) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999397) (lf 864790088797028392) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 13959806990) (lf 128107132035209) (lf 128107132035209)) (lf 1693418338862825528)) (node (node (lf 43432789794827) (lf 7822320286348798918672) (lf 43432789794827) (lf 43432789794827)) (node (lf 532497) (lf 954858784151945262) (lf 532497) (lf 532497)) (lf 7986667591) (lf 3178789)) (node (node (lf 117110136283269) (lf 7527091320773662916632) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 140747891343368) (lf 3825655833) (lf 3825655833)) (lf 1826911) (lf 3416479)) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 16509788278) (lf 1564847) (lf 1564847)) (lf 16577781927) (lf 94568939094056)))) (node (node (node (node (lf 1335435) (lf 1008900880973979692) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 8264916051025648255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 891813891691561016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676941)) (node (node (lf 900803498022609030) (lf 6346391609265000529936) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125925) (lf 7084360466799689891884) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 127554489745446) (lf 130306155323589) (lf 130306155323589)) (lf 135255903944894)) (node (node (lf 1140973581) (lf 8264843990133075312664) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573461) (lf 7379562420672666271798) (lf 134702322573461) (lf 134702322573461)) (lf 6510272537) (lf 3408193)) (node (node (lf 100615985504407) (lf 8265096191712208519192) (lf 100615985504407) (lf 100615985504407)) (node (lf 1007679) (lf 747682759824424974) (lf 1007679) (lf 1007679)) (lf 1876163) (lf 810731500307120152))) (node (node (node (lf 10000343173) (lf 1008906378532118582) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049378) (lf 8264961087021922041886) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217785703672605851654) (lf 1107994370387132486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16309182643)) (node (node (lf 80999653353768227677749252) (lf 6641602564839673528336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 7896107278036934131756) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339945998) (lf 2097360) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3211529)) (node (node (lf 12013723795) (lf 918817891967893528) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8265060184905422045248) (lf 30239992635415) (lf 30239992635415)) (lf 1007711) (lf 3539277)) (node (node (lf 7896026205551489900678) (lf 1008892084880736284) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575901) (lf 1044920335634071572) (lf 4362575901) (lf 4362575901)) (lf 7852564549) (lf 810733699330375708))) (node (node (node (lf 2617368583) (lf 116553870327875) (lf 2617368583) (lf 2617368583)) (node (lf 2751782949) (lf 810742494416699432) (lf 2751782949) (lf 2751782949)) (node (lf 4899512329) (lf 91268592222216) (lf 4899512329) (lf 4899512329)) (lf 16577880247)) (node (node (lf 112711552835717) (lf 7822230214356251344912) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362461201) (lf 7822239238048180518958) (lf 4362461201) (lf 4362461201)) (lf 7852433477) (lf 3277079)) (node (node (lf 99516339626131) (lf 7379481339386699038744) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 698134917183275016) (lf 135802505322663) (lf 135802505322663)) (lf 6510321741) (lf 3514795)) (node (node (lf 101165338640532) (lf 7527082315773431414812) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592287) (lf 12349300792) (lf 4362592287) (lf 4362592287)) (lf 7449927751) (lf 1008892084880957468))) (node (node (node (lf 79790579942186610048679940) (lf 7379382255796850196496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 954868679756480552) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476249747592) (lf 135249863294996) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17248985277)) (node (node (lf 81605370723237347941498886) (lf 954842291477528592) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 8265096203806836424750) (lf 12148170899) (lf 12148170899)) (lf 65426780905495) (lf 3162407)) (node (node (lf 7822230218758660702340) (lf 7527136356769936703512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639465) (lf 10403020812) (lf 3825639465) (lf 3825639465)) (lf 6376054863) (lf 878287698908119056)) (node (node (lf 846763051944411276) (lf 954848888547295260) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 882795697320525860) (lf 106115624304824) (lf 106115624304824)) (lf 15638249700) (lf 100059182333987))))))
set_option maxRecDepth 524288 in
private def p21231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89c1ac85f704ad33fe2b98cfe84b7089c12d47478eee1d1a6e4c40b0b6e3722709c40d1c2510862058420849f088c1274dd38446381415d8dd29c2f17bc6f4411d823a020a3a1c2270e85385601681d10109384e27c84408a27088c289474386ae1d0a708c5dd1ba93826056855884b717dc12d45078e5602120edc1db1c11140e28385029c1f17ac2278d489c1b17ac2fe46d18ee61b42705c01d0231382601f809c8ecb113c30147158bda17f236fc7790e2a0e82361c6df0eca1b0a703c5a30bfd375611182671ba938162ef84b9087d380e2d5862e9c030cec6ee44f383aa0272277c4ef0a8e13ca6ffc5c71b2d10d620984349bfb03fc36a87349bf715bc1004df98aa6153c2854df78bd2356a252c413009212926fac32702f937ce31e83b69be3169c2d480269bdf0acc0894dcf881a0d0c3b58ddd1b9e1cda233c4150b8a012423384a5894e10ca24ec4a5093a1562281c5030ab1178e02d85e286bf18ec1db435d86ba0d7c1db476d8e361db26f6c5c51bcd09e62f5846704f137ae2e285fe8113181c312408787ee0eda000c0870002022212dc35904b537a6303862e9aaf075c6ab4de78bd217fa6f2c5c51bbd367e37286ee8e57367c3954de38062137a6f0c5c71bbf17b42ff4ddd844617941274ddb8bda35826ecc22704b5375e1fc858b0d35375615a824c9ba71cdc6e7824c8bc710342f184f7088137461fc858b0435373e3aa87048a270adc12644df881616fc26f84208a2314442a685129a8b01ec6a24dcd89a2143a6e5c6390ba616d26e4c4e108411c96209872480c70d0c031476b8bc613fc22046c58eaa1b12031c22300c51b563b586d49b8f003c00581b68893002c0dc40638bba018c127433580ea1122198c335074a0cc23a1c07b0e8537160d085890a1d370e0b4856f09d9370623882798b9217f20dfc54507e61a6a0ddc1bf002e06ea13bc27704f2325413a8ca684f309e41408c9084ef3194630827718b936fe09c817899ff00740658cfe848b175c12243558152038a1a9c35506a60eda6dec3ef06c50a7609c81b88463088401a829d046136ee05480e6828307c40a085589b730f246dbc3ed08091c3e3b8870e840b07bc1024db583ea07bc0724db389a619026d8c229050e009a6d7c68f0c81367602d8d9c9b5b179421fc40d087d36ae2068067088136a617e83b69b4f0ea41da82a69b4b089c2f985b499a3016402d8cd09b47045c35e4da181061be637c8d9f8eea1afa6cec40d087e366e04187318e621dcc35e4d99850a18ba6cbc5e70bfd36561ee83fc8edf0efc1fe46b78d6e1dba20fc40b083d364e3b987309b23364464f825f192936461398269191d363e11082309b1b0b143174d8b8bce17f26c4c319076d361e5fa866b17d5361632886889b0704e40bd4d8187f2086a6bfc1a10b12087a076c58b07f21a72074c0e9001a03b267cc3f119f135f62b58423095535ee2c386650d3535e60f583e3030e083a6bbc1eb07ca03ec1084d758c9a191c2da4d738eba1d7c391421b83e2086a6b8c3ed0b0a1a9434d85ef079a15a43458d6f8c0e060a6b6c5850d4a35ae1f6869c881315c434541838d121a2c31c85cd0b6905f60be800f0305101e11280410baa0c9412140a188120e8c203409f8142002c04f46af80d6027a356c0090d5e1ab26b4c60d091d113603c84150a1217d42264d6787ee1a7a6b2c5cb0c01358e2dc82309ac3089c1ab825a9abf0fcc34c4d5d844e17b412c4d5b8b8e17fa6acc305076d12be2b584ae86cb0bf41b24d57827206f26aac413044a013c0134d5389a2156236cc7750db135465d485589a9f175c02784328e5b1d543964d4d8eea1be26a5c6390ccd1bf623585eb1a911ad635a86fc816707d40594447882a111a6a4c4150891351620a8d448d771bd42c786bb0ec134f62be858315911bb669e86ec9a8f12f4379c6b90de5097612e85f30bee1a7a6a2c5f90891350e2fb825a9a83089c12e4d3f827206da3a0c57b0ac212f42c787411a7b1de43ab4d3b82e605840134d3982ba05b40134d37850a0b2a101c56f040534d62b584ea9a6710542264d2d83de34b2698c2270bf20972367c76b0d9d34ae0f78d2a9a5f1de43a046db8eca1b6a385c6bb0e151d2e3ba872a8e8717e412d47118dca1d6235cc6b90e851406280874b0ebe1c42691c1ef1a4534b62b98d2b87960812694c72d0eaa1bea675c57319d5349e38487710dcd348e2ba8d229a4b07c40fa81109a470f641024d21850a0b1a302c5e90bf9180e301859b0c09347e0bb842f09e51d9e35c87669a3b0e3c6774d1b87620b3a68cc0dd0409345e114822b076d345614282ac9a270f5c311868c9a230f6c67e4d0f8e3e1b963bb86e48283050410d4d0d8e3e1c1e3bb87069a17105c20c85589a130bec1894d07862e340a682c2fd1a070a141e783b69a030f440b38ce499ff081410083d102fd33f617d834899f705bc0f24cf983e2067c10d47638b8e17f2392c5d308691bfe37b81178ee61bfa08ac115002a045a355c6bb0e49166635587630b3133de09c8026843b07c410e4cf589a213b2679c71d19e31de43764cef878e0ffa676c3cf055133ae0f780e107aa0812674c57b0b1d080e0f781690405339e2d585a303e2086c0d0819f0ccd33960f7820299c707a42b083bf03f133860f5857d07be083a66fc4890951) (ReplayFast.packedGroup 6 0x3392353c5690d4d3aae1e683ed1d553b461e6868a9d9f069c1b34ecd87da1a8c20143c18d461a2218ac3c1045e0dfc18a4ecb82ce07fa1f4c3e91a391a9e353868a9d930d5c03b8d3e9d1b18f47464ec78ba208fa762c2fb06de0c42761c23f0baa17443464d2d81ae34b2760c3cd1d7f1a8c7494ebd87b21a2a101c3d9040536f6242849699ab09446de4257866e09241ba8ccd04ae335275cc0d11d713aee14283f705953ae606280268e93173c21a470b86261c2c3a445858ad216122c8c485092916162c286a10b21084e1f185810326196410983491d6f1c3c3784eb58ba610ca12bc5f304ad3ace03982ca9d6313540a24eaf8ba2090a756c3ed07923aae35184049d530f247494ea789a21432752c0d51a4512fe24284be9d4705bc1974ea180e6009a74fc0d905593a7637984be9d370f347494e99845a0a9a74bc14b03f11a9635284049d2b05d46724e9387d210120fec15503f9394e08482ca9ca31cec3744d198baa08fa677c48f0ab11dde0268d188e630f9c1c48cee890f172c11f43a187ce0e34201434180b211642f280850e62110219fc5c31ca50a760ea829c852b0104120429388de1dda03fc055024201fa0c8c1cf1ca21be400040a78442103435f86bd1a9a045c6c98d8f1b5a10fc220829505260d0419f819107421ab424380a699ef01c467b4e918bca0932747ce5302463682746c13b060d382e0388e0b03813a2e01781231b4239da744c779058606cc08c4e8782460002742c0751c393a0e2f38d648a0f00c40e9850709bd16fe27185be8e2f158c25f86b90e2d1bae03986ea9d031af408b87709c0716947014e7f805a117c71e45d78bae013c12045c184e21704186807f0df208ca732c04b1cc912ce2e184b29cfb162410e4e7b8c760c1a73cc5cb1b2d39de2dc8e529ceb175c0278436882f02b420b4e738c1e0a3a738c5ab0b3a195208ec02b00aa0472737c04b0652393a736c1d300011dce23287729cd7170c20f8d8f09220a446dd4e698b9211c43b94725809a1c923b9c0490ee5399e210841f0ac613342f0c4970e761c5a289c5e10a2539962e583230485398e2f0876a9cc3170c20f4e5b8bd6396a72fc4890c25384e2708e129cbb020c6d1824c9cb711ac19a460188d6180272cc0731bf9395e36580c09cab01a409280a91a81394e01a82971b1d394601c830b0465393e2ea82429c9b0bf41f783669c97166c1204e49879e345267ac16f19e9391e0cd81449c8b01040368dfc9c87172c1204e418076170c71e830b1c7f1cbc35a82329c7b13842104e138b86363c69484209bfb17b42e58dd904b2090c68282409bdf010411e4d4382ce0f442b98ce4896700ec210823309b6350a137c5dd04de0932256c4ad0a9212ca6a0c5e500ce045c6f7824c8ef30b0c2f98d408d5f04e4357829c8dd70b0c3bc406580ca384a305c6eb03f502ae150860b015510061f3840080c301846ee82b91bf938ee298851d133138e61828db29c6f0a342da4e3589ce10da055c0ab051d38ce2f38de89c6317146cb4e2f87e60eda1a8c351037938b619384e89c570fe4714c58b043938860b181448b7f16fc2104e1183161102508c93d150a06245084e05856a0932358c6b101fd1b7602185c908651b6636c86dc9c0301b404d4dd591ba0df447746b18daa1ac26e9c56b095713ac2a984aa9b9f162c10c472589ce1c923bbc06f0eed372e24580b29ae330042ac498d8a3a14c44c64d6380be0ad42ee824c9a3f17142fe4d198b9e10ca688c0c3004d1de62f98258889717e422547778bd6112a3bac5df1ba50976113825c8ee7104c714477180aa38423b5c0591ba91da62098dca8ebf019c6e7475d881a1daa3aac0671c011d4e1108d628ea335c46b6474f8ad6347a0fcc1e903f1082e0f5820a842307ac108474d8ae63462119c221046507ee0f481fa83fb07a40fe473d86da3442109c1eb0425083e0f5820e841b07ac106424b8446092a220c40d08810936111824c887b103421e472788ba388209bc727026d1c4e39387128deb1c9c37a46eb8e4e1baa38dc75f0eb91b1e38d86c68e6f1d5439b40a78ed2029a39dc7690e791c263b887088d931ddc36446b38eee1aca38cc7770e751b5e3bc86d68e1b1de438646cd8eea1b32354c7730d51150e3a985428e2f1d442a146d78e9a150a364c74f0a850e8638c83a08d671c5c1d041378dae04da053c6c9014d002635980088d631ac400446a98d5200226fdc1ef1bf537760308e049b5b019c6ee45e388b2178a19ac415066909161128244846316f41184d7f80ce36b26b4c1f11afd105e20b8d689aef160c6bb4d6180ee35820a2c1f302890a3e114828e84b3089c12c4257844e095a247c417091d07fe0f781fe840307bc100420783de081a121c225048508fe112823e848308941204437882610da225c41508950c1e1158306847b089411e421983e2086210fc1f1043d085e0f882168867104c2194431882610c21b0c07706c1376e03b8dda9af70fcc6bd4d3180f634c26a7c4131a9d344e2b88d129c5312842194e278586359a712c199004d1abe08080268563076435742ab85560e9c1584e2388d235226e4c45d1b91388601c8dc89c3f01bc70ec5f11a9112962e784a49a0b0fbc6824e1b827e06f26a1c30902fd1db62f786070b691b863b686e086c3089c1b08d429c33)) (q (ReplayFast.packedGroup 6 0x17a46f88b67058e012c15b8b6116ea2dac5b485510a96155428584eb09c213dc57e4715847e0ebc2a887150bd21a7a38ac7650e2a2eb41da823f075e0b2c0fa81f3075217641538d5511a208946ff85c503de152c2aa860104b23c743fe8027046a012c275882504ce01644db8a67010629bc35e8155022e2f047318b96904b2e0c60b8c1100c22e7a3fecf1d0ffa20941338c17182212e45cf4b659ae633a25afc2c71e3523460158031170d1c566ff85c5047e07d41da83af03e204646ef82c68bb337fc5af85d9181208fc6ff8b5f0bb22dcc5b285c5076a0ebc4688715058d234611f8dff16be17645b98b650b8a3c8478d8c5511a238345b74b65876a0ebc2618b6505962eb46268b7796ee0b8416b88c098ab357478e4c4d8aa20ebc351869c96ef22f417688ce96e737fc2e28e070c492d7e2e2849f0c4a168c6e045d9847e2d7c2ec8dfe96cb130c69245d996d22dc42e283b5075e152c2aa85d91bbe2d9c16382b716ca3c247328b7316c213c42718a9905d229ba5b2cb770cfa0ea41d984871e2a012c19745d996e217142ff8b650bb217b42f58b671e222dac15b8067067e1bfc126423f9bfe38c411f4b6f88b2117c6154717805e00ac5c044df8b8a362a11fcdff0e2e19d41ac8b8d16de30bc0158123189a08fc601833f0b861bec36284df1d1e047402c8ba71e46305226fc44f08aa387461c423f96de31342e884df047e17642f885f319a2305404186bd1e32315211fc6070ba208fa62ac1170ed62e9a11fc2250752152c1d985551e2a08fc0098eef0b6a31466d78688989b181c133827104f630546018c21044e17cc2e88f151b8e004c2da471786b21c5c5f545e380b6366c2f14c4b8d1e312a38bc5e71bfe0ea41da82a70ba217fa26fc1f503e635542278e1d09be362c5b744df889e137c22a8d8b1871137e2278d8b185d0d666ff83b503e60ea40fa835909be1c5c6268d55054e19d2626c44f1c3a118c5b5845316d11c5e5b6846306b1137e1ac846309bd13363198c30892713342498716986b04640964c258c6630ea60ecb870ceb173c33a4c1b8c663112605c123171530260918b7e975b04840918b78975704cc69244df8c662dc2030c0a5023e12e4030444d84e639da1accdff089a0d6433784de8ef301346df4675893e02221acc27f1bfe07cc0fa86750cde19ac61a8d55175a302c5c88c25180e3a2c319805900aa313460c8bab06b21de25d6c27f17263024745863300b201546278c1b1e462eb2605c1f503e63554209827f0cfa2e546058e8b0c66016460e4c35986619f461a444d9bfe19bc26f827f0899137e5b9867d16ed11366ff866b0cea00c462884df0e52045c6c9863318ae34cc2268c5500b630a429180849beb37d42f985ef183537d662785f7182d113622685f10bea313a699c059049a0b8c0414c579bfe3144319866b0bb2176c2ee844d18ab30ec61f868f18813146018866b0cde16dc35f874b084218cc28c8c510bb6177479c841518a931463198c510d7a364c6148c571e713146628867d1899315e20a86330d7a045c35f874b18aa1dc402c824d05663c6c5d7cbaf0d1e2eb2614c05b088111362a8855503ea34cc2268c1b0a1e313c5c98e89023a2eb2226c44d18521a3c5c78f3517a930a65ec8f3517291d0e3478c2889bf09fc01885b70e4e108426f84db17be315c0918e870106070c3a1805903de30646fa8bb68e871d0c62bc1ef16f62e44193817d0386075c042805716f91d0e0f781f102463a1c04181c3039a016c3a18ec902fa0c9c5eb474397761d0c5d84c559bc6314e62b8c4d18a61a3c62a4c57983a19f462b4c1d8b9a18e433e8c51183a3cee3038da49e73310433e8c3c9c5b07cc0f7854b0aaa05ec71681789e6f173c2194f35839a3a1a799c5a30c493cc611a82a68867127c2194f2d80b609d47964f2f84d63cb60e980849be307cc0fa8df09e4f3c9c1184dff9bfe2fb2060c0a5023e0302795cbe508a62faa6ffcdff1e5318d45f54f278df61b147434f2588b230da78fc72b010537fe78f8dff0752152c3464f2383ea07c416181189b8f0ecc2aa825b1e1219021abc3571b8d3c8678d812c9e3f18c45f74f1d9e3a0ae415a8c169e3b155c2a8854b0aaa2e7c15b8d509e3707d40f881189e2b07cc0fa8f149b1b0ed41d78d8c9e3307d40f881191a4a0acc08d8e5c9e2f368c0414f15848208942cf80269e270f7c1fe47f983e607d43fb87f9004d3c46788825f04e22d9a788cbfd04ce2d92787cf0f04e609a45fe4f0f9806097c60a4f0d82523492785c189041936162b683d31b093c26192823e9e0f02f40fd4e518abe02f40fd8e511de13c162e785cd09d13c0e1ed834507fa3c0638787209dff18342ac4efd8452089c1624efb8ade02c42ac4ef98ac23a5a77bcd23008a3b4a77ac1ab0362009a779c4d109d53bc62af8dbc9ddf192432785b49ddb0fc42c481b3043516962d2859b0ca93bae1f8819f042d3ba62c481a104313b9e2c481a104353b962bd8ee38ac23b7c770c7110b1d10d62e98725086a0374103454f8aa6153c2874edf878a02dc0fd4edd87b21a2275ec5751d793b4e2ba8ed29db715d468042cd8b0e1a6a164c2cd075a0b226fdc1691bf53b2e1e88eca9d9f19947674b0586fa0dcc5824ed982d213aa2f0c5630bc13b5e1fb869c9dab035c6914ed387b2) (q (ReplayFast.packedGroup 6 0x364c3ae8c4b189103f6132811900a608fc01e8bed076a0ebc0f88da70e2e176404186bf0d7a35346c98605081a138415982c504a20b2c03b80fd18062e345d38bd304423a3c14b80a50d5a164c504818f088103f6206823f0232014c01e871701061af43688d931b4e176c220833b173a2e045e480a501fa063c0c987ff0d510cee11f811900a616e401e85db17da079c7458b5916f20cec60e8b8a8c0b30e45378753180117666d384591872118461b8c2b0cea30922cbcb9d1bba301227fc4b91b39138603e823f007a1c546d3823f00fa04b427044e38cca1452270c2d7115d127e2328f36887f30543198c1683972e945e88b8b18260c8c01580a5056a072a191c11d16fd099608c83af00ea0ed403d82c5047e01f401e82651e3a1c5215cc49f1a9d09961d7811900ea0ed403d82c508e62fb207fcc13056a2e9201ecbed007a09943c18323013e046403d803d04ca0c8c2e8809f0232002c2708243064a1e0c039807700360ed42a883af0aaa09fc61c8bd3174e10fc07f825b0596311c28a8c49057213fa21fcc390ba20ea42a583b30aaa12e4623860718a23692191c27f04e2300a07fc607007a0ecc2aa87830be613846b0827f04e230e45d38bd31806103402d81210ba2027c08c8b8d0036002c01580a51b4a090c1208323064a0a445df8641038a04d470c82b301fe1b4c36a86cd0d5a1cd436080c10b2e10fc0408491185e113c6a744e184fe176201ecded09c200f4271809f16c6046403b807900e238c440487810c0a099c608478184ce2e7a302c11900e20ebc03b83b5058a08fc25c8f1d025a234a270c03d16c613841338de5179513866f583b3075e17b41b484e30b8a027c08c800b048600f45b18605064a39942aa85eb1c86152c2768781071e344c73a826709c11e060ee83968c0b099c3c0409f808e027a271c03d1bca3c4212dc3b5075e3864759825a88df173c209804d16da101c3a48437093e11fa203c4e70cde301a13ecde70d3d099601e8b62813f17441528240807b027c01e8de517b900f601e826517bd027e01e8bdf04fa2faa01ec09f007a096c6f28d8684e7128c6da41c9824a046201ec09f007a1ee430180951be237aa04fc03d011e01b43dc85c51c6218141d785510d3d00f61da83af0a96155404f803d00d201b4037806b058a2f2c5cc8bcf04d2097c15a8bd3179238c4732840717aa07245d88bd709e212e45e684e315ed00f604f81f303e2046401e809d1be22d7c1398bc5037206dc1ad846e84e73c3c6b08bc904e62f4a5afc2a516bd11be2a8855508de142a04fc09f16eb002c01e811896e70ea42a586250b9a1a222d7c1f303ea16b42d78026813f027c5f444ff89fe2be2407c5ef0c5d072623a8602813f027c0958119011a01b430187b8813f0d640c285510a96155404f809908ee11b4036850d1c5a13ac2708269185e2efc0e48c3889c315542a584eb0aa206142868c11181e2edc0e4c4f909c207244ce472b8e563852125c2b304950cee02d80310106367435f86bd096e12d43a58d931cce30a2125c1170499072e40786bc80ff099c15a81cb067601fc6d1824a887f115421f4b6d83e607d4113807b004d2dae2e1803b1b42363a5b3c2630105203e11186d1022e093412580fd0b2a0634354480b988a144c609434198762f541a08c169013099c60b480799e60ff2402c3af0aa21a723fccba704d22e7a3dccbeb04d22f723c1c26704fe30523c0c27b18191316347818288e717c46f44341839a13e41a0423f82322dfc08f8123173601a45b141199bfe04645f48359047d10ce01d85c316ce0cfa1acc5cf008611cc219423f96da2dac5f48119076a0ea411f8225044e0a9c78787f706b2131414b8f0d044e2e0c1d78efd16f20ad43fd44c583de1ee42d48225170202f405b88090f02130c6a48783100908fe08c823f007e00a45b684c516fe2f845d9844d0df61cb46e444c580822f6a11fcb6d023207cc0fa8027047e09f413982690ff202642cf84c48ff32db40fa81f3004e08fc13e859f17d204646ff83b507521fe45b882a717be101c3378bf08ff309a4139827d098a02723c1c453180113166f88bdb17ba2f7c121838b1bb108fe2cf841516d62fa408c8dff0ff2090c11f8783098a201c3cccf2b17c113162a58555098a025c40b879917f219f429484e9101d08fe08c83af0236026417b823e8ff307bc3dd841516da2fa41da83a9054e1fe41ac8a6f08a6201c4058b7e96e316b42cf84c30c49202e05e80b71016130c3c14b6d97d62dae5f4811916d311dc3014b679a52107a5b0c633171d2d7e0208f1486b30d645c34a6f8aae15442a5855517120a5c6b8480397fa0ad45ce476597fa3c3c6b18c028bf30ed41d78b5e86b30a5c5ff423f9a3a200a08cc3b5075e07d40f8823f0bf22db461b8c0b0eca31141ac82c71826046415b812f174a12e44694359847e0d6462185ed0eca0ed41d7825917560b2a3b2cdff06b208fc7188c428bf30d645f58dff0b8a1d942fc85fe8ecb1d9411f8b6c8ecb08fc3b2826718251ff60418da30a251d963b2823f17151d963b28e0f047e302c3b28dff1c6200ac609805901061af408b851318891d9611f835918851c5609688b0847f0d6411f8bea8bb309ec610423f847e37fc1da83a90b8a176415387150bfe2dc40fa81f31aaa0ed41d785ed0bd6) (ReplayFast.packedGroup 6 0x4720a7c01100261714087c6070bce16d4303801100260ea42a5824281fb0164123812101061af4044c117101501f600085eb00cb37ac5f6406380c621e40a6888e80c705540a7887080c317ac2e28600800300042318bea80032fac0308bed03de07d40318001005200c4017824b00fa03ac110825a8003018c0308bed000203f4087806501fa2fb41258415007a2db47918049008a011c5d08bb917fe0154090808303a21afc2e08d4d011230ca087c06100c6000420a810f16da0124266410f80c2018c00080fd007a2fb408782211835043e607810f00b22e840908191010508862e7877283233c740c840fd97da092c01e800b00a601ec03a8db50442046c24f8083181e3a045d0400180c6018401e8bed076a07bc1d781f5000203f4005805300ea0b1411084a308e609cc075811b05220a940418b6b10060642110c265182503f6000806300c22fb407e806580ca304c02c822080cb0ed41d7847300ca0b12110c5dd044109965d281211e2e1dc2110c03d17da0ed41d784731e320b1207ec00100c200f40878f1d01fa01540c881e78242020a0c8c6bd022e09bc21f400180c60184000819100f6048407e4191882a2db4023804500f63c8c08e8191037304845d24191823600f45f681ef094603a414881211c262e7208ec121172d00060308063082a2db4023804500f600f45f68001176a2ef431984a31782181c7918b9700aa19ac5b58bc305221a3c5b94001807a000435f874b0e4d02263a985cd05220222087c0ef01f900060e8800081fb18cc2ab85510a9615546a880651889039602c8bdc80fb027c5ff406380c2018c03e8029006200bc0168bed03de07d412580eb054a2ffc5da85cf080e10da03ec03d17da07bc0fa810f00fa046c072827301c606e414882a50e5e0474649407d821e02d401e8bed03de07d40c8805b01061afc3a58d4d037203ac03e8291054a1d4c0f380fc83731244110407d807a016c04186bd022e1afc6a6874b17da181c05a807d03de152c2aa81f501d60a44152875303ce1d945ff82270be6104c2e7843708de35d42764191807a2fb40f781f5186e128c139812701d62e8c14882a500aa300404186f90ea5043e5f68607007a002c02281b903221244069810f0e96088619d824a8373011c022800b007a0a44068810f1a9a1d4c5ed410f821e07cc0f886bf0e66020c042812103862f942ed844109ea34940dc8b97038a2e62087c1f503e2016c02c805518222e8c161810e8323011c0228049016a00f40f781f101d2046c11086bf0106000402d805900ae070c6158bbb180230445e785b703220d5c60f4221807a2fb46a6822117722ffc2dc82330c4a0c342e68c3284431d2c5f681e7177616fc61e85cd0c49079e2db840b007a079c02d85db0106367435e8d930882099433c867b16b608842cc411d8d6a1d4a031c06100c6046c5f685570aa2152c2aa81210c663544622827300163492031c061023a309405a803d17da079c0f781f500b6176c6ce80830d7e1af43a58d4d1b2611043198b5d056e09946188063094e1d4c15cc29101d509962bf85b704ca107a15bcb5d0afe02d40f38049008e30c460285b71cc209962428e6681fb092c0f781f501fa0394075812704b70a94649424b8946129c616411d97da00a4018802f0c66018e0f781f51862018c60240fd83de07d45d08063173901960938d2480c7129c15280ea80c30464030807300c610fc01e811900c201cc0318bed04ca019407e811d00562d8208ec11900a608fc01e80830d7a045c13782b7023200f40398071068103f608c8053047e2e3460a8c4700561ff2031c26517da018c032c5d908b2096c61c406380c22fb4303811900e201cc1328053047e00f408e8065171230445e7802b01061af408b826f00c60acc4078c3e80cb00f411f811900a60994030807300e22fb4303811d00ca03f43478b9480cb00f401580830d7a364c0328bc4823b30e45c68c1517a600ac2f2875f0106312435e824b101d01962ed806481fb2e345be8b831726116c3af406184ca03f4030811d1871090e2628551075e0ecc2aa86410cfa1a6a08ecba3007a2e245f6825b023a1af408b8d631822174408c80190016006c1d98555184a181c2f98da50486178c620425b986e113c23082b91855018607e82650232014c11f803d00c2116c2ed84e100ee0c8c01580831b3a1af46c984b904b618cc5d4425b80ee2e64313825a8973046403b8bed0ba20064005801b0766155425c825b17aa181c2f98da504862f642f1ceef1b5d096e029875d048e37d45f685d10016006c1d985550c0a178c121832504b6190479d8c4e84b7006400d83a90a96096c3478d6e8c0b2fb43388c528bc7308c3a18c268647176c22d803d16f22df419186bd1b260192270c5db08b60464029803d17da0ed41d782c509c200ac5bc8b830ee21dd43828b8f0e6e181c220880f09ee2e4a270c11908b6014c11f803d0aae15442a5855501061af408b84e1173e144c6a885e3175d138622d811900a608fc01e80830d7a364c08b83af076a0b146ee803d08b62fb42a883af1ac62094303862f101e37d434d86690cfa306219dc5b7083d018608c8053047e00f45c68ba70056116404186bd022e01845e98077182a063e2f2876a80c32e9c5c6811908b20184623823f00a600f401580830d7a)))) (q (q (ReplayFast.packedGroup 6 0x1e062c58cf882e3057c0b880268eeb1cec6de4773870a0dcc4bd477187060dcc53d45cd8ad617323b6c383070a251a18dc3cf07620c6c153476b80e6373a12ec25d00e638a23b2c283076d1d7e1db82890c5d1d761d883a7076a1b323a6c9a1032624ca3a1c3b1074e0cb239bc10b004d1cd60ad8026831325ec5968189147d190618086408e4f0cb4197804b04811c5e17f80268e2b0f3c6818d17060216d2259c56b084612cc27446dd8ae6081a273c66309cd1b560af80268da70bc41758a648da30b1c35382ca8cbf0fdc331865f0d9b345c71b83b68d830be41d88347048e0b3a35ac3df07b628fa353c0731bb119ee14182ae8ceb0c041db4673893e0cca338c3b71a2e0a242da45af879e16ba302c8071af1180610d821d00e2044a2fcc049086d178e2648cbe8bbb01a46e745db85ea2a0a2ecc285079e000468382a68b9b108c254428f815e0a3a2e0c0f30b0608422dfc235055516de21184ee8b5f0aa42ccc317076d165e2c583f90d3d13fe31685b489cf197c2da44e1817636f226fc2891cbd13363158e5e898b0fc41db430d87a20c3225cc1930b02083a259c5530951127e1d882ae88eb0f44672446f84e23a3a125c243049501fe02c807e88cf07bc77d4463878a3942225c0591e5d10fe22c8f2c886b003467f41b98ba606e2203c3eb08090ece1f98ece875f134476c43638b023c2a1abc3c31d2d0d4601c8e3c869b04fc1a841ed8a5e263202fc05f1c0904de0f6813684430f14110434b807639821a0c0671d210cee1e68ecc8653117c6f14323807216fa14ec06b05390c362b78e94857309a46b142b783de1d32044c31f0111014e2e98052854b0f3435342738aea3b72137c4750db9091603d844a809f013c122426583de0f64346861f0c32156426b85b484b70fb46b5876d0d35092e2c580ed1bae33e42f7866684870fac773423f8abe163a110c5671e0d07462b383fd1a1e3c1a0e5cd4f094a0a9a0e4c173040d06e62188573086903f62b380fc832303547654181890a158c2a1414f9ae6163a09dc19f07e20d8a08ec2c7059602a4750410f8ae6081207fc623081103f605c81fa81cb0d341ce834a813f160c6a3820c811304ec73d407580b209ba032c74b1a9a12ca029c04d1c6900b601d85c3084100ae035813903aa06f2000c00116c600b40158069039100ae5f68053005601b4035806f00ea0d6403240758aa2155428683af076a0b1401e8c3701fe2f4427c8a708057113c5ba81191be200ac2528d49186e1144616406597c211445f24053805a2dd401e8bed00a604640158be880a70ed42a883af0aaa07c4037808d00da01ac04582c50a1a29b450880e4805b00b408c8b7517da027c029844f1b6a129c0fa81ef01c60a44248802b007a30b40448c92805b014c2278b75007a2fb42a8855500de01b4047806900d61434032823f005a36d404f84a701fa324a032c3af076a0b140f888b110ea227445c818901c9014e01e8053023208fc1d7806d076a01a416288b100ca01bc5f68075116d03965e582b5173101d63cc835901fd0196029803d17da137c08c8069075e01b41da82c51e3a01d2029cb7517da07bc0fa802b01c6027c252829101ca37c4029806f00da324c07e87990bce019207ec1f503de038c1488db5092200f40448c2c81cb2fb45ba84a501ca026a044c5c3011103965ba8db517da07d40f780e30c3a0a44015805300da01a46c6806480fb170c01d807c813f07bc0fa82a501c5022601d814e80fb16fc1868e3e80eb08fc4584065807a2fb40f781f501c60a946498c2d0052022437b402b825609ca014c03b0b86363a000cbed005200ac03e800116de0474792402d823609cc11f402b97da00042e2802d005617ac300402d805a00ae0158be4805b00b40148001007a2fb420a8b6d08ce01d404f8d25023603945f0841516da07d40f98027044a01940f7803101061afc3a58f190b26107c24880eb05222dac5ed406580ca303a04fc41500522db404f805900aa2e7a04fc3af082a00a45b683b5058a01d42d7802d00022fb423385eb007a18bc04f406583de07d45fe8065021e2daa03ac02d00022fb4233841500522db401e83b5075e014c03a82c5013e17ac6f4409f837230b440580311e2d01965fe8c0f005e3c7c730402d807a00a40158119047e014c00d8c3716da01e403a81ca805700a400081f303de0194015802d013e1c5c5bd8e65170a06440c0832901f90646000809f00ca00ac0168b7b11a21c5c7328b8509ce03f63398b90813f01940178bdb013e2fb2032c05b0052000401e8bed03de07d40e8822100ca04742518273024e03ac08d8291054a020c35e8d930b2e2dac5d08ddd186101961108001007a019402d83b5075e07c416380fd022a046c04186bd022e064207ecba501fa304a110cbed1c6200020e8cbed000238c402d803d047e020c35e811717da00042e281d11bbe10e44128f1d1d21074602d823f01061af408b811900e606465f7851317b9053e20f8d291b1d04762388f36821f124415c4029800200a4032c5ed00c900a608e807d0022004c5f680010b8a00f4087800b023201246078c1108aa00a460b85f90bbe2e7c09084fe823b01f400581190092000401e8bed048e01645b7814f0bf23c7408e86bd022e144c12685e5187504760058119008a00a4041808503a2) (ReplayFast.packedGroup 6 0x2db408e42578566095a357c0710d5d2fb61df8bec97e30f140fd4bef84422aa25f6c97b03f51b0e0ad86c28edf0f7c3b7479981e21e625f5c0150016038a5e0cbc10b1d2f962be8ee097871d642c745f99786316c0918c6c894f129c2fc4be18aa615242764bd187a61a325e6c01d001e039a0bdc3011b6504f609e817a85cb08941724bb58aea1a32197c3b105fa1b4217fc00f05fe058c197487f8a5e21fa26ac4d517a121fe298887e912b15842af88948c970c0432544c583e213120e8c3c503a10bc61df81fa85cb08a415442df976a0b7c17882e485bf0b7c44e46c389b22f320cac6c303292f7629787cc93a314bc4e84bdb97b6260c28f8b4697b714a428b898493f315842af855d13f10c761e7831c90b7157c2ae885a97b30f4c777868c895315c42544bd7817226925eac57d0d7608325e9c52f1669034e069802697a30bfc7104bcf8ba20a525e6c2ff1c8d0b9644f82e51769192e3258db28ce30f3c3384735808a1cd25e5c6e504412f262e784308bf3173c2fc4bc582d601425e1c121023e31625dec53117792f06376820e977f139c34f4bbd8a3a149c4ce4599864216625ddc2fd1c5d24f6298852f127929ae638812318c524be1d883a7066523de28e8527168d22be0d0850c85bf0bac50442d185be0b4216dc5270a5e23da168c8af05b60b4453048af952a29ac17388ce85bf0b7c457410f8a62149c49740d781ae043a5dcc57d07be2ede2c786ed04212ed65078a1705ce22925d9c52f14812ec61ed8346975f14c445e4b9d900e08425c6c52f0a4e2cca168c2d105aa22d252ec51d117122f62938982915f22bc45e82e511610b7e17582df05e229725aec51d0a5e2a12457c2d305b222ba4b9c5b10b4e199a16dc2db05a223023a6c5b10b3e195221ac3f90869121e6488487194d062e3228b9c8313062c0c4463b971a18ea1d7c56f075d1be604286f91b1d062e0c5874c88eb15bc27541ff87f207bc1ec8d1708e905960b281fe8bb72d744b98b128b5716ac2ed41d983b2086a2d5cdb90b5529b6006800b0221005e00b8a6c8b572ebc2d5443583e210d25d7c3ed079a10121a4c3e3069107f61e1856503f92eb62b684e88dbb0f5436e420b830e082a0e4c56f07aa036c0e44bab8b1237325d4c22f19312e9e68c8ec70d0d25ce1fd897286270eec189417f9da63bdc0bf40ff87ae03fa4b9cb5d070a25ca5d2c56d169118ee31d84fe97470bec1ed86e71e020d1a5d0c3d7076d2e7e2e98654973b0f0c5ce467b845a19ea5cecb5f0e112e6e68986230d1e198426f8d749733186c31084e68edb0fe40f88d170d16186c3b6430f8786052c1878356972f19946e64b958c7e13641834b938d221a1a5c8c2fb06212e3e17d836d1e052e362d88025060d2e0e1bd897b06ad2d7e0aa8b5e8ecb1d9436f47758eea1ba25aec37d0702261a1b1c0f306c510d668b8434931b0fcc4c643f18c862e0a1a2c3f116b9082e1f1870d19e20d14105824701de0b125c5c37d07f92e2626a84d3060d02be16080ae970f03b46eb8ce7101d2e1618183b6970708b41884b8196f2154c6be4709878615940aa81f88dcf0f6c1fe44b987c612e2187c6e70e120c3a1a4c1930b020d2475b820e96bf349c189409981120eda00bc00f002e0262348c2ad0552011c727465f8d22342c32f440387a60c9c2014af795ee2d7a5bfc38f067513fe31584fe865b0f4c196868c96fb360c1974b7587a619442b6868c8da710bc0bb8d3486570cbc020832a8b571b4c5ba8aba8317062c0c38a5a8b4716ac2d1866696f713445bcc4231a692dd61738a8296e708ec1984b6f9dae1a642c385f78bee199a5b6c229044e0b1a5b5c5870d3d0cbe195832f048119a6268856b084613a20d7c669068d06a60d781a9004d2d8e393807705892d861f185c096bf0bd41778a648e4f0b2c16285f31bb11b562b58d52864f0c9c13940af815e39ca2b9c52d16ad11d62ba81ef1d7a1db430380ec886b15c420486190ed90ade18683d103de15cc6a182b7086a1b5423a432f8656175419744c585fa1312196c32d0ba21c9a5aec5890366087a538c2fd076509b61368a7118c12d6e2c58d0a864f0c9c769497b9a1e0ff20a6c5650299176e17b85da8ee71dcc4bd8a8296b315941df814d829a07e257bc2f715ee176a0d1c1a319a90c761d8831d05511db66eb80ed0b1617bc46943878eda2a0c1c38986965b1a8c75445af879e16bc154854b064a1a3257bc6a3079e36da2f4c3cf062e17a24bdc375070e25ea53dc3cf0c9e18843434a7184fe099c66645dd80d61772537c4451d4d17a614f83b68503086c038821c84fb365c13e42758bfe365c2f4869884c3098413a826b191d098662f826118b909b6140826d04d63192140cc9f0502317a536c06b037928fe16582c50be628460368dd8857b0fdc15e498d8cca1a7a24fc3cf093e0caa38ac4cb18ed0af6316862b0e2904ee1f781f1033e04ec1db82bd1b9d09661f9838b05fa067c09d83670bee0962469cd0b030523462fb8596916f19442db425d87f2162c12e482581e631b2405c1a5088a1442258c5470aa612c238bc22b0e2d202614483b6833b0674712480380d2026a36ec0e10db91ffe1fc80ef1c511ff60c28dcc8f7313446e1479987ca08423b5c1f305fe340a39bc10d0e6d096609d819f0ed609623c1c4231de5)) (q (ReplayFast.packedGroup 6 0x195c00984e30b62302c26645b18b0a205c00d8419082a161c286818519c233c43ab857d0b4f15842c744cd80361f0439e87c48827161440b80130826106442d84cd0fa10d8e1be8c3082f31aac088c3bf0e0500862d880128037008400d8c25002500960848eea80430d8c22e8840803700941b187890026006c0108179109216c43f38c0b0a8a3404422811110661d34079864518f105e61018012804b0d8c3e48585102e158460e89730fce15f4293858f10921d645d68c210dca19440a38c011065004e2d38013004a14c43ca402590d61eca009c1f70f5e00940098c21175a19440bc437b87760dec1fe477b87ea394a2d6c5891829169e2c288168b3f09fc66143638d4636e41b144018b16308a15dcca1198e0aec63d43638b3e16b4200877f0f7616b442988171876167c3bd87e90eae100467885ad0b3e1dfc2d386a3184603b42c387b70faa0d8c3ee440190a6205c61d859f0b5a1dec2b087e90eb21b945ff84010f0e1e141e281f9029a051c615878c8803214c40b8c3b0b3e16b43bd85610fd21d643728bff1dbe206c3518401109d1dee3ce87950ef63b943d545ad8b5a214c40b8c3b0f9a15843f487590dca2dc43ce8bff185e206a5b8c853102e1f342b085ad0fd21d6437283c503f2051c61047e990a6205c3f4858e8f9b16b42cf8b7108ba1f32611c6a31ad52dc661c8b710ada308a2d6cc371876214c2d68816986f30e42d38b71079a1a8c61b868a8f4f0f140a645ad88ba1e9a2cfc5ad0b3e15d461e84a38aea308c2518c38987b1894611434d869a0eda3ddc853102e158417a87ba90cb149c4324c3b86761a8c1c6884e8b63169c2cb858b0b61213e2d383ed0d3a213c34cc3ed0d3130e63518cbe986f15146b54c2798d6098c66948538b4e35b23d3c8530a521e9a200c3c7080130560848c1498471a8c768486b8b0e302a42acceb09911e3e79480008cd71a8c07f45fd817231c2231c61708c5169e2d3859f10d619ac2fe8c23186e161440b845d0b0e147442a466b984e21ac33584c308ee161440b851d184630dc2c3878e986f15c46854c2397f21a3c6c3486b8b0a169c33584c70b3e308c2c284c9102e1054012801b083230dc09487b31c56161c285850d0cca06da335c5a70b3e21ac2fe8cb7197e19ac3478cbc8fd3161440b85770af615f42bc87e8986f132404b84c69867042471547d98ac215743ec4c319ae60ff25e5cbcb0eb12d6e05e8c7489c7161c20a8419034e138a2d8ccf90b6125ce0f88b5a8f5f14c429387ae909f161c4b947d18ac2157c3e8482f87da0eda3d9c5310a3a1eca40bc82f109e0bcc40b482f9d8220bc16e8816985f1a8c6c244758826106423a4401871210022d8c5a70b62199c616c3f91dcd30ae20984190ca215b4278434985f60dbc32c83488b571a8c2d54c278b4e167c611c4150826308a612c5a70b3e10542098c24915f16244574c25812e308e2ff847c9843104c20c8c1f8ada13aa605c1ef0aea342a130c261181530762c2884f0ada149c4244c1b8a8a1a6a431c3eb1cf9117660d845708ba104c4318cae9837117420a841319591176228845d082a218c6594c0f8b7a303a014c299005130661fa8ee6982f161c2ac44a38946348a5d6c41308322eb25e0c57d07c62f0260ac3f50439218e22785a70b3e17f23f4c41508321fa44318531115e1eaa445c3c7080921ae209841508f2169c2cf85fe90cb147443546cf8b7a1b3a2cdc59b1e65076e03681da9057045c6c98e11049d13ee328888a89ef13dc64384fb196913de27c84f719111fce43287f301f620aa408c2670246016472e402b866e13d4015478f90220bd43c74b05960a2c7c1b78b088dff179412f805f0dfe00a2607c2991b1d2efe1f78bbe8ebf03cc5dc470386e61b9a37cc0310b761082367c29904e21be2279c3cf1a061d7a035c06b007e13ca060c05f01821b3c3814b67805e2d9a606c5e51b55302e6488c9b04c631825b5c5530a9213a244ac56b09d122361e686868d4b0f34352488b85fa0e2c751477d87ea162c715821b03321cda32fc561112a222c2b08c0d1126157444c8651111e0df41dd864d0c8e2dac1fc858b03e21df43bf855b181e1b9c1fe889107ba223427f80ed0d3e302c33f865e981f158444b8b6b07f2162c2ae88990a6a14dc38e8d2f0a3a14c444d887109a235a460788ae96d7158460688930aba22643be877f11120f7c44b8c15182e191c328864d111e0eec1be83fd0e3a33c46bb851d111a226c1fb84ff16d5305e2b088951117344c4458c0d05da224a60ac561112e30344498c1507ae304a60ac561181a224c2ae8899112a156c6048c151a26304a60ac561181a224c44483df0aba22643be877f112a191c328888f07760df41fe871d19e235dc28e888d113613fc2c386611dae16d433e8406981b15842ae88990efa1dfc44a855b079a30243518ed10d12191c606825a98270bb44454c0f81de10e425e4c0b8762225460883a50ab6157444c8c090efa1dfc607863d181616d2608c6191cbd302e3308c0a981f359c606c5871817147444d4c098c3e19343464c0787762e2a602c0fb1d39300e3518d7a98030f0c0fc48b782de22da266c56f1db110fe017843e880f0a3426643c98792101a5ffc3c31df12ff61da80010c2a0ea415640a780ce029a132c57504c92db601d8e6a823b) (q (ReplayFast.packedGroup 6 0x11646334035805600d42288cb0806b32f403285c90056113c033825f06b239a46628c7304621bdc08b85131b16331a015c0650bca019c12f822d00be319c65e803508ee00ac65883591cd233141558c73024a08c446186f7022e0b8c126402b80ca017c6338cbd08ee00d421c825f0f9a00ac1588ca880bf01942f28067005e32f402f8c7308de048c40885bd08920acc6628e33198d017e017806504be39a465885c300be1af437b872903ce363c1a58c7b052212443ca405f8bca019c08b824d00be0acc63d8127015204546a080711ba101960338cc10b7201a404d8c6708de019465e409b998201a4319825f17e62fdc65e80a7089a1bdc37d8635022e364c3968cc5057235fc60683590afe32c42198493005901a666085e504be113c22d845318ce32f46588035014e010c04d844d00d21bdc63d811700bd029e660845700cb31cc2dc85e500ce097c5f98bf700ca319c0178083022e063c03a8c7b0566049c054811300e2322441580a70109020e01785b90d7a1bdc04182ef1b1d01962dc825f00ca1bdc3948635198a332c1ac8cb1007600b41198645018319f46644065822e395415c8c7a806b179412f812b025231cc63d8297006a017c06086ff0e0212446588d4d04de1d4c660402b8056390463f402b8bca019c03287010e66093c0158c0c8f9b097c28884f715091126224875d9b461d723cac795024e3bdc07444478016111a24ec1ef0b0e134424e83ae8f930f645da450788be141a3e0c00f001606f20e3c135067a071c0cb41f383e61abc5fe430587de0e9418183050d5e1f02128c3ef050a0b1412883d70f921abc0f98b848f930f5c1f7828517fa1ede6ac87c08f5f161c3d7479987761e623d7c1a7172d1d7602c87ae8d8316243e444fb87a613ea30ec57118110eb61d6875c89bf187426f446d88da387a053c25f014d18ee1d586c0845708ac31d47858f0a03fa3ccc36d17451e3e1fb8b6e865f0eac197476d87762e3a237c03508dd1d8e1eb876c8dbb161c6b387d50f891aee2c387c50d3517362c385b3879a0fb42d4c6a30f9a308a2d0ce6f0555155e0b486dc85cb0bb449a429b8f6e1d5a114c3d70c463a7a008c011045208ac1eb82e50c2a000414d83b68023004440e82f30fed12a62c187d8854b159c5f6429b90360a6440082e107ee1fea14cc3cd07da1a8c5fc8d1684d30db417d8312840315f435d8018836f0f0c07e414d877e159c0fc412585360a646374119877e0532075c57d01c71584011c14f07f9007e2ba8200803315f43cc401187da089c0088229003208ac00f83cd100e0edc000811901c6185407582a50b422dd441985a907fe04941c482c500460e3c04e40238032046409280010c2a155c2a8855503e2089c01184c30952025c23481b70a1a2ef413487f30ff116a611382251e22203429388128b43201c008801f003208a411583cd076e0464075854b0002185434680e30aae16a42d085b30caa1e3c3b184c30b991e3e114822b079a1e3c1db48338b5216842ff481b8b52168411382250bfe3642071c0110032007c0f780e30231205e1e18b82900f07bc1ec8d168fe3139c6af47ed8cc21a5a3f4c7371c551f9e3288cf48fc70b2c3bf82c48d4b0fac35247dd83260dbc32c83e319f91f66403820e8fab0a34608421787ea042410b47d199e635da3e6c1830d351f2626c81ab0a1d1f16330865d0329075e14281d68f830a1469b81d7858a34540eb82a68ef313b43bc84e88f7733c467046978b0e1a5a3dbccf11aed0a8e6028d76829b25ec0a6429f853e0a8c1db47b3812a023c01347af84ce144a022c0a9008a004a3d5c45f1cd9087610e83a30409060e2f7868b0c0e060a0f3c05503cd1e7630385f10329013e256804f19251e560938dba8ccf2eec33340498092129c21b85d30d19004e0098cf68f1b004c5df477d80261df2338c0130ce11e260098bd88e2f004c38b473580261cd20b8c01302e11e1e0098b988f0b004c5cd41a9802606a20cec013033913fe00984fe856f004c15b473780261cda15ec01305791b3600986cc8ebb004c3ae44e78026139a08ec01302391dfe0098f3a84cb004c132425b8026096a3a8c0131de91d360098d388e57004c77746f1802634ea357c0131d71178600986ae8b6b004c6d845b180263692294c0131ae9146e00987508307004c0c14195802616d2013c013004d04e602b81c5026a065409c44e380de388a266c04b1bf910863958e7e83ab107c2f08420827300bc02b808480cb04e40ea803f00c911d60228b6c88bb1aac1b686e6889301645b3441994ea0dcc53b4415877e15845f281fa81a7004c06380d28827004c0678d1084ff129c5cf868c84d309a413f8a8d0a3e2a2a13fc5290a362a3a134c943128e145c4a241d78026174479d4021801e112200dc01b18ca099c64f401b84fe09a462f40138b0a205c00980210036105420c84130a3a149c3f887ed09c6161c3f1850d06e615b46108d0b03ae2f7a209c585102e004c2098865099a11740b48474899b161440b841310ca15f400d85611842051c7708ce288bb161440b851d0fb9104e2c288170afa004c00d84150832138c2c3850d030a3384678871d0eae1334435845d0b1e104c45b87d888bb11742c28817003620ec0888bdc899b161440b801b083210542c3850d030a3384378870f0a16) (ReplayFast.packedGroup 6 0xcfe3cb851f0fdd0ce629387ea866b149c42342058a3a149c434417382ce1b0c7658117034a022c0ee41618b1213440b08173043a119c0348027088a081210ec58909a215bc0f78219043a382403443298a4e1eb2026c04d0e4a1d243e44323894e1f22182c4a910cd0aee2c2836b06e60df41c2883f106e29c43da42b986fa0e143cf42b7893a37ea15ac069175501162c4886307d6348c769804504350ace2ba84d10ca205d427642b18b0e063a14cc57b09790a5e2c2829710da158c42e42978aba157c42c4293820a0404013427987760ef43df825f0f7909c62b6818284df162c0c7405387b215d4024801f009a014c21b85cf0f9109ae57b879084cf37446918ed3008a38aa128c3e504a10996244804a84c704443d0425f8ca2344a118c3df0461096e28685f5066908c60798230832f1b640cb425181f608c2127c61b024909362148ef2848b06cc3328baa84670bf41c583b28463103420785831a8e0842113c1eb0822103c2a186f5041d089604b81dc8447025c0f042058b123a9a0f9c5f509c501f603e821e83cf14c44c041db881e104436441d586e60ddc1b7896c83a7056408b418f87da0f342b8818e839b0f5410241c58756346a0d4c3f71a4106767528ed50b363af2008c01104a1065600881f2831f00442d44183802216ca0c0c0110b9905c600886ba826f004436e404580220112095c0110fe104a600887b2824f00443ce412580221f12091c0110305048600887e8822f004420940d38022034a009c0110025044e008878c81f300443be40c180221e22054c0110e69029e0088170814700443c3409b80221e12042c0110351020e008819c8103004427f407f80220ada03ec0110e6d01d600884e680e70044469406f80220992035c01104b501a6008875080cf00443a6406580221caa030c0110de1017e00886ae80b700442f0405980221da202bc0110a510156008851a809700440ca40278022009a023c35f0d11004640d801105322002008c2ed002100ee1e880d680730f3c5dd403587ea2e82018ca83141e2f0453c402f8cf2196a016c13500ba1aa2015c05d014a1ac2014c0291982332c3378cc90cfa017a014c029005a319a014c0351962117c0148ca1006a32c4018802b18fe00bc73c8c96805f01642e18263084100ae0178ca900523284732802b192d00c60148ca104ce331c0178ca90052328402c8039192e399463f875d1c2900be0148ca1006a32c4018803b005e1c14362844a807700e464b80351962113c22a8cb50bd63592017c029194200d46588031005e00ec397402f805e32d40238c8900f21bf465e4047805e32d40148ca1006a32c40188cbd1cb601fc63d402f8052328401a8cb1006200bc39c803b8d8e112a017c029194209ac6d68339066e0d041598755191200e464b8c0d1afe13d40178cc51c660aec2cb8e0a805f016401a8cb10062088c2dd86f9083e00bc35f844a805f15fc6448225006a32c42058bf317ee10741a88c7f005e012c35680a301f2004c63d403980520192017c4cf026e0602014c03b192e00e465e802d18ce00d4658802918fe04841388c7b1cb632d422a807d005d00ee01c802d18ce2fd4091812118e631ec0238e58807300ec0168c67006a32c40148c7f0072015c63d805500b61cbc363845f0101016e016806118cd015e65e803b005a319c01a8cb1005231fc01c8e5b196a115402d80810d7e1d2c191802e807700b4633802918fe073c0e28ca91bb63222016cb69197900a665e802d0bda00d4658803b18ce00a42358cb509ee016c6ed8ca904f6141c6ad8cc8805300ec6338035196200b427a8245196a11542f68d1f198a089c5fa84f71bb601dc65484cd005209ec0e98c9718f63c9c033403b805a13d423b829300d613da016c02d1cca325c65e803b18ce11dc0ed403b806a32c401d8ddb1912015c030872f0d8e117c0e682710109018601a8cb11bc20ca4664402d805a180a014cca904f601842f68d1f198a00d465884550062079c35f86bd1a9a364c0148ddd192e3a0c663402d805a32d42358cbc805b01a4633805b089e32a401a8cb117ea09ec01680730dd613346638c970bbe170c220846f0e6632f4639874b1a9a049c23a402d98f601a4633805b089e32a401a8cb1005a10f439987390e961b1c194843f199239bc64b402d83a6016c01a8cb100622fcc5fb84b5096e048413d87ab0a0e1afc35e8cc90e9635346c98e6f1852325c2c986cf005a0cfc26e81d480d301a4037806a80d301b46ae85ed14220fbc726836700d201be23b8cbc80d300fc113806d0bda284418180271aba2fd47228c97006a32c47008103060a018421c84510a222a1458a822f157d019e0228c7280cb00ac6504035806a330402f8035198219bc0608cca80c3351465a405f8c6a331201accbd08e2180a017cde1199100ae0158cb5005e319c0378cbd08da331c37e8633198100be0308cc100be32c4017802b196a00d463d8e5b1979018602f8cb1005632d431a80610c6633141598473198d017e02c802b196a097c02f8cc100ca144c15c8cc718f63a142328cbc80cb00bc38081171a9a020c2268c0f089e31cc2528cc480bf00ac13c8cb4806b0ad412f8035181e33140308cc100be32f2030c05904be118403a81170105017e0158061196900d637d86c508be079a015c02b006a))))) (q (q (q (ReplayFast.packedGroup 6 0x15f40718014804706c40e3806b0afa00542b081e90822103c014866d07fa1c7438f86d70dca07e401481b1038e060c27a806b0afa00542b0802f0045071e03586a3066900be0028595067a071c370802e836301ac2be80150ac207a45fd81db1785069e194806a830701ac102818300d614c428e87b0830701ac2be80150ac2060c0d3884b077e0f7c011837306fa20f427d8834834f1474035418380d61474035857d002a15840f48411081e1a8c4308bfb1d36150c41386f51aed05d6773832880f715b402b868480d7161403d886d00d6146443741738ada1a2434283a50c3e186403a812b1b6602020acc3cd078101ee2c2856d00d621bc433857f00f621341e681830d46162c6c287f5106e056441f83a10a461ed20acc411081a19640c985010fb903961df81930b021f62035c58500d61a8c03d884c81bb135c320407b8b0a0bcc40a406b8b0a01ac2c3869b07da21341fb82e1105901ce34e8805074601cc2ac86090d1501ae2c28665107e195c0ac818500d620dc2c3807b10da09c4426873d0e1e1c84088801480d7056428285870b0a0f4c03580e510da15b45ba82b91e0a037409287f50c1207c42ac406b8b0a0f4c32e86610b0e00541df83c5109a207c0c083ed0d46152c53d806b0ce20c7434340e581ca05640c285850cca20fc2c3801502e6308c42682bb07b605d43fa81a102321ed20bac3db0b0a0c120b9c74502b21614206840f0c4e219c29684bb0f6a160c0b940e58b0a0f4c0ac81850cca20fc32b86ab0e2603940ba8695057218ac307854b105a0edc1f082f9069e092440a41758b0a199441f8587002a308c088884c82e706843fa40e58e261aac2c283d302b214240c28665107e198432b812500ca05cc343868f0d46213415d8d9501ca0bb441682470352207a0b9c40b081a173c2e28cdd0cde336a0acc5850cca20fc33080150816103c0ac886d0aca05cc3478175024a01ec41b83d314f6019415c881f0d0e15c41e2861510ba02f424c860b0e7d01ee00a856507860bec322836f02aa1c2c03d41758d1e00542c2886d107e05d441b818785f60dbc0c541758b0a18ac416860f0c0e1a541e982b90d0e152c1db831d05ae207a0b9c0150b0a056443685650cca20fc2c38c23109a0efc15d83db02e615242b8885d02222fb40e8871f016a207c372870903f220dc0a381750512186c309417587ae198409280650c4208dc33941738b0a161c611884d057605644368665107e198432b8173024a0f6c00a858502221c7c3728709106e030430f862102e905ce1ed8585002a044438f86e50e1220dc1e981730c861a3430d861902eb207c0e8885c82e7161439086b70cee17ec40a41598b0a199441f858704e221341ed82bb0ada134433080151ba21fd406e82b90d1e0ea41eb8eff103e015c09281d10d0a187c42e40dd8b0a161c32b8665107e09c442682bb002a0efc789871d19e20f6c2b688670b0635dc6bc8211105a1ed407783f70fce3aec41b881f0f320744123885d059e04dc1d3861c80f70054205841102aa1392026c14b0702342200ac585009a0054436851910de1f7c2ba8181109a14b43da8173106e0eec3228c2d0fea0f7c15d840b0822348c769814702b205d41fe871f0e0e1d1c134831309ca20fc17c829707e6069c1b480dd00f614420bac585009a0054436852d0f6a1f7c76981591dee348c28c886f0aea05cc1ec852b10ae07bc205840d0cba09fc65684450a0602b401340158b0a01343ef801510de148c10f40158b0a01343ef8203009a16142c387df03de15bc268855903621fd400a86650a9e219c0c2858302ea21341ef82bb0fb20eec159883682eb161402687df0ade060200ac585009a1f7c2b78181009a16143ef8ed30b0a01343da81b10fea20fc1bb81870a66215c2c387df03de15bc2688559081610340ba8393002a01842228ca2802b161c00a848d1a7e37346458427024906c602685850f6a14cc42b85870fbe07bc2b784d10ab209ac0d8800d01620872135c5871b01087e10187b482e7161402687df02e609aa0dcc4c31701035e2c48069043d013602681b90aba1f5c2af87cf0ab6035c297851d0f961f6c3c188b70cd2051c3df864306461f1c13c837d0f5e1f0c3738d0d04d10c8e02681b90a3a1f6c2ad8180837301340dc87d282db13442118b7908f605b40ae8445004e034c2458d7c846309c410241b981ae013467487610d56149c28e87d70fb615b43d781810fce1f0c3e387bf02c30eec38140d7809a14c43c9406f849a17fa026c161009a08141948c2d067201bc293885e80df15d40c081611a463b4c194833502b2149c29788510462111408b878a809b08141ec8585081610340378341009a035c2658cd8809b0f6402681b90646007a1a0c40b081a0d2a037c40d08160d04037834b80a632b21a0c58709b214340cd832880df161c194835106821434288855300dd0d060d2834a80df07bc2c385750ab2135c205840d0cc201bc1a08359094232b21acc01f02ce195430f85d309610d46047834b81ba348a1a0cdf708fd037606580dd004d0ae63478122849b171c2e287c882c3080c0b041b18ade06c4034806104990586298830d0ade07bc3cf8ed31a4614bc28e87a50f6213442c3818102c215643d18797015a0ae41dd857d07be01843ec8445030a3a9a194c5310651) (ReplayFast.packedGroup 6 0x5a43d7833f040e03241398dcd0a1a07cc22281e1059e0e4206dc57d0af622a2047c8cf1aee23ba002c1cd1db6001202cc289055900160e685870b1a00140af819b0cba19840928227049a1f2402c85d510aa15d40f780e10902007404780db0555066e0cd85871016143c26c834a800b001416d4087850a021a070c0e10c4612b21d0c8e311ae228c1b4c3df180d07362c683a103de161c268856f0ab233ac186836903990e86002833486e315ec25f410f8afa2eda024c5110b2e3a146e740058b0e043c0cd804909a207241598557075e05a43d7850d067e11a4002404986e2057c08785750b0e07bc69180e1003a036c024880b070101260f7857502be0324070848f0b1a13241ea8049024a140c126847907030bdc5c6419b834a066c1a543778d3e2e842f98d9886e33b6c087c5750b0e07bc08784d1056615646758d230b0e16341b4c4c9082e263413fc1d507263292087c5750b0e07bc087815f19d600740bf415f8c3639c43e4410f8b1a099c0af8ceb0992045463b827f01e6043a0afced302be3bdc69181ef050a0fdc681831f0f9218841acc2bd02390d3e30680b1091d07561ac81d5069d0d9e674858f0afa149c529401984f215f42c7875719e200642938aea86c710ac028435f95ba0dbc569435983aa0d621aec57d149d0d661c2837d12d50d463758328869f25d41c08b028697036c69143478a4e239a19fc33f075d0b3e1ea81670d860b3a1a0c52711e10cfe75a87b8867b149c45543399772227219ac5270a622212194c2fd06d10c8e191802680fb0fd403e4327885a2252191c5b51b950c4e221804a803b007426c8cee860b1d843558c0684e7069413942cf840e036e06480da8577149c5a0429787760d8c2c7427f8a62149c4cb427d86062e8213cc527148d09ce0cd802681433aac102408984d6081405082730aea3b4476983cd0742022469581ef1d2602ac41740a184d608141e680a1064e0e541f3840484d71a8c1024269977a15cc4d0418b873a062a090c1210589098e16b8ab884a3149c56540db81b6009a125c617092d08161028014846315842af89fa844f188430d804a843f18a425f421d8ec20eec22e420585ee0bd454041ff86ba18f42fb41db878607ea0e8c3731b29071e67486ed16c10596130826d0b9609f2016c58302c9000e001802c8057000c0154009800600220d8c0030d51069e21484ee832f1dac68281bc830715ec50041798af626620bac6750ccd05961b88604823f105408f8bb8827f0fe40f883cd08021a8c12580af1be6375a039c58300ab18a407d8d770de612fa00ac055115a0054479813f0ad201ca093c5410a7e1b7c33d8310802b005402a88ad0d4a049a09fc015024f24142bd8900802b01544568015120a15a435288f300e71a843b18164802b00540394121827e048200ac01500aa22b4035c6a303fd005602a88ad00d61a8c47982e111aa14c400a8886824301dc0de406b9136015445681f100d603fc47e83f901da1d8c6eb856d120608fc3ac86e50e12238453d82bd0bde203c27982fd0b4501ae0ba8055115a09bc465812711350156035805500e701cc479405582421a8c0c1812100aa241433588fd047e05e43ab41839d5223520bcccf11aee2402090c17500aa1a8c2f184a3024205d6479816585da232a090c89b1196015435189050afa038c47e81210d4601544828d850a4e240a093c8fd01d22d6a090c8cb079a23842048ec7175222e2071cbcb047d01ae2c18900802b03e4035858b19f223a471580151ba101ce17988b880d73bdc32f80e2802b066400a890100e62354090806b0e461c6c67480e38b0a2412039c01505b222e2035c1111dee226a00ac109002a0b8457c40158b0a01c40cc8293021200546748b0105b22a3a00ac7610d56044438183b9002a045c0b2401585c2275a003c56b01a610bc2554003881e103400a806b0a3a001c430800301de1d02001ce2b0005001e0018073048a01ac29883f9000e00542b0840d081e038c2bd87410b1e03bc3b08d690d56098c3d140e380d614c400183f91dce1ea2039c06b00060fe40ba402f824a0ad2001c003000e1f9417987e0804705e43b040078006001c03583390a3a15b40c087ee800f001c035858b048608c2003c1a70ada000c03582710302162c19f40038306008c268856d0006161c0178f05000e1a2432380e30d2e1fb403940e38246049c28540078b0e001a017c58709a215b4342868b0c9a001e1d183a902e23bfc34e4003805e060c01180e300d614c4035857d002a1584001858e800b0e440f0400387be008c26d818309ea00540358561000e001400187570eb21d8467886e50d5633840fc8b8b0e06065c0ab402f8306008c071856d00d614c40c087a3005e1ebc41c82fb06de060c011856d03021ebc41c83e30b0e1344035857d002a15842c78bc10eae1d640c28cf10e1a1b946e6821103f2195c349868f0cba19840778147068e210c276824704a2193441083ad059d038e0358015077e0f0c29886a3005f15b43d187e71061008e00a81b1005e008c1df81c6805f06c41ef81c6804706c40e3818300d615f400a8561081a008c3ec8227178e2f9c284866d0051008e0d881c700d615f400a856103d2102c208840d081e0614011802f06d6069c0ef81e3028e07e437186d717c607cc5f3402f80d6)) (q (ReplayFast.packedGroup 6 0x5f66a781cb055105a615382a9015a1a042ac4005800a03fc0b4417187da05c20b4c00502d103f640782cc81eb161c347851481e31a0430d8cee81c3134460f40599bd2016206dc6230b42344a031c58713190016351800480b3016431740198aaa0062014c2ad0ba20a9a00ccb95076d001600280ff02d20016002801900c6036c0c54005805200141a040c98b12068403e4005803200a4031800501b627e45d7823318320aec1b38279066e1d64079810f0dca0e6c1f180fd1641006603180c9012a00a400c834081bf0a6c67440c980520064298887c8033018c06f8019012b15b43f3401981be30b403180191a26193c04780c90d86202c08a8094819330b4014858d022a032438a401981be30b4014800513f2006206fc06301be1944689818a81bf00a45d740c9819203c452240c981e603d451240298052018c06d858d00c600a42648be9019203362c3861b0c420af40928d668193018c014858d099232e40648631197503261e783f7050a2fa433a8081046e0a146764029819a00a417b806301fe30b436186231a262dd4327808f022a0b6c4058095819208d406f8425012a2f12066c02905ee018c3118b75066900a60b4858d00521974330868f044e132465d8631197100a60be80630b1a08cc616818b000a0bdc32f802909920cf41a380e1030a0334288417d82fa018c0c5c4d10ca22dd42b685870c36188427484ed024a1ddc28580dd062505f617b833482d316342f1408f8d1e023a0a7c653064d01e6268850b00f237320a5c0691ba1036e689864f0c920732058c5710181027e29389fe811f137c0924063800a05f404f865f00c6236444988ef0786149c47884d119d21d5c3ac8cf11a5e1b9438c8c0103f6051c05a8b7b11da12141eb856d09da3bcc20d8429092a185405888a5011e0a1472782ae816315b41eb829880c7027c031814b0776036c0a780b10eb21d8437286ab17fe05841d0837d1e261ebc43940b1813e001432f8ce90161053e06d814b0162027c002888907be301c391871b0419036e06d814e82bf15ec24284bc829f052c0588063013e001410687610d5605841228890829702c4002809f0cbe223c1df814b114233a43ab87590ec233c437286ab19c2338c7898185028e0dac1c281de8297027c002888f01b7018c26881f10b1215b42ac848307ae02c40028e2b035603bc45784390e8102c6002809f0cbe23741dd8dd50162036c454814f1e2502c604f800500c602c4268853111063714122809b11ca23e41ed81c9024f35cc11f40b1813e001432f806309a205f446e88971baa07c42c4856d0ab20f5c1dd8e2b048a06ac05888e5115e37141ed81c905f617d4222865d17da1c7438f8067044e02d4383812709d9018e04f800503160784031814b0eb21d8437286ab0e12057a0a5c005013e08340b44063800a027c0b4857b031607842c48063034208343ab87590ec234bc37286ab0e12052c71580ef0335083632f8ce883c3149c44c418b813e149c46f4169912e23fc46e87090dca1c7c6ea818b180d027e0be800505ee08340b481e1067e027c2b08ce90eae1d6467886e5036e30045ff814716f6290c4bf8b610f5e2c8204fc57b135a03cc18884d10a6e157c4f785870136373428581850872027a19fca4513e215f42b08ee1036e300459c814716f507860be816909a2083417b81f10b12078419f856119d21d6437281b718022ffc0a38b7b12fe22bc21c856d0ab2120c3ff8740867f07c400282f702d2078426885890ada156424183d70af606ac14c8dc50d72026c3ad823f13dd078617b8531185a26020b4c20d05ee00140b482bb0af60cdc2b08ce90eae1d646788d2f0dca1c2413f80f316c22f540f08b24866f15ec4f989ad0aba03cc188cce9021e2f543ab83e3030a161c697819b13cd05a610682f70b120aec2bd83370ac20f0c67487570eb234bc37287070e122ffc0b481fb130602d40d08d130c46190c71580ef03362c9417d836f062208b41554337800a0bdc191c52713e5083617b8005161a27742bd85610b1e1d5c6788d2f06460f5c2b6820d09a22c340f885890ab2120c14cc4d11c5606ac077829886470bdc167c527161d083651880f316c2083458181e1830a078214cc299087222ba0f0c587033507360408136833719944c6819b0a21049e3218126835738ac2c484d103e21564058824507f2374430081ab0ef239ec043419b8c4e10e4260417d82fa066c002817d0cbe07342be83df0b1e1d843558c0703c1077e0ef8878839b05f40e6852f114d07360be81cd05b60936268824c839b163426581cc83c314bc46d417d8702001417b81e10afa0b3c2b0858f0eae1d6467886e502fa0d5c2978b3112fa2d843d78b1e82fb0bdc0be42cf8a5e27b20f0c2f703c22eca08fc561023d09fe5238a310e1226b2139c5610aba27ca078c0f115d1096e287850b034a3872126c1f31c55081e59989ed0e122c220f9c1a10b12096c6e241e18b1a132c61681cd9dda09fa01ac285006907266038111111d066e29788ea82fb14bc584406382fa018c776839303aa31f20b4c1b71802055459d415f91e2237c1b488aa829723c444c811111cd03862be858f17821d5c3dd88e2819b0cdc1a18d311939032619180cd004d018e0318899110a052c46f400587aa161c0e6800509a215bc0e48557075e) (q (ReplayFast.packedGroup 6 0xc7c2c8434f8a3e02821a6c2ef15690c7e20d84f085970ba453f42bf9b0a00745de429b942e0ba45074271953e06761748a7681570f2c1f681ef0d463af47698d231d360cec0ce8de901561a641db83531d1908762c583f90502374471581f1079a100419d80af0699085e6a5859683bf0e5c64241b1858a01dc70d8ba0835734140ca81070021063616e88b482ff1a8c1e4417185160faa08bc8c10442224a04cc10916c6085a00ec01d074e14c44bf8099000a2204175894e813302641fb8587003a0e9c298897f022e156c29a85390a7615842ae89171322099c1ec81ef056624ac4b783df07760df460383430e3a0614678870d042203bc6e686570cca0ae44bb82fb0c761d9208bc531003a0e9c4bf8099022e245c0f785ad125615f45dc858f01de1d8435582ed129e06c41f08ebb12ee0af40b0896e822f14c400e83a712fe045c0a8c2ed129d045e298801d01320e9c4bf83af131e25dc0118ce881cf15ec1ae404587b60f7c51d40378e2233a200ec0370a6200740738045022e15ec11f87570ec234bc35581df05d60a6c43d411785d6220a022c0e7006e163426480050a6200742af81170af608fc3ac871902a2011443e861709c105462bd823f0eb21b9411080e910e202ec638411781ce00dc2c684c9000a14c400e8883130202ec022834e81cf00dc2c684c9000a14c400e887701ce01ac08b40e790ee03a42fe890a806f00742c48c1501310076298801d006e24a4073800510e60bac49040e78a62007401b89290132039c0a4c2ed1241039e49480cd075e24b44928927015b15ec10e823e806f00742988037000a0e4c4394037803a14c40a489210746241c231892c803b14c400e800501320fdc2be855f0b1e1d6438c8037080a3bdc7698d2303de0f642ba80e7016a2f3414580ad076e305c268817f063e1f2430a8ef102a20bb44c0415190ee045e17b894c806f0e8400ec53102a2046c04c817104e2103c00e82710aea07dc2af857d0b1e1d6438c875719e210345dc8ce101de017408b862b0c5a030430a82ed0f36254401b818d1295045e2ba83f70b0e359c165866107620a341cb8065065900762ba83d903de0fdc2c3866500c62eec315828b057e007419481b5022e06aa207c1510abe15f42c787610d5610341ef82ed180e2522206c94d08170ba449d42718afa09c4071894d05e624d2138c90b05da244a0b8c55f0a6215f42c787610d56054404c83f70b0e0a141e880cd07ae0ebc00c8ea502e218ac316868f04e2102c489891102c2243a205c1d50ede25d44b68187130509c62b680570ef237320b8c5871ace3aec0d486610d4d054604c85870afa157c0a4858f0eb61a8c6018c23074609c43b386270c5605c40a8820d0c2a18dc2fd890901c624d20a8c15101c6149c48d41519216252c4a4818712a5052604c86a307a100ae0a88149005510163ac86e5080a088443882eb1225101643b890b023e25321c9c3a30d4603a41c943eb87de36a20d8c3d5050a035401440bf8206041c01340378abe03dc7788591006e06c405f43e785e6297a1f0c3ef03de0f5414280d50f6d0f461fb85871dae1a6c32e862d050a0f5c066822717250f061798a0887730bb44e143b3938a0d6617489b8819b0f5c1fb82850ed603342a5800117fa18540688ced0d1a047411b8649010103361fb8285019a392467680d1046e0d621d7c3ef050a018c31683d70022041c0ca80871ab20c0c11c43a79d8202621cac3ed0b0e0f34351833b184636e434d8e17015e0e546c4888c874b0e5419d43a38aea06021d0c58d099230e2125c53d04950e4e63a80bb17ad0e162bd8371847e18a43ab8d2f06e10e06329817716e50d9e298852f12bd0d3e0748c708473017c11382ad05560a242da823900950d2e2be80e2868f15ec11f40fd8a6214bc293898a813302642c386a307da1a6c32e81810a9635ac2f78271079a03f46f4859d0c1e223432a83b706320cea072c3e301c901361e1804c81430014050434387be1f6219fc111120d0c961108ab4831715842af89d281330264192818a813314c404c42af85e629a204cc099055e0cde179893681330abc04c855f177203ec16c894081330abc04c8325066b0bcc505432585c20aba189c2870512123a05fc6cb017d002636d8008855f0abc188c53112b90abe04c8531055d0b6e2bd857d14890b3616e8a0e855f25fc4c089290533157c06f414b97de279a04cc14b01320b8429889628297052c04c82e1031714c44b0414b8abe15ec2c787571a5e077c3b086ab0eb21b94133809902960a640c589cd13820a6e1de8702831708840888a928297157c2bd858f0eae34bc0ef87610d561d6437282670132052c14c818b03aa0a6c1df83570dce2b4214dc9cd02c2272a0c5c55f0af6163c3ab8d2f03be1d8435587590dca062c14d82f3136d0a6e0888b5915bd0a66170809882970b84486811112b5031606880c50295077e2c4898d068a189c0ef40998a620262106c3d30c9e1a1a0e5c2dd14f902664ae8099000a21f416a894c81333bb404c81ca83bf03bc1b841cb8b0e07c40768dd71c5637441a785050ab215b45d740998b0e07c41fc8e2b1ba204040348baf0a5e13442b6897d0ab210a42478ef316d6184433f8098839307240028b768393001417b82e305de2a520d5c0a7003d066e2f483250d0d) (ReplayFast.packedGroup 6 0x1ec2b8833b071a2abc1a48181159d01ee0358a1f083e2b12035c06b007a01ec1f4841d0386003406e8b4b0a322d2445b8521166d01ee035803d16fe0132035c375007a01ac76081c3083a00345898ed513ee01ec5938349030e2d2c5a480ab89a20a0c2c38137039a1974323825a80f710740e1800d1daa27dc5898a83045e02ac5a4841d150617ec0e1800d0f5e01ec5a28b4b02b21a0c33f8173166e180c21d8c951966111c11e4173898612ca0acc5711d86187464a85ff0c0617ac04b84c3084611ea055c64502aa1c246938314813308bc1bf85fb090d01ae02683cd01561a8c1f6835303be095c5d384090bf608bc64a861f04e9013620e8098807b1074026803d1576255c3518d850a5a2b3201ec173074200f449989b30472161c0c7832c807b01340b986a31b0a0e84035803d0b0e063c2208159080a14b45a941df84260af20acc52d169d00f6026815902e601ac3518d85074200f474d8237075e09f2035c6a31b0a01ac4cf85710302100a0b9c04d083a261c16b8aef02e62cfc06e8523169505ce20e817303be27da0b9c41d130e148c5a582b30a5a2d220acc04d0e620c9a026c41d02e615c41b28abb143e255c5538d2d031e05644e485770c860b74557804d1af10b762b88181159e1a8c53282dd153a01ec28c8acc809b1bbc383804c86cb05cc20e836508910dd61748a1486cb15c40c083e105d2148c5474327883a11220b9c41d00d605cc55d8ac5143e2a9c05589c91a7a159c1ab86e319e235e45578c030a462b3a0b9c32702e50cb62128a50864f0c9c1748a86864f10141748a8883bf10145a24173888210741d0844880f701ec0b986190c3e191c040812a816315c45e880b10c9e18b40894189831206ec3b981de857b0b5c57a412387a6048c345877f06c9019617e832d07a60fdc327806485730e44111407b880e05cc03d864d0c5a04aa12dc66904b5037615c86190c3e0734092864901b90ae62b88bd1080e02c4327862d026d0a0e326832680cb1924141808106ca1f541298064855316042c18b54850715c415c87d500e9095e16b8a72846f095c25c823684fb0b5c57f425785ae2c02124c6190c3e01d211cc52314b508de16b8ae284271084213402d87be2c640168b0682d30824580816916a907f615c869a83a3159c40b41698fa2104208ec7070d660a0c13e40f1875603961d883010fc500f65028519140d00360068b3f00d600f452880e5004a05a2072c2ed158900f60068b3f007a3a944fe81d1165203c4072811d16a20f4457a40f183a22ca475289fd077e0dcc38180e50e3a2d44386858701e203345a68b170b06061c17d8343169e103c3fe40f183a22ca475289fd077e1c0c38e8cf101e22bd20e8c19502d30b8457a411d877e074438e8cf101e335dc5a6403d801a2b141768b3e804b0a14012400d8472112c2288b271d4a27dc1eb800d15060dd401e82851a2a02d406880c116261a4417d868d03fa2e92060c3d7050a0aa468a83f70ed608dc08e862d0c560af42a580c0807b0b74577400d88a218543108a83007a00341c882dd15de0a141fb876b057a1764068811c801b1854541803d164e0dd42fd862107ae09241428c3307ee021c52582131696161c1e880cd003203c40068eaf02d1084e17c83f7050a196410980ef1d761f8c718863d19ad092654183750bf62d1457786290492095c7198ddf199d07f61e181fd0c8a2d7a228c195089b2bbc16e8a8288972aec224c2e91505026616b8aee804b00941fa80988867162c1fc8b86884f276416b89c886a70b5c56d4239883a1054619823905e6285213ec3d706a508e61fb81950ee20a141eb83df04fa161c1e880cd003208e42b38bed016a34545fe82a701e20034757440f8cae1a3c5d88247035109f60ca8239084e103c2c1843284733a9417989be832b0fdc14283d70022041c0ca827d1ab208e4129862d0351110e17089d888830ba44df421f843e0eec3a286ab087f0df46ca443d82b605ac0134439830a03bc287868f1d7510de2b683c307ae30040fd8147016a13b433e8d1488670a141fb83df07ae0a943b780b50e3a3454153802917fa33c414f821101de1f8c31e8c1b008d103e2138583090a0a141fb83df07ae0efc2b382a50ede0d0c05a871d0e3e34545fe802919e234bc3728719010e08440a680ef028e3aec3f18627057a18fc25d831f09f2103a213cb5501ca2caa212ca1f080a295a210c41f05ae101457d441f959201cc54e441d85da0bcc53244179d76189c1e580f4882b0bcc1708a7288272b8c51780e586e60392208cf1307fa0f74517440f96ae1c2458e4401855608d401343eb85c20f621d0c6a3074101ae1f58585132a10044cd806b123e10147568956880b159c30b80bd0eea0882201c519134110062c2893307d60f344ca899b00e63afc4b443f185c225a21f5c585130e1614179894687c30ba44a343d985ae25321eac2ed05ee21da1e5c43909750c7618e869087930e641f5839684fb0a141f7827c87130b7449d40b9871202ec05c890a871321c405e887683df07bc1ea8086841b0f4c26286a308020e246eb860f0cc601d4032820d0ba21d0a1d7cd9f0f4d0e9e145802687470f2410e43a187da100c0554393956208844f64325864a27c2125c24b01c50d761fc81211b9d0d4e15483f10d190c7e2b686150cfa)))) (q (q (ReplayFast.packedGroup 6 0x7204dc1c90409017e06d851d00462b4c011805f000e288407b80eb1d4a272c2938ad715b20efc2be87af15a21c0c1b9872306861c6c0c2823f01362b52075c023023203aa06dc51d0046036a08cc02305da2a4207bc023119a03dc54880ff8a3a028207bc02305d603ae569851d01b72b640c080230ada149c56b402380be2dfc01140cd887a0792049c5610aba2752011c05f000e024c066857d0a3a035c29785271db62bc457e89d7116e13ec5798ae1004608fa066c3351449024e02f80070126017c04a82331db6149c5758adf13aa0f7c1b980a9877e03aa049c0950a4e28aa02fc09300be0fb4351888a80bf0c442988336800f0334003805f0152036c56940a9815230b406bc51d15d9033602f800701ae033418840d784de0c42049c53112b1017e003805f0126035c06dc6a30865035e61680cf8a3a2c42066c01d0d460e8a062c51d0029030e1778a9e815f18fc18340919dca2c3202fc0070126030c5bf8dd11c560404041809107f2162c14081991dce02bc02f8235178a23dc214804e815f3744715810101060fe42c58281087a3b9c0f880af07a60edc062831911ee069c02740c587f238ac6e881010106162c140843d01220792057ce2b0b160fe414780af19ce165a061c09316fe001c171818c81530fe468e40a3869a23ba049c007012605fc29883888127024c10e853107b1024e298858b003a063c1f5408f85ae2712031ce4304c1013e28e8bd2807f02544f94007800e0b841798a66805f10bc216802e800f00fc170800700c6013c616851d13ad018e003853104ce2432003c00700c60964616808f0ec21aac08882ae811f1474579834715f1018e00e8054800f001c12c825d1c5604046e880830122162c1fc82810332034c6168062811b0bb44e04007800e0156298851d12cd001e1fd8055000e149c03ec2ed1531001e2c481f1000e2dd424d86d480f30b644dd40638266130c301801b16b90166298851d1239015668980590c9e0f4c21a858b07f2018c047839700aa165a02cc0d901b5015606c862307a6127c11a822900b20a1c2f8805480d315e40bc406387f20d14031866503660d42003c58b03e21b54245848909a2053c09282b500f21b040bb800680ab035c034851509b20a4a027cd011d96033c06180a8807f0b8417b82f3116100f628e82048073324c763804e805b12b4257842d04c9002e049808d004d000e01e80030cd600f41eb800301b2188c68a80f6800700f41eb802d000607c400582850ef604241fa80350cea075c162876b01a2017c2f98077044e01f418e854517a1002e001803d02fe03da001c0031d5a00f2001c02d001603dc00181c3007a03340c4400b805a00f40d58731005a0bf4001803d07ae0fcc0058a7b1af60034404812b00ea380c27985b1037e179c091819b1b22015450a400d8a9615440fe88048017000c0e183f3005a0bf401e83d700720ed4143800b0ca22dd405182a1053e38e4199822702ee058c0138255065206d414e805b0259002e00181c302b20e1c062800b001a292a005c003005a0fcc01e815900720ed4143828905fa002c02a85870cca0ddc19481b5035a017c200400b807a0c4c14383b50006070c01683d705420a7c340867d00aa0ccc60b813d001600fc61a403987e6000c0e1803d0072000430a85af070e2f7a006c00d145d01562918054805b00f4756802c818b27f44ec89b300e6280a016c0f7005a2cfc0ac89f70ace000c0e185db162604fc59382fb02b227dc01e828500060f5c1fb8357061e148c371822d1696082c15380c5149500b607b8159027e000c0e185db007a0a141eb814507b603fc58b89e5163204441df8567054a046438f802d016a2c6c3728719146e34545fe856d029a042401a8763028e0d745ca831e81ff03dc1fb803d050a03fc0848dcf058a0614123876c81ff0bec1ed80f707ee000c0e185db007a0a141bd80ff04161c720a2c03d050a000c0e183d7160e27ac594856703a20e7435a830f03e2042401a822d06ba0314153413f832a00f207fca5103a226ca07bc415089901565aa82a9160201545a8400d94b20f7408c4003801a000c01e80ff0d460f5c31180d91a2a1132006c03d1d5a0032001c00302ba04fc07b803d1c5637440cc82930c4603642df8e2b1ba2066414981010b1600f41fc8281185a0f5c31180d91a2a15c468981f11cf620240a285a500ce10bc25884ea828b18bc10b40f7807a0f5c31180d91a2a0fc2054c0830a8e151410d82190756041414980a90289000e0ae813f007a0f5c06c86231a2a05cc0bd83bf007a0f5c06c86231a2a124435a829102360b8457d882915c6104c2c18373022205a41a1871d0e3e061467886e5042203dc04d8aff0aca0bc40fc81530006395a04dc587013637320bdc03d07ae03643118d151daa110a0b9c2e1145d057601e819508290566752803c827f0fec00640a7814e3b4a09bc30302ba3ac2035c09703c901363278bd0807b107401e804d157601ec026803d083a2aec0f88c33043a38ac7768394809b00f4026807b009a01ac01e81f11866087410683951c550266347817b010101ae01e806b009a01ee09f8e2a809b00f4619804c80d701ac1d2803d00d63bb410e406b883a2c4c1cc8099150500f6035841d157600f45bf806b083a2aec760806b154e00f420e8abb143e) (q (ReplayFast.packedGroup 6 0x30cc00387090dca1c7c3c08c2d0eb2145c021855d19d22d0a01fc07b186600fa021c16115c20b4c556403f8026023c4e740158af2060a009c2e10119003e184800f0a3a00ea007c00b002613ec00a800b0026003c0b7856d07a619445ba83f709de13b42eb85cf0a9a1554269892f0666020434f85a303fe18940e280b30e9e041c38b40298a3a27d200ac00b012a004e0058edb007e004c00a80290782285a01fc57d002a002c018803f0466037401480490042149c0888127158500c628e8250802b0bb40098015005209e200ac2ed002900a61f4800a802b005400583e906b1005617685270afa002c1f488f701c6037459d400f8016003c1e98029002a05bc6c28b750ca22f3c4978333075613bc51f80430b9e200c45b80990b360cba00ac00b0062004c76d833d0afa026c28e8527002a226407180dd11f500c60058edb0062149c02682f513790136293804d00b715f4771404d85ea298a01fc527138d00c6009803f05ce00c2014c2fd071600a2025c527028901262938aaa805300a4195400f8016003c1c7804d012a018c1a0805b0016003c1c7838b009a0254031804907c63b6c139804b0231018e02d857d0016013404a8edb001e0dac1ef806301360ef41fe83430e3e061437281dd028e338c0f040638016013404a8edb00c603744fc40638016013476d805b023e1d7c04f405b8016003c1c7801305bd014655481c715690136005800f071e00f2025c0f3021d01262938b248083064c1a140318a4e284a007c01300160fdc0f181e519f6056c0b5816707a60cec0148031001e161c0d2816500fe0d847134031830a0fdc009800b0b1a010406e81a501d227e4264807f006229ac0778338808307045f580710bf22972014c2fd034600a421e400f8382003c03b8062805307d40b8400f84ee09b403b81c11bb2003c72540139866002c00985dd0b160fd40ec8e2b021610f41e9805b07a6042c2ee83f502e60cac38b81770082193c198401380163b6c715800b013a0fd40f8858d0216043421e80130342037401480e9099201342cb80491b8a18b431582c109ae012c2cc8362809b00a404a80dd03420434085843d00da05cc104865d0cc202c40288c93010a07cc2188bc90a8e0132042c66109ea113c21580850271004e009803c81630fd40f88321062e08ec366409d9c56042c08680cc80db0bf40cf838b0346373c0f2810b0879016e17e813a80531b0c0644027822e23b2010c527156d007e17488b4802701ec005c00b061204fc01481ab00160c2409f8029050a08a400e853100d2004c06a81ef0636007a009c05b004214c400980b90b1e1d5c3b08cf10d56054c01384b905e624e202dc01d004214c409e82f3128900a607f800a804f0cfc493402180160c24596813e80370fdc3b583cf01b2006c5fe808680370f3c14280d90166058c156802901ca009a005c00b00361474058401b8d460afc005c02103da03f40ac84d1029e002c301893d013a01b400d400b8042002c63486030b3e24f2010c00b0282130c65f400b8282004c184813f01da002c1f782fd07a62dd4328861d01ba186412480990c96012c129832900420904199805b0591002e0768309027e05040598013022606ec26a800b03d902ce14581030916031c059400b8986002c0988133020e034a072c10701c9006e6c88295003502161fb868f0cba02120a0c0ed1b0a0c2409f80dd0a3a09aa089c30901ba04fa076c309027e03745de40b98ac2157c48b40b18a62007409e80a785da2552042c3ad0da101fe1d3872680eb242449f8221126901961e2856103f1005e0a8897e802701940a684f5061204fc1fa81f100fe03b46eb862b0c5a38ac084810b058205d46e883cf177a004c03a808506b60e02009c397002e1f046558c69002609ec64081cf02d101fe0328309027e0fd4445406580ca0c2409f8e2b021216342648531021a042c0a684f50d46029c184813f07ea07c46e8819702d203a463880b905e625fa032c1410b160f4c0a684f503e20c2409f8e2b00ca0e5c1e4828d058202c430f811280cb3744086810b07a60fd40f8819700fe01943e081bd05fe05e2032c57100c905e638b8b7c82ef0ec41808081058d05066e88309027e38ac0868215078e053427a83f507fe1cc46ab81bd02ee15ac3288be1028105de0a684f5177904861d88120829b0c2409f8c330b1a053400e826b1b0a09a2017c4d103e215ac60b8489005d05ce16188d10d4d04e66418c8d184e04e4635414d84de05320b4c87505de24d20b1c285079e3cc20aec28b1b9505360a68309186604fa0a6c14d0409056626886d2829b0c2409f80dd003904fe01d84f5029a04fa0a9c929097225d209fc00700be00ec29882e1027e244c2b0892901be260209fc30d05c213d45ed403b80762dfc01d813f029b1a8c6c28bbc828b14bc55e413f80762dfc01d82b10039036e29889928137149c464403f8a4e286a01dc05f013600ec06d803f05c227d42b080df168504f62988984807f00fc096c2e100bd027e04f80950a62246201fc05f01b6026c01d803e82570e4c597412384e6037c4f8403f807e158406f811983ce025415d403f8a62149c01f891281ef051c5bc40db800e017c17082cc8077036c01d81910a62261416c894481b7036c075c2e104c5036e76d82e105662eba01dc1910076) (ReplayFast.packedGroup 6 0x14e004805313be00fc096405387ae03643118d150259008e004801f135200fc01182d9134500fe004800187ee00fc3b580c1017e185431080f10002340a028c0150a3a280410f89d6809f007409e404d8b060a8a025c01d01b501261dd843e807f03440b1403b8a6202e2006c3a9001900d60f8803480730c2409f4031861200ea013c143015d008e18480228043002431180d907ae345468980211c56374408081050106019c217807e804339c41fc85a5185a1e042c5862f1a961a7a00fc025000d002675580090062007c01040098406002200fc0090406007c018852705de23c200fc00904060024018801f11ee009c5c64031809200e42be855f0062163c1ef83048063157c018803905da00fa024c03100720f7c176801f001e23145508c070e3a33c42e08ac0807f003c45f875f154500c600482ed003e080c0188027009500e6176803f00720bdc44f403985da00fc01c8a1d0012007c01f8203004e286c2928a1880730bb4004803f0406146450d403387be15f414b40279da6348c0e9808b0406014c405844508fa1984037401f804e00cc00f88c105ea298200fc2ef0066009c00f40338072009c019800880730bdc1768027013500ce15b803c804f3b54004c0490ac207a4013800901de00fc00782db006600e4087858f17aa0e7c1f187570eb234bc3728085012a01345598aa9090a057c3d786c909fa2ae2026c00f004e012401c80330ac20024077810f007e0b6c2c787590dca02541f1822116421ebc28e8b3c8073009c0248039009a002401f8a6d06aa04540778561014615c40198ce9021e1d641cd86e503f607e40a3870900a202ac02785b708461934323807f09d6020433e854d1dad014647880b7156d0136007804c807300cc013803f05b601242b0800901de003c087858f07361d6437281fb03f202d40a380510372018c26187090071018e013800f059d0146013809d006601242b0800901de043c01383e500a2027c055804e80a301242b08027007e0b6c2c787590dca003c0ce8709059500ce013803f05b601242b0800f142e038c2c78a430eb21b94019827e80930ecc013c0270012024407785611771009e03b857d001203bc1ef821119e21c740078c070771002601f800900a2018c16d80650ac2163c3ac86e5004e3b7c02481b7156501960748893138a26b44f889ef0176209202ec3df0afa158414b4049801e0122028c03f0b1a0024007806300e2158402e806511822a7c55a8051040233a407983c3152a1d6463b8bd50dca132c0c2870903f607e455b80b5028e04dc0ae812903b9019601f82db00ca15840078ee511b20b5c67488cf0eb21b9438488f101560312038c063001201c444940638012003c03e856101220f7c08f82ed118e018c45f40659dc623ba02eca17148a3b94452401394660d1c51a400980f60194009800900ba02645598a9500e62ad204cc57d01c60b5c573407b80ca004c004807b138a2a542b080df156901ee032800900f6026404b82d701ad027e2978ae4813314bc16b8ae480cb01742b080130afa002403d800f013201945598a9f047e0f0c3ac86e503f2051c28e852f157204ac3d7814b1782061415c40658afa038c28e8b3d0f5e2c8400785610afa163c5e08759030a14bc3728b2f00ca051c15c409980ba1584004807b001e026454f83c3156a33a43ac86e503f607e405a8147037202762978ab081330174004807b0ac202ac0278423098614745a18ce90eb21b94032809917e1017600483b2806715845228ce90eb21b9403281470a3a14bc5248b7b1481004e004803f05350026019809100f6136c0e180130ac20bb4004851d0a5e017404b82e11535025e04b84c302d901761708a968067024403d84db03860274019856105da002600483bf0ac215f4007858d013e1d5c3ac876119e21b943558ce119c60bc4789818500b9027e11f8ce9158100262be800f154208fc5dc87570eb233c4372800919c10276048807b00660bb42b083df001e02ac28e8aa5158e018e1828ce880bb0dac1858147016a088c2638c931bde04ba019c2f300c5002602e800f0772206467182f1006604d40ab80a5001102660a380b51ba50246176803f0781023e02f80df161901ee04c803f00f6023c52389f3156e0d2c59d408f84e6003c191808f0dd21b9439d8759012215f42c74091942e290c05e824a811f023c048407b813209cc29389f3001e2c3c5a08ce90eb21b940ed8b8d016a01ea01bc273040e00dc598404186da010204cc2ed0a4e0bcc5314095811e2adc048c709153d023e110806516760554585408d85da0f9a03dc4c3007101de01f82ed134900e655b8a7f045e00e2031c2ed136900fe03d808d007e018c03b842901f102161928b3880ef00fc715808509a207ca031c03f00c638ac085810d00ce038403b408d80c60b42042c06300ef147403b407f896234d2031c03f0a3a018c03f807b01d501fe01f851d00c630cc54d82ed00f62bb2031cee9020a040403381a1044a093201fc2670a4e01fc01f807b156d00fe01f852700fe021428e80770486018c4f9408580f623c203fc527007e0bdc17688c880fb0bdc609407780f60812038c2ef138901b617988b280c73b945a0404d91b201260488a9e807f01ec01f404395fa0b845a3403f807e30b447b8c3305c201f201fc03f00f6))) (q (ReplayFast.packedGroup 6 0x54003800107ae03643118d1500260b844914013800e188c1eb80d91a2a0df41dd80010afa0da400d83430e3a061467885270042008c07d80128047001c06c801c8043265c6bb89648027001c000805500260d9a00ec52f000e000471d89890027161c6e684c30cc21974009802c801b003400a40199d5600540008019129a3aac000840a80330004494800707ae03643118d15130200cc4ae401580320bdc00a802100320df467580091a46032c76983bb10e615f41a181850a4e2214030851d011221fc2c38a6e80333aac00c801c80433aac00e4019802a33ac7558019003f0024177894c803321f46758008802b3aac00e8019002a0bdc28e80a10012149c44240159d56006417b865f0a3a081405084d1001221cc43883690e3e1b9400a887e803b00f4002c01d000a002200cceab00320014004894d125221f402d891280333aac01e4017801e00244a482d510f1005607b8c008027187c30c81248023036431183d71a29003676a80078002002c00886a30742001c2be801d0a621474025891d0a4e038c4ce89550ada00344cc829912cd00460008531002225fc003857d0412013c11f875719e2054c009895d032a1032009c0010a6200444bf800705322602008c013000e0f7c000800b0afa0074298801512de25c42af823f05da043c3ab894901de33c400884b912d500560098007000215f400e8531077600544c9804112ee065400b40158abe001c000800b00260eec2be85310b1e1d843558f1306f207540ca82e480270004003801d0a6214744b3804b05322662003ceab000214c4003801312523a940a4401384ce001e00380010a62007428e8930800f001c08483f500020074298801312fe013c489857901c6253400880350242373a009c001003a14c400980a7002614c40008017000215e4298823f0eb21b9417980748027000408483f503e200740098dce800f14c400080070a620054000838912b90056000803b003a14c4034858f0ec21aac28e804912cd004e14280110361001e01c80071249000675580150026002400f82850ac20f5c1fb8001032a00840118b03019e0f8c5e0858707a2006421c810e8047005400985610afa007c0048285045200842c7875b0ece1d6438c87070dca1d5c386819500020fdc1eb83c30a4e076c60080b5028e2ff41538d15010e08b430a82f9004e008c1f1836f1d8a043c0778ebb058a189c12381af0c6d008e5918b21164a16442b6841b09d50086004801f032a0004009801507be017405483830831004e7558009003e00940118013000228c2009c0230012007c01282850452000401080128047008c1848009003e009414280150ac20f5c1148a43032a0b6c2938a470ada003411f87590dca10dc2aa8b89010d00360ca83f707ae0a14006868b0d12021c023862104561e3c0d44023802a002400f8025050a158411481950046039c02282968047007c0048025002a06542938561004214741a38a55147a294c1e884d102c2343c21b4021803e00240128195002a1d84355811105e6283200fc0091d5a005400f80210ac21474018808f004204b200fc0091d5a008402f8009003e04b4166402180123ab40118021002a01741f28561021e03ec0e5402180123ab400483d70042008c00a852707860c242b0805d15d22bac674856d0eb21b9438381db180202d40a38bfd0372147457684d10f5e305c2768add06be0c4c3218e991721008e0048ead002a14740158023059a005428e802b05c2008e2938561144a28a40148b65004500ae18480211c5630b43c08101020a00ac29380428057019c1c8806a805328b43d78a2a804314bc01080290afa002414280150ac20f5c0ca8001045205f42c787590ec21b943558eab0ac207dc582876f006e2c24600851d028e038459a40298012009400a8561149a33a43b086ab004a065451c81111d56290200dc57d07be006a010c0091d5a0054010852f0ac200a402f812d007d00a600a80210a5e158408d8029005600fe06f8b308057008402e801480530f0c2be856110462b941ef836906fa1c7c391834317da2e74372871b180233a4015402180123ab429780090042007c02f82e114810086184852f00522b945208e2b004203bc5988385165d00a628e8029185a0b84578402985c2289a011c11105c2288a00dc37d173900560048ead00123a9400d8309004600544d680090052273c4f8803381be18a429b804c80530f5c2be828507ee06541148029003227c44f389ef07a212141a383e30abe1d5c0878bc11a5e03bc0c284168037008c00a89ad003627bc4ee80090002017c03989f080372774004801b00be097c09140158046002400f8025139e38ac61680ef13e200541b8805313dd008e011803f0066018c028803300c60b84049851d13ae025c4e840638012157c29c855b07be15f40f583bb050a08a44fc819506fa27a4603834305f6010438f8185046204742c38dcd0c42093a028c2e1031500fe0118065007e018c7158c2d01de0142032c023007e018c0118c2d00a614744fd406385c2269a029c309004100fe0048025050a08a44d78195136202b44d540238046014c01f805f00e601e201fc02307be15f4029823f0eae33c410781851a5e157c5dc80ef00120f5c1428011007e276c25c89e307ee3aec1e8801913c2189c07a84850795) (q (ReplayFast.packedGroup 4 0x240038013002200340464009800a0bdc006806c800b003475580051462004c6198eab001a236417a8a76800b3aac0068013000a001c0088270800b15f40068eab11b20014004801513ba3b8c1a78a9e802b33ac0614009801a3aac004896c800b3aac0068005019d004e009800d0259004e0068eab0026000401c853112d9004e298800d00be03fc00b400d801a004c00a80190a62001c13380010a3a006c391871b003a162c0f884d10daa0a0c244848b024a00bc2cb8df916d617c402b401d923a01a42d3401b8a3a001c0008161180e0f74176801b048a252c008895a803725e44aa819512cd00662988013002a001c00682670002162c0f88eab0a3a260448989850af6158436a858f09161d6401786e51802051c07040158a620054755801901fe007a00cceab10fa002607f8008802714c400683091d56004c0008007117a0064176852712a500661eb80d90c46344c68a8e710b4a18bc2cb86390caa175415540138026005628e80a100120f52009ceab0a3a02840048bae801b14c400a800100320034009814906fa0eec2be836907be0d0c39181850e36149c00d801d000e15c40008ce90ac214bc02c89150b0e13442618669084637341418cbf0cfa337c092401d800224642b08bed016a007200dc57d0002169c48d40138032) (ReplayFast.packedGroup 1 0x1614000800505ea0bdc00440018006001c75582f3000223d2004c0011505001e00088ba8007000400140058b560006002800f0016000407f4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21231 : (runProg 6 (evenMask 217) (s21231,get4 s21231 0) p21231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  intro h16 h24 h40 h44 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s21231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4270 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),(R Z5166 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u88 88),Z6366,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z163,Z4742,Z163,Z163⟩,⟨Z1009,(R Z5367 u84 84),Z1009,Z1009⟩,⟨(R Z1870 u108 108),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z3198 126)⟩,⟨⟨Z328,(R Z4877 u103 103),Z328,Z328⟩,⟨(R u93 Z1287 93),Z5572,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2215,Z3500⟩,⟨⟨Z510,(R Z5004 u103 103),Z510,Z510⟩,⟨(R u60 Z1429 60),Z6046,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2395 45),(R Z3986 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4379,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5222,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6510,Z1736,Z1736⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z193 u84 84),Z4771,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1131,Z5434,Z1131,Z1131⟩,⟨Z1963,(R (R Z7421 u16 16) u80 80),Z1963,Z1963⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u24 Z359 24),Z4922,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1344,Z5654,Z1344,Z1344⟩,(R u60 (R u44 Z2250 44) 60),Z3616⟩,⟨⟨Z545,Z5042,Z545,Z545⟩,⟨(R u29 Z1483 29),Z6130,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2510 113),Z4075⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4516,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),Z5258,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1789,(R Z6598 u64 64),Z1789,Z1789⟩,(R Z2942 u125 125)⟩,⟨⟨Z270,Z4802,Z270,Z270⟩,⟨Z1190,(R Z5473 u103 103),Z1190,Z1190⟩,⟨(R Z2002 u40 40),(R (R Z7477 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3353⟩,⟨⟨(R u65 Z447 65),(R (R Z4944 u84 84) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R Z5725 u103 103),Z1377,Z1377⟩,(R u45 Z2305 45),Z3680⟩,⟨⟨Z564,Z5088,Z564,Z564⟩,⟨(R u29 Z1505 29),Z6218,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2531 49),Z4140⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4627 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,(R Z5316 u84 84),Z991,Z991⟩,⟨Z1834,(R (R Z6782 u16 16) u80 80),Z1834,Z1834⟩,(R u127 Z3042 127)⟩,⟨⟨Z293,Z4832,Z293,Z293⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5526,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u44 Z2151 44),Z3430⟩,⟨⟨Z492,Z4970,Z492,Z492⟩,⟨Z1406,Z5962,Z1406,Z1406⟩,(R u45 Z2333 45),Z3764⟩,⟨⟨(R Z615 u108 108),(R Z5119 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1564 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2588 49),(R Z4191 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4278 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,(R Z5193 u84 84),Z724,Z724⟩,⟨(R (R Z1658 u80 80) u88 88),Z6394,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2713 113)⟩,⟨⟨Z167,Z4751,Z167,Z167⟩,⟨(R u93 Z1077 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R Z7305 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z334,(R Z4905 u84 84),Z334,Z334⟩,⟨Z1307,Z5598,Z1307,Z1307⟩,Z2235,Z3566⟩,⟨⟨Z519,(R Z5013 u103 103),Z519,Z519⟩,⟨Z1440,Z6066,Z1440,Z1440⟩,(R u109 Z2421 109),Z4008⟩⟩,⟨⟨⟨Z35,Z4401,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5227 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R Z6530 u64 64),Z1753,Z1753⟩,(R u56 Z2797 56)⟩,⟨⟨(R u65 Z221 65),(R Z4776 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z5443,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,(R (R Z7442 u16 16) u80 80),Z1971,Z1971⟩,Z3317⟩,⟨⟨Z386,Z4926,Z386,Z386⟩,⟨Z1353,Z5675,Z1353,Z1353⟩,(R u44 Z2255 44),Z3632⟩,⟨⟨Z550,Z5060,Z550,Z550⟩,⟨(R u93 Z1487 93),Z6154,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2514 113),(R Z4091 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z5262,Z941,Z941⟩,⟨(R Z1814 u103 103),Z6666,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u126 Z2979 126)⟩,⟨⟨Z281,Z4806,Z281,Z281⟩,⟨(R Z1197 u88 88),(R Z5483 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7486 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3366⟩,⟨⟨Z465,Z4953,Z465,Z465⟩,⟨Z1383,Z5733,Z1383,Z1383⟩,(R u109 Z2315 109),Z3715⟩,⟨⟨(R u44 Z569 44),Z5097,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1528 93),Z6238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2551 113),Z4148⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z996 24),(R Z5328 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1848,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1848,Z1848⟩,(R u60 Z3054 60)⟩,⟨⟨Z297,Z4843,Z297,Z297⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5534 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R Z2183 u108 108),Z3455⟩,⟨⟨Z498,Z4974,Z498,Z498⟩,⟨Z1412,Z5990,Z1412,Z1412⟩,(R u126 (R u109 Z2358 109) 126),Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5129,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2603 113),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z5198 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2726 113)⟩,⟨⟨Z178,Z4756,Z178,Z178⟩,⟨Z1095,Z5418,Z1095,Z1095⟩,⟨Z1924,(R (R Z7400 u16 16) u80 80),Z1924,Z1924⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z348 u103 103),Z4909,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,Z5602,Z1329,Z1329⟩,(R Z2239 u108 108),Z3578⟩,⟨⟨Z528,Z5022,Z528,Z528⟩,⟨(R (R Z1461 u84 84) u124 124),Z6090,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R (R Z2484 u80 80) u108 108),Z4031⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4427,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,Z5236,Z906,Z906⟩,⟨Z1759,Z6554,Z1759,Z1759⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R u65 Z233 65),(R Z4785 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z5454,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,(R (R Z7451 u16 16) u80 80),Z1975,Z1975⟩,Z3321⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4931,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1357,(R Z5709 u103 103),Z1357,Z1357⟩,(R u60 (R u44 Z2261 44) 60),Z3642⟩,⟨⟨Z556,(R Z5065 u103 103),Z556,Z556⟩,⟨(R u93 Z1493 93),Z6170,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2518 113),Z4099⟩⟩,⟨⟨⟨Z87,Z4563,Z87,Z87⟩,⟨Z979,Z5280,Z979,Z979⟩,⟨(R u44 Z1820 44),(R Z6698 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u126 Z2991 126)⟩,⟨⟨Z285,Z4816,Z285,Z285⟩,⟨(R u24 Z1202 24),Z5509,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),Z7599,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3382⟩,⟨⟨Z476,(R Z4958 u103 103),Z476,Z476⟩,⟨Z1389,Z5802,Z1389,Z1389⟩,(R u109 Z2321 109),Z3738⟩,⟨⟨(R u44 Z580 44),Z5105,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1532 93),(R Z6262 u40 40),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2555 113),Z4156⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4733,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),(R Z5334 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1856,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1856,Z1856⟩,(R u60 Z3067 60)⟩,⟨⟨Z308,Z4852,Z308,Z308⟩,⟨(R u24 Z1218 24),Z5545,(R u24 Z1218 24),(R u24 Z1218 24)⟩,Z2187,Z3463⟩,⟨⟨Z502,Z4985,Z502,Z502⟩,⟨Z1419,Z6014,Z1419,Z1419⟩,(R u126 (R u109 Z2363 109) 126),Z3861⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5140 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2613 113),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),Z5212,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u126 Z2768 126)⟩,⟨⟨(R Z188 u84 84),Z4761,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1108 24),Z5424,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1949,Z1949⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z352 u103 103),(R Z4913 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1337,(R Z5627 u103 103),Z1337,Z1337⟩,(R u60 (R u44 Z2245 44) 60),Z3594⟩,⟨⟨Z539,(R Z5030 u103 103),Z539,Z539⟩,⟨(R (R Z1465 u84 84) u124 124),Z6106,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u49 Z2505 49),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4471,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,Z5248,Z928,Z928⟩,⟨Z1765,Z6578,Z1765,Z1765⟩,(R u113 Z2921 113)⟩,⟨⟨Z262,(R Z4793 u84 84),Z262,Z262⟩,⟨(R u24 Z1158 24),Z5458,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1996,(R (R (R Z7463 u16 16) u40 40) u80 80),Z1996,Z1996⟩,Z3335⟩,⟨⟨(R u65 Z434 65),(R Z4940 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R Z5717 u103 103),Z1362,Z1362⟩,(R u45 Z2300 45),Z3651⟩,⟨⟨Z560,(R Z5077 u84 84),Z560,Z560⟩,⟨Z1500,Z6194,Z1500,Z1500⟩,(R u49 Z2526 49),(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4595,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u84 84),Z5293,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1827 44),(R (R Z6716 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u60 Z3009 60)⟩,⟨⟨Z289,Z4827,Z289,Z289⟩,⟨(R u24 Z1206 24),Z5515,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2122 109),(R Z7733 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3413⟩,⟨⟨Z486,Z4966,Z486,Z486⟩,⟨Z1395,Z5879,Z1395,Z1395⟩,(R (R u109 Z2328 109) u125 125),Z3759⟩,⟨⟨Z599,Z5110,Z599,Z599⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6290 u64 64),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2575,Z4164⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4738,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R Z5352 u84 84),Z1005,Z1005⟩,⟨(R Z1865 u108 108),(R (R Z7079 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z316,(R Z4868 u103 103),Z316,Z316⟩,⟨Z1254,(R Z5560 u103 103),Z1254,Z1254⟩,(R u44 Z2198 44),Z3489⟩,⟨⟨Z506,Z4996,Z506,Z506⟩,⟨Z1424,Z6030,Z1424,Z1424⟩,(R u45 Z2383 45),Z3881⟩,⟨⟨(R Z694 u16 16),Z5158,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2617 113),(R Z4256 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4272 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z720 u80 80),(R Z5167 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),Z6378,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z164,(R Z4743 u103 103),Z164,Z164⟩,⟨Z1042,(R Z5368 u84 84),Z1042,Z1042⟩,⟨Z1871,(R (R Z7271 u40 40) u64 64),Z1871,Z1871⟩,(R u126 Z3199 126)⟩,⟨⟨Z329,Z4883,Z329,Z329⟩,⟨(R u93 Z1292 93),Z5587,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2229,Z3501⟩,⟨⟨Z511,Z5005,Z511,Z511⟩,⟨(R u60 Z1431 60),Z6050,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2397 45),(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4381,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5223,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z6518,Z1749,Z1749⟩,(R u126 Z2780 126)⟩,⟨⟨Z194,Z4772,Z194,Z194⟩,⟨Z1139,(R Z5435 u103 103),Z1139,Z1139⟩,⟨Z1966,(R (R Z7435 u16 16) u80 80),Z1966,Z1966⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u24 Z365 24),Z4923,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1347,(R Z5655 u103 103),Z1347,Z1347⟩,(R u60 (R u44 Z2252 44) 60),Z3618⟩,⟨⟨Z546,(R Z5057 u84 84),Z546,Z546⟩,⟨(R u93 Z1484 93),Z6134,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2511 113),Z4079⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4523 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),Z5259,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1799,(R Z6606 u40 40),Z1799,Z1799⟩,Z2946⟩,⟨⟨Z275,Z4803,Z275,Z275⟩,⟨Z1193,Z5474,Z1193,Z1193⟩,⟨Z2069,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2069,Z2069⟩,Z3355⟩,⟨⟨(R u65 Z452 65),(R Z4945 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R Z5726 u103 103),Z1380,Z1380⟩,(R u45 Z2312 45),Z3684⟩,⟨⟨Z565,Z5089,Z565,Z565⟩,⟨(R u29 Z1506 29),Z6226,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2532 49),Z4143⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4628 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,(R Z5320 u84 84),Z992,Z992⟩,⟨(R u44 Z1838 44),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u127 Z3043 127)⟩,⟨⟨Z294,Z4838,Z294,Z294⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5527,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,Z2156,Z3451⟩,⟨⟨Z495,(R Z4971 u103 103),Z495,Z495⟩,⟨Z1407,(R (R Z5970 u16 16) u80 80),Z1407,Z1407⟩,(R u45 Z2334 45),Z3765⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5121,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1565 29),(R (R Z6311 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2589 49),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4280 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R Z5194 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6398 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨Z172,Z4753,Z172,Z172⟩,⟨(R u93 Z1082 93),(R Z5397 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z7343,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z340,Z4906,Z340,Z340⟩,⟨Z1321,Z5599,Z1321,Z1321⟩,(R Z2236 u108 108),Z3570⟩,⟨⟨Z522,Z5014,Z522,Z522⟩,⟨Z1442,(R Z6070 u40 40),Z1442,Z1442⟩,(R u127 (R u109 Z2424 109) 127),Z4023⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4402,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5228,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z6534,Z1754,Z1754⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z226 65),Z4777,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),Z5447,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1972,Z1972⟩,Z3318⟩,⟨⟨Z392,Z4928,Z392,Z392⟩,⟨Z1354,(R Z5682 u103 103),Z1354,Z1354⟩,(R u60 (R u44 Z2256 44) 60),Z3633⟩,⟨⟨Z551,Z5061,Z551,Z551⟩,⟨(R u93 Z1489 93),Z6158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2515 113),(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,Z5263,Z957,Z957⟩,⟨Z1815,(R Z6670 u64 64),Z1815,Z1815⟩,Z2982⟩,⟨⟨Z282,Z4807,Z282,Z282⟩,⟨(R Z1198 u88 88),Z5488,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3372⟩,⟨⟨Z471,Z4954,Z471,Z471⟩,⟨Z1384,Z5738,Z1384,Z1384⟩,(R u109 Z2317 109),Z3722⟩,⟨⟨Z573,Z5102,Z573,Z573⟩,⟨(R u93 Z1529 93),Z6242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2552 113),Z4151⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,(R Z5329 u84 84),Z997,Z997⟩,⟨Z1850,(R (R Z6862 u40 40) u64 64),Z1850,Z1850⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z298,Z4849,Z298,Z298⟩,⟨(R u24 Z1215 24),Z5535,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R Z2184 u108 108),Z3458⟩,⟨⟨Z499,Z4979,Z499,Z499⟩,⟨Z1413,Z5994,Z1413,Z1413⟩,(R u109 Z2360 109),Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5133,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2604 113),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4294 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,(R Z5201 u84 84),Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6418 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2731 u125 125)⟩,⟨⟨Z180,Z4757,Z180,Z180⟩,⟨(R u24 Z1096 24),Z5419,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1931,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1931,Z1931⟩,(R u127 Z3244 127)⟩,⟨⟨(R Z349 u103 103),Z4910,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,(R Z2240 u108 108),Z3579⟩,⟨⟨Z531,Z5023,Z531,Z531⟩,⟨(R Z1462 u124 124),Z6094,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2490 49),Z4051⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4428,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z5238,Z907,Z907⟩,⟨Z1761,Z6558,Z1761,Z1761⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z244,(R Z4786 u84 84),Z244,Z244⟩,⟨Z1148,Z5455,Z1148,Z1148⟩,⟨Z1976,(R (R Z7455 u16 16) u80 80),Z1976,Z1976⟩,Z3323⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4932,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1358,Z5710,Z1358,Z1358⟩,(R u60 (R u44 Z2262 44) 60),Z3644⟩,⟨⟨Z557,Z5068,Z557,Z557⟩,⟨(R u93 Z1494 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2519 113),Z4100⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨Z980,(R Z5285 u103 103),Z980,Z980⟩,⟨Z1821,Z6702,Z1821,Z1821⟩,Z2992⟩,⟨⟨Z286,(R Z4818 u103 103),Z286,Z286⟩,⟨(R u24 Z1203 24),Z5510,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),(R (R Z7611 u40 40) u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3384⟩,⟨⟨Z477,Z4959,Z477,Z477⟩,⟨Z1390,(R Z5818 u103 103),Z1390,Z1390⟩,(R u109 Z2322 109),Z3741⟩,⟨⟨(R u44 Z585 44),Z5106,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6270,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2556 113),(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4734,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),(R Z5335 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1857,(R (R Z6944 u16 16) u80 80),Z1857,Z1857⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z309,Z4853,Z309,Z309⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5553,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R Z2188 u108 108),Z3464⟩,⟨⟨Z503,Z4986,Z503,Z503⟩,⟨(R u60 Z1420 60),Z6018,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2364 109),Z3866⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5141,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6341 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2614 113),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),Z5215,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,Z6442,Z1712,Z1712⟩,(R u126 Z2769 126)⟩,⟨⟨(R Z190 u84 84),Z4762,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1111 24),Z5425,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1953,(R (R Z7412 u16 16) u80 80),Z1953,Z1953⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z353,Z4914,Z353,Z353⟩,⟨Z1341,Z5633,Z1341,Z1341⟩,(R u44 Z2246 44),Z3613⟩,⟨⟨Z542,(R Z5031 u103 103),Z542,Z542⟩,⟨(R u29 Z1468 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2506 113),Z4061⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4476,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z5249,Z929,Z929⟩,⟨Z1770,Z6586,Z1770,Z1770⟩,(R u113 Z2928 113)⟩,⟨⟨Z263,(R Z4794 u84 84),Z263,Z263⟩,⟨Z1167,Z5459,Z1167,Z1167⟩,⟨(R Z1998 u40 40),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3339⟩,⟨⟨(R u65 Z440 65),(R Z4941 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5718,Z1368,Z1368⟩,(R u45 Z2301 45),Z3672⟩,⟨⟨Z561,(R (R Z5080 u84 84) u103 103),Z561,Z561⟩,⟨(R u29 Z1501 29),Z6198,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4596,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z986 u84 84),Z5298,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,(R (R Z6733 u16 16) u80 80),Z1828,Z1828⟩,(R Z3025 u63 63)⟩,⟨⟨Z290,Z4828,Z290,Z290⟩,⟨(R u24 Z1207 24),Z5516,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2136,Z7735,Z2136,Z2136⟩,Z3417⟩,⟨⟨Z488,Z4967,Z488,Z488⟩,⟨Z1396,Z5899,Z1396,Z1396⟩,Z2329,Z3761⟩,⟨⟨Z605,Z5115,Z605,Z605⟩,⟨(R u29 Z1554 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2578 49),Z4167⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1006 24),(R Z5358 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1866 u108 108),(R (R Z7080 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z320,Z4869,Z320,Z320⟩,⟨(R u29 Z1255 29),(R Z5561 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u44 Z2199 44),Z3495⟩,⟨⟨Z507,Z4997,Z507,Z507⟩,⟨Z1425,Z6034,Z1425,Z1425⟩,(R u45 Z2384 45),Z3976⟩,⟨⟨(R Z695 u16 16),Z5159,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1606,Z1606⟩,(R u60 (R u56 Z2646 56) 60),(R Z4258 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4274 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z5173,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6386,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z165,Z4744,Z165,Z165⟩,⟨(R u93 Z1070 93),(R Z5376 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),(R (R Z7296 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z331,Z4889,Z331,Z331⟩,⟨(R u93 Z1293 93),Z5588,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2231,Z3505⟩,⟨⟨Z512,Z5006,Z512,Z512⟩,⟨(R u60 Z1432 60),Z6058,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u127 (R u109 Z2411 109) 127),Z3992⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4392 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6522,Z1751,Z1751⟩,(R Z2783 u120 120)⟩,⟨⟨(R u1 Z195 1),Z4773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5437,Z1140,Z1140⟩,⟨Z1968,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1968,Z1968⟩,(R u127 Z3300 127)⟩,⟨⟨Z380,Z4924,Z380,Z380⟩,⟨Z1348,Z5656,Z1348,Z1348⟩,(R u44 Z2253 44),Z3619⟩,⟨⟨Z547,Z5058,Z547,Z547⟩,⟨(R u93 Z1485 93),(R Z6138 u40 40),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2512 113),Z4083⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4524 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R Z5260 u103 103),Z934,Z934⟩,⟨Z1800,(R Z6614 u40 40),Z1800,Z1800⟩,(R u60 Z2962 60)⟩,⟨⟨Z276,Z4804,Z276,Z276⟩,⟨(R Z1195 u88 88),Z5476,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2074,(R (R Z7481 u16 16) u80 80),Z2074,Z2074⟩,Z3357⟩,⟨⟨Z455,(R Z4946 u84 84),Z455,Z455⟩,⟨Z1381,(R Z5727 u103 103),Z1381,Z1381⟩,(R u109 Z2313 109),Z3688⟩,⟨⟨Z567,Z5091,Z567,Z567⟩,⟨(R u29 Z1508 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2549 113),Z4144⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4630 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z994 24),(R Z5322 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1845,(R (R Z6787 u16 16) u80 80),Z1845,Z1845⟩,(R u127 Z3044 127)⟩,⟨⟨Z295,(R Z4841 u103 103),Z295,Z295⟩,⟨(R u24 Z1212 24),Z5532,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2161,Z3452⟩,⟨⟨Z496,Z4972,Z496,Z496⟩,⟨Z1408,Z5974,Z1408,Z1408⟩,(R u45 Z2336 45),Z3823⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5122,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2591 49),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4286 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z5196 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6406,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2719 113)⟩,⟨⟨Z174,Z4754,Z174,Z174⟩,⟨(R u93 Z1083 93),(R Z5398 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R (R Z7376 u40 40) u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z343,Z4907,Z343,Z343⟩,⟨Z1327,(R Z5600 u103 103),Z1327,Z1327⟩,(R Z2237 u108 108),Z3572⟩,⟨⟨Z524,Z5015,Z524,Z524⟩,⟨Z1445,Z6078,Z1445,Z1445⟩,Z2435,Z4024⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4403,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z5229,Z883,Z883⟩,⟨Z1755,(R Z6538 u40 40),Z1755,Z1755⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z227 65),Z4778,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z5448,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,(R (R Z7444 u16 16) u80 80),Z1973,Z1973⟩,Z3319⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4929 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5693,Z1355,Z1355⟩,(R u60 (R u44 Z2258 44) 60),Z3639⟩,⟨⟨Z554,Z5062,Z554,Z554⟩,⟨(R u93 Z1490 93),Z6162,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2516 113),Z4095⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4535,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,(R Z5269 u103 103),Z959,Z959⟩,⟨(R Z1817 u103 103),Z6690,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u126 Z2989 126)⟩,⟨⟨Z283,Z4813,Z283,Z283⟩,⟨(R Z1199 u88 88),Z5489,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z7582,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3373⟩,⟨⟨Z472,Z4955,Z472,Z472⟩,⟨Z1385,(R Z5791 u103 103),Z1385,Z1385⟩,(R u109 Z2318 109),Z3733⟩,⟨⟨(R u44 Z574 44),Z5103,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6254,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2553 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4655,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,(R Z5330 u84 84),Z998,Z998⟩,⟨Z1851,(R (R Z6886 u16 16) u80 80),Z1851,Z1851⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z299,Z4850,Z299,Z299⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5536,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R Z2185 u108 108),Z3460⟩,⟨⟨Z500,Z4980,Z500,Z500⟩,⟨Z1414,(R Z5998 u40 40),Z1414,Z1414⟩,(R u126 (R u109 Z2361 109) 126),Z3857⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5138,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6330 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2605 113),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4295 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z768,(R Z5203 u84 84),Z768,Z768⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2734⟩,⟨⟨Z182,Z4759,Z182,Z182⟩,⟨(R u24 Z1106 24),Z5420,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1945 u40 40),(R (R Z7405 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z350 u103 103),Z4911,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1333,Z5611,Z1333,Z1333⟩,Z2241,Z3589⟩,⟨⟨Z534,Z5024,Z534,Z534⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6098 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2497 49),Z4052⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4447,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5239 u103 103),Z926,Z926⟩,⟨Z1762,(R Z6566 u64 64),Z1762,Z1762⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z247,(R Z4788 u84 84),Z247,Z247⟩,⟨(R u24 Z1154 24),(R Z5456 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1990,(R (R Z7459 u16 16) u80 80),Z1990,Z1990⟩,Z3328⟩,⟨⟨(R u1 Z408 1),(R Z4937 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5711,Z1359,Z1359⟩,(R u45 Z2297 45),Z3645⟩,⟨⟨Z558,(R Z5073 u84 84),Z558,Z558⟩,⟨(R u93 Z1496 93),Z6178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2521 113),Z4103⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4568,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z982,(R Z5286 u103 103),Z982,Z982⟩,⟨Z1822,(R Z6706 u64 64),Z1822,Z1822⟩,(R Z2996 u124 124)⟩,⟨⟨Z287,Z4820,Z287,Z287⟩,⟨(R u24 Z1204 24),Z5512,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2116 109),Z7719,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3385⟩,⟨⟨Z478,Z4960,Z478,Z478⟩,⟨Z1393,(R Z5823 u103 103),Z1393,Z1393⟩,(R u109 Z2324 109),Z3756⟩,⟨⟨Z593,Z5108,Z593,Z593⟩,⟨(R u93 Z1534 93),Z6278,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2557 113),(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4735 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1003,(R Z5340 u84 84),Z1003,Z1003⟩,⟨Z1860,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1860,Z1860⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z310,Z4854,Z310,Z310⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5554,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,Z2189,Z3467⟩,⟨⟨Z504,Z4991,Z504,Z504⟩,⟨(R u60 Z1422 60),Z6022,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u126 (R u109 Z2365 109) 126),Z3868⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5142,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2615 113),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4326,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z5216,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1729,(R Z6446 u64 64),Z1729,Z1729⟩,Z2770⟩,⟨⟨(R Z191 u84 84),(R Z4768 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,Z5426,Z1114,Z1114⟩,⟨Z1957,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1957,Z1957⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z354,Z4915,Z354,Z354⟩,⟨Z1342,Z5638,Z1342,Z1342⟩,(R u60 (R u44 Z2248 44) 60),Z3614⟩,⟨⟨Z543,Z5036,Z543,Z543⟩,⟨(R u29 Z1473 29),Z6114,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2507 113),Z4064⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u84 84),(R Z5250 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1787,Z6590,Z1787,Z1787⟩,(R u113 Z2934 113)⟩,⟨⟨Z267,Z4799,Z267,Z267⟩,⟨Z1186,Z5466,Z1186,Z1186⟩,⟨(R Z1999 u40 40),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3351⟩,⟨⟨(R u65 Z441 65),(R Z4942 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5719,Z1370,Z1370⟩,(R u45 Z2303 45),Z3675⟩,⟨⟨Z562,(R Z5081 u84 84),Z562,Z562⟩,⟨(R u29 Z1502 29),(R Z6202 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49),Z4131⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4603,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,(R Z5313 u84 84),Z988,Z988⟩,⟨(R u44 Z1832 44),(R (R Z6779 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u127 Z3037 127)⟩,⟨⟨Z291,(R Z4830 u103 103),Z291,Z291⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5521,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2138 44),Z7738,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3424⟩,⟨⟨Z489,Z4968,Z489,Z489⟩,⟨Z1401,Z5939,Z1401,Z1401⟩,(R u45 Z2330 45),Z3762⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5116,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),Z4168⟩⟩,⟨⟨⟨Z141,Z4740,Z141,Z141⟩,⟨(R u24 Z1007 24),(R (R Z5365 u84 84) u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1868 u108 108),(R (R Z7191 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z3195 126)⟩,⟨⟨Z321,Z4870,Z321,Z321⟩,⟨(R u93 Z1281 93),Z5566,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2204,Z3496⟩,⟨⟨Z508,Z5002,Z508,Z508⟩,⟨(R u60 Z1426 60),Z6038,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2386 45),Z3978⟩,⟨⟨Z696,Z5160,Z696,Z696⟩,⟨(R (R Z1629 u16 16) u64 64),Z6350,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2675 u120 120) u124 124),(R Z4260 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4276 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z722,Z5178,Z722,Z722⟩,⟨(R (R Z1657 u80 80) u88 88),Z6390,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2708 113)⟩,⟨⟨Z166,Z4745,Z166,Z166⟩,⟨(R u93 Z1076 93),(R Z5385 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1886 45),(R (R Z7298 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z332,Z4904,Z332,Z332⟩,⟨Z1304,Z5593,Z1304,Z1304⟩,Z2232,Z3564⟩,⟨⟨Z518,Z5007,Z518,Z518⟩,⟨(R u60 Z1433 60),Z6062,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u127 (R u109 Z2420 109) 127),Z4000⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4399,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5225,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,Z6526,Z1752,Z1752⟩,Z2787⟩,⟨⟨Z218,Z4774,Z218,Z218⟩,⟨(R Z1142 u88 88),Z5438,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,(R (R Z7438 u16 16) u80 80),Z1969,Z1969⟩,(R u126 Z3306 126)⟩,⟨⟨Z383,Z4925,Z383,Z383⟩,⟨Z1349,Z5658,Z1349,Z1349⟩,(R u60 (R u44 Z2254 44) 60),Z3620⟩,⟨⟨Z548,Z5059,Z548,Z548⟩,⟨(R u93 Z1486 93),Z6146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2513 113),Z4084⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4527,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z5261,Z936,Z936⟩,⟨(R Z1813 u103 103),Z6658,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u126 Z2978 126)⟩,⟨⟨Z277,(R Z4805 u103 103),Z277,Z277⟩,⟨(R Z1196 u88 88),(R Z5482 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7484 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3359⟩,⟨⟨Z459,(R Z4947 u84 84),Z459,Z459⟩,⟨Z1382,Z5732,Z1382,Z1382⟩,(R u109 Z2314 109),Z3708⟩,⟨⟨Z568,Z5095,Z568,Z568⟩,⟨(R u93 Z1527 93),(R (R Z6235 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2550 113),Z4147⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4631 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z995 24),(R Z5327 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1847,(R (R Z6791 u16 16) u80 80),Z1847,Z1847⟩,(R Z3049 u124 124)⟩,⟨⟨Z296,Z4842,Z296,Z296⟩,⟨(R u24 Z1213 24),Z5533,(R u24 Z1213 24),(R u24 Z1213 24)⟩,Z2182,Z3454⟩,⟨⟨Z497,Z4973,Z497,Z497⟩,⟨Z1409,Z5978,Z1409,Z1409⟩,(R u45 Z2338 45),Z3829⟩,⟨⟨Z618,Z5127,Z618,Z618⟩,⟨(R u93 Z1580 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2602 113),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4288 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R Z5197 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6410,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2720 113)⟩,⟨⟨Z176,Z4755,Z176,Z176⟩,⟨Z1091,(R Z5403 u84 84),Z1091,Z1091⟩,⟨(R Z1920 u103 103),(R (R Z7398 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 Z3242 127)⟩,⟨⟨Z347,Z4908,Z347,Z347⟩,⟨Z1328,Z5601,Z1328,Z1328⟩,(R Z2238 u108 108),Z3575⟩,⟨⟨Z525,(R Z5021 u103 103),Z525,Z525⟩,⟨Z1451,Z6086,Z1451,Z1451⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z4028⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4404,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,Z5230,Z894,Z894⟩,⟨Z1756,Z6546,Z1756,Z1756⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z232 65),(R Z4784 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5449,Z1146,Z1146⟩,⟨Z1974,(R (R Z7447 u16 16) u80 80),Z1974,Z1974⟩,Z3320⟩,⟨⟨(R Z402 u88 88),Z4930,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,Z5708,Z1356,Z1356⟩,(R u60 (R u44 Z2259 44) 60),Z3641⟩,⟨⟨Z555,Z5064,Z555,Z555⟩,⟨(R u93 Z1491 93),(R Z6166 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2517 113),Z4096⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z5277 u103 103),Z960,Z960⟩,⟨Z1818,Z6694,Z1818,Z1818⟩,(R u126 Z2990 126)⟩,⟨⟨Z284,Z4815,Z284,Z284⟩,⟨Z1200,Z5494,Z1200,Z1200⟩,⟨(R u45 Z2090 45),Z7584,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3375⟩,⟨⟨Z475,Z4957,Z475,Z475⟩,⟨Z1386,Z5797,Z1386,Z1386⟩,(R u109 Z2319 109),Z3735⟩,⟨⟨Z579,Z5104,Z579,Z579⟩,⟨(R u93 Z1531 93),Z6258,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2554 113),Z4155⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,(R Z5333 u84 84),Z999,Z999⟩,⟨Z1854,(R (R Z6932 u16 16) u80 80),Z1854,Z1854⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z300,(R Z4851 u103 103),Z300,Z300⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5537,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R Z2186 u108 108),Z3462⟩,⟨⟨Z501,Z4982,Z501,Z501⟩,⟨(R u60 Z1417 60),Z6006,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2362 109),Z3860⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5139,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2612 113),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4296 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),Z5211,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u56 Z2750 56)⟩,⟨⟨Z185,(R Z4760 u103 103),Z185,Z185⟩,⟨(R u24 Z1107 24),Z5421,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1948 u40 40),(R (R Z7409 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z351 u103 103),Z4912,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1335,Z5620,Z1335,Z1335⟩,(R u44 Z2243 44),Z3591⟩,⟨⟨Z536,(R Z5029 u103 103),Z536,Z536⟩,⟨(R (R Z1464 u84 84) u124 124),Z6102,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u49 Z2498 49),Z4055⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z5242,Z927,Z927⟩,⟨Z1763,(R Z6570 u40 40),Z1763,Z1763⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z261,(R Z4789 u84 84),Z261,Z261⟩,⟨(R u24 Z1155 24),Z5457,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1995,(R (R (R Z7462 u16 16) u40 40) u80 80),Z1995,Z1995⟩,Z3333⟩,⟨⟨Z429,(R Z4938 u84 84),Z429,Z429⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,(R u45 Z2299 45),Z3649⟩,⟨⟨Z559,(R Z5074 u84 84),Z559,Z559⟩,⟨(R (R u93 Z1499 93) u125 125),Z6182,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2525 49),Z4124⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4571,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z984 u84 84),(R Z5287 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1826 44),(R Z6710 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2999⟩,⟨⟨Z288,Z4826,Z288,Z288⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5514,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2121 109),Z7721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3410⟩,⟨⟨Z483,Z4961,Z483,Z483⟩,⟨Z1394,Z5838,Z1394,Z1394⟩,(R u109 Z2326 109),Z3758⟩,⟨⟨Z594,Z5109,Z594,Z594⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6282,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2558 113),Z4163⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4736,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R Z5341 u84 84),Z1004,Z1004⟩,⟨Z1863,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1863,Z1863⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z315,Z4861,Z315,Z315⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5559 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R u44 Z2197 44),Z3488⟩,⟨⟨Z505,Z4993,Z505,Z505⟩,⟨(R u60 Z1423 60),(R Z6026 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2382,Z3875⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6343 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2616 113),(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,Z5217,Z776,Z776⟩,⟨Z1735,Z6498,Z1735,Z1735⟩,(R u126 Z2777 126)⟩,⟨⟨(R Z192 u84 84),Z4769,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,Z5432,Z1128,Z1128⟩,⟨Z1962,(R (R Z7417 u16 16) u80 80),Z1962,Z1962⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u24 Z356 24),Z4916,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1343,Z5653,Z1343,Z1343⟩,(R u44 Z2249 44),Z3615⟩,⟨⟨Z544,Z5037,Z544,Z544⟩,⟨(R u29 Z1476 29),Z6118,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2509 113),Z4071⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u84 84),Z5253,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1788,Z6594,Z1788,Z1788⟩,(R u113 Z2939 113)⟩,⟨⟨Z268,Z4800,Z268,Z268⟩,⟨Z1187,Z5467,Z1187,Z1187⟩,⟨(R Z2001 u40 40),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3352⟩,⟨⟨(R u65 Z446 65),(R Z4943 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z5720,Z1374,Z1374⟩,(R u45 Z2304 45),Z3679⟩,⟨⟨Z563,(R Z5083 u84 84),Z563,Z563⟩,⟨(R u29 Z1503 29),Z6210,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49),Z4139⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4623 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z990 24),(R Z5314 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1833 44),(R (R Z6780 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u127 Z3038 127)⟩,⟨⟨Z292,Z4831,Z292,Z292⟩,⟨(R u24 Z1209 24),Z5525,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u44 Z2150 44),Z3427⟩,⟨⟨Z491,Z4969,Z491,Z491⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,(R u45 Z2331 45),Z3763⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5118,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2587 49),Z4171⟩⟩,⟨⟨⟨Z162,Z4741,Z162,Z162⟩,⟨(R u24 Z1008 24),(R Z5366 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1869 u108 108),(R (R Z7200 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z3197 126)⟩,⟨⟨Z323,(R Z4876 u103 103),Z323,Z323⟩,⟨(R u93 Z1286 93),Z5567,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2209,Z3498⟩,⟨⟨Z509,Z5003,Z509,Z509⟩,⟨(R u60 Z1428 60),(R (R Z6042 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2393 45),Z3980⟩,⟨⟨(R Z718 u80 80),(R Z5165 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6362,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4265 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21231 ok21231)
