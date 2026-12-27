import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33027 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224653501) (lf 1153011674090078222) (lf 155655)) (node (lf 1269899) (lf 1080958479508570156) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 819740899725983772) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 1008918473160097856) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760533807327459983364) (lf 3162407) (lf 129755660517446) (lf 79791760533807327459983364)) (node (lf 8486322024707362447522) (lf 1080976071694614604) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 918821190502973470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 1130493675550572552) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961376916589078724614) (lf 3440993) (lf 1153056757691367492) (lf 9961376916589078724614)) (node (lf 8707709974640019669132) (lf 95667175669776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 117659019165736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712109) (lf 15973179502) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 47830836387863) (lf 89620398899224) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 819738699360550936) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 9298077843139431333934) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 1152999579059339272) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 872488965) (lf 3195139) (lf 101165136543766) (lf 872488965)) (node (lf 10551960965571011592206) (lf 13087653934) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516139) (lf 7896125283639350624284) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 16912449600) (lf 14832738461) (lf 14832738461))) (node (node (lf 7379454317793767399556) (lf 3522869) (lf 130857722298476) (lf 7379454317793767399556)) (node (lf 10920940896786378424328) (lf 15033720928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 55531042086981) (lf 1008893184392724510) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 9395462156) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3244397) (lf 1153056760107286632) (lf 1187857)) (node (lf 96218744414351) (lf 1134986279256588304) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153036) (lf 7527091331768779194412) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091621) (lf 1130504672546062372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171548823) (lf 900827138327379996) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 10201235480) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 98961684168756) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 972867688592605192) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 127554355527716) (lf 13221601413)) (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 8855193846986918133790) (lf 2056371) (lf 2056371)) (node (lf 193520556818524) (lf 8855401037858544992332) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42333143965709) (lf 3178821) (lf 1153049058962374692) (lf 42333143965709)) (node (lf 8560118005452542083208) (lf 6715299469142098378768) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736550504384708614) (lf 9297933724652820332584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 1130493676355878932) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 131953073684624) (lf 138548129792016) (lf 131953073684624) (lf 131953073684624)) (node (lf 1958111) (lf 9298077842039919706156) (lf 1958111) (lf 1958111)) (node (lf 62129856897071) (lf 138003206307896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 819744752982736926) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 6420223628153316507676) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509721) (lf 12080283700) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 1153055654153191432) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 108863999754296) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1335360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 8264925058224903012382) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 16912449620) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3391821) (lf 1153049060304551992) (lf 112710479093893)) (node (lf 59927477723173) (lf 711647910256951312) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 918826688061112360) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 16845684774) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190675) (lf 918841536031588368) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 6641602569237720039448) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974417) (lf 7896026214343152943150) (lf 1974417) (lf 1974417)) (node (lf 16175194349) (lf 134154915373172) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715094446217) (lf 900812289283219496) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 94568469331996) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 8265060179407863906358) (lf 778267) (lf 778267)) (node (lf 206716105818168) (lf 972868788372684812) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1204357) (lf 9445872513900345000124) (lf 101165002326036) (lf 1204357)) (node (lf 10478164998020038606868) (lf 11544059948) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 833265998702641304) (lf 918820090991345692) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402717) (lf 123151745450048) (lf 8389402717) (lf 8389402717))) (node (node (lf 84122371432583) (lf 3309863) (lf 17181491270) (lf 84122371432583)) (node (lf 1384489) (lf 13691805772) (lf 1384489) (lf 1384489)) (node (lf 175926223028280) (lf 1080950779504230430) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 1130511267736879112) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3539297) (lf 1153049061244076102) (lf 9731956875)) (node (lf 34637770711055) (lf 8264952072126085890064) (lf 34637770711055) (lf 34637770711055)) (node (lf 12175328511995280900106) (lf 783720897457799212) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 16846323828) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836371463) (lf 10200834072) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025301) (lf 83568521379864) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 11677630510) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 90169080578056) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 130851950936086) (lf 1409392645)) (node (lf 855771350710796430) (lf 98966985932852) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558540946620442) (lf 1080949679992766492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1080973869248577608) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3277113) (lf 134156391448686) (lf 13624254603)) (node (lf 12416524455) (lf 16107462768) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943859833552900) (lf 8855401012569777553438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1130494775330652172) (lf 7047274535) (lf 7047274535))) (node (node (lf 149534722326536) (lf 3342703) (lf 149534722326536) (lf 149534722326536)) (node (lf 11745468585) (lf 109960827043856) (lf 11745468585) (lf 11745468585)) (node (lf 14832738501) (lf 9297978762848117375020) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590605) (lf 828753601303609382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488019) (lf 1008892084880695324) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633258023) (lf 9298167903037351002136) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 12080119860) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 1153012773199069192) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1105927) (lf 3490065) (lf 135250937036836) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 13087719478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 774706001621647390) (lf 1548349) (lf 1548349)) (node (lf 15101321433) (lf 9298167931624653324364) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217805837) (lf 3293509) (lf 1153029267886997542) (lf 42334217805837)) (node (lf 7181017131) (lf 6346382602065745772560) (lf 7181017131) (lf 7181017131)) (node (lf 15503909063) (lf 9297942731852075089960) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 138003206012948) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 702645110390882328) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 1135001672419541036) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 1130512371275055172) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759285257) (lf 1134993975837745182) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 8264898035527627112476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905540248) (lf 9298239976024551850036) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135805189939383) (lf 90169349013516) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 130854232637496) (lf 11208351879)) (node (lf 56628540203047) (lf 918844288233209928) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091037) (lf 810734798640676894) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 131955757547606) (lf 1990887) (lf 1990887))) (node (node (lf 7526974222789667537028) (lf 3539277) (lf 1153056756886061112) (lf 7526974222789667537028)) (node (lf 11068532857727317475340) (lf 86871082516496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512009) (lf 1134999473396121640) (lf 13490512009) (lf 13490512009)) (node (lf 8855486620552901755048) (lf 16845832248) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516071190661) (lf 1134996725959720976) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 94568200896536) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101173905) (lf 918829986595995694) (lf 15101173905) (lf 15101173905)) (node (lf 1974511) (lf 1130533264412213352) (lf 1974511) (lf 1974511))) (node (node (lf 828746454143238280) (lf 1080956280485314600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655833) (lf 783712102706954268) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 9298167919530025418806) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 82472901722126) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204359) (lf 141304157569248) (lf 129752305074196) (lf 1204359)) (node (lf 121506572181645) (lf 819750800632234030) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717040758936) (lf 1134992876326354972) (lf 101717040758936) (lf 101717040758936)) (node (lf 6241820701) (lf 1008923970718318656) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3391789) (lf 16376332404) (lf 110511187370117)) (node (lf 31338833174537) (lf 138546787287107) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 9298059819944828796958) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 138003205914632) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3342691) (lf 1108013066178445416) (lf 96217938911371)) (node (lf 11745452175) (lf 819734302656217104) (lf 11745452175) (lf 11745452175)) (node (lf 1663115) (lf 95669054717996) (lf 1663115) (lf 1663115)) (node (lf 110016824881924623630630956) (lf 16846340214) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 84023517546408279848181778) (lf 734173611149213724) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702322458773) (lf 900803493995544600) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 123156980039726) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 7305658333195195957270) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 1135006073083625524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 123155772080156) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 9298167929425630068808) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3350935) (lf 17181868148) (lf 1155085)) (node (lf 128105521160359) (lf 16912769148) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 123155906297886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 140754333827084) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956873) (lf 3482023) (lf 9731956873) (lf 9731956873)) (node (lf 16174669993) (lf 112159850332176) (lf 16174669993) (lf 16174669993)) (node (lf 130305886822541) (lf 963864884029161516) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 138003206160422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 6346391615862070296604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 109963242962996) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908754100) (lf 1153029265873731592) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 14496874534) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 117653516058659) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389140541) (lf 8264916051025648255006) (lf 8389140541) (lf 8389140541)) (node (lf 17248821465) (lf 1008923970718318676) (lf 17248821465) (lf 17248821465))) (node (node (lf 95118293049483) (lf 3227975) (lf 1153051258119880742) (lf 95118293049483)) (node (lf 11611234443) (lf 702640712344371216) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 8264952085320225423400) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 1130494776001740822) (lf 7047274537) (lf 7047274537))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 711652308303462424) (lf 12282405043) (lf 12282405043)) (node (lf 1843405) (lf 117659287601196) (lf 1843405) (lf 1843405)) (node (lf 16040911023) (lf 1130537660042870852) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261038683667218440) (lf 13087522846) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361651826838) (lf 6420241642551826022428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866572952) (lf 918834384642506806) (lf 123159866572952) (lf 123159866572952)) (node (lf 1112522164304265398) (lf 14496661516) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7305658333200028598407) (lf 3473695) (lf 108864805060676) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 1135017068199903304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592287) (lf 8855247890182446678046) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 138553498501216) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582788) (lf 3539285) (lf 1062968272469459012) (lf 7527046286980976582788)) (node (lf 11611234445) (lf 92368640737296) (lf 11611234445) (lf 11611234445)) (node (lf 15638012101) (lf 8855337967672552390696) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 16845946950) (lf 7449976939) (lf 7449976939))) (node (node (lf 810733705035423890) (lf 13087408144) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568025198314593337380) (lf 95667712540696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069563076752) (lf 11677466670) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17248952557) (lf 140754334613612) (lf 17248952557) (lf 17248952557))) (node (node (lf 972878684850667656) (lf 810742501865848876) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339638497305) (lf 95667980976156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 918844280247222336) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 101164599672846) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335435) (lf 17248944352) (lf 17181081620) (lf 1335435)) (node (lf 990895282651873420) (lf 1008901984982138926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 8855337961075482624028) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1135030259721961536) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3522861) (lf 130857453863016) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 1597524) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 8265060166213724373022) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1130537656016338952) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3309929) (lf 140753864687732) (lf 10671480967)) (node (lf 16040452263) (lf 918813493921579024) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 8855247897879028072492) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623227781164) (lf 2097403) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 100615582834835) (lf 810737553593761820) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 7896125281440327368728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 8264961099116549947444) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415253) (lf 130851011411976) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 91270471270436) (lf 11074084997)) (node (lf 352291) (lf 13087703092) (lf 352291) (lf 352291)) (node (lf 1564827) (lf 6420223629252828135454) (lf 1564827) (lf 1564827)) (node (lf 1826975) (lf 963882476215369804) (lf 1826975) (lf 1826975))) (node (node (lf 24740957888523) (lf 3473729) (lf 1153022670682914852) (lf 24740957888523)) (node (lf 12416524425) (lf 5829855753602429288464) (lf 12416524425) (lf 12416524425)) (node (lf 12027736550504451858498) (lf 6715389554328785485864) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 1130512367651176462) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187981) (lf 3277173) (lf 1187981) (lf 1187981)) (node (lf 16174620817) (lf 117657408552976) (lf 16174620817) (lf 16174620817)) (node (lf 1663119) (lf 109962706092076) (lf 1663119) (lf 1663119)) (node (lf 9298226494919463764140) (lf 140754334040102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551489900690) (lf 756694358199435294) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091735) (lf 8855148809891132719132) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076770979996205891734) (lf 9298077846437966217268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 140751984984072) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 134151559610406) (lf 2617434119)) (node (lf 125906229502117) (lf 123158389325888) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 783713200876404766) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1080987063388209236) (lf 876647) (lf 876647))) (node (node (lf 95117487743109) (lf 3408201) (lf 1044953873154637880) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 6198817656675055681552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477237857281687620) (lf 8264961092519480180776) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129453998121) (lf 138003206029334) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 7379454317788934766616) (lf 16308953267) (lf 16308953267)) (node (lf 1974473) (lf 131952938975276) (lf 1974473) (lf 1974473)) (node (lf 1657386792662171752) (lf 1130531063107223622) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 119307280507029) (lf 810740302842593320) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813353) (lf 774704903452196892) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007709) (lf 12214337590) (lf 1007709) (lf 1007709)) (node (lf 7986815033) (lf 134149814779916) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 22541666230281) (lf 3227941) (lf 135253084520516) (lf 22541666230281)) (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7527091324072197799966) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1130484879457419272) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 3391835) (lf 1153049061109858372) (lf 17043571204103)) (node (lf 11611185293) (lf 774698306382430224) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 8265060171711282511912) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 16846225512) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 810737553325326360) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 7527082313574408159256) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 109962840309806) (lf 5704933395) (lf 5704933395)) (node (lf 1974505) (lf 140754334695542) (lf 1974505) (lf 1974505))) (node (node (lf 221203) (lf 94568939421740) (lf 221203) (lf 221203)) (node (lf 4362543145) (lf 8264952078723155656732) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 1135017065582231616) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675216444) (lf 130851414065166) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 1153022669206519822) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 1135001675037114412) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 8264961085922410414108) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1135019264605519936) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 130855172161606) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 1135019267223158860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 86867056263198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130494775062216712) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 1044953874094161990) (lf 9961448974183116652550)) (node (lf 1433647) (lf 810727102059282448) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 123156577386536) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 15972917358) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 30238247673863) (lf 1008913529116033048) (lf 30238247673863) (lf 30238247673863)) (node (lf 103916265447573) (lf 8264961083723387158552) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 112161863598126) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 81372987424776) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 108861718052886) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 819754099167117364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516123) (lf 8265060165114212745244) (lf 516123) (lf 516123)) (node (lf 16980353181) (lf 918844280784126024) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 3359031) (lf 134156257230956) (lf 1006739467)) (node (lf 11342766245) (lf 15033172035) (lf 11342766245) (lf 11342766245)) (node (lf 46734412128261) (lf 1080950779504394270) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 10403020812) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3162479) (lf 1153055660864077932) (lf 9346855575561)) (node (lf 131403384971431) (lf 9664200720) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601103884) (lf 819749695819005996) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057823917) (lf 1130531060825522212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615582834823) (lf 918823944650850332) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 8855401009271242670104) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1008905279020466228) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 1153011673687425032) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 129753378816036) (lf 11074183301)) (node (lf 1466531) (lf 1135007172595253302) (lf 1466531) (lf 1466531)) (node (lf 2056363) (lf 92369580261406) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 9298122895628379537484) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42334217707533) (lf 3195205) (lf 1153055656032239652) (lf 42334217707533)) (node (lf 1400875) (lf 7379382255796850196496) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 94569274638376) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 1130494775867523092) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 131953073651856) (lf 6420169582758764707864) (lf 131953073651856) (lf 131953073651856)) (node (lf 1826959) (lf 112161729380396) (lf 1826959) (lf 1826959)) (node (lf 1648379043718709350) (lf 1130537659237564472) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 13745439023113) (lf 89620801388574) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 6715371533333206204444) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441666201) (lf 117659824472116) (lf 119311441666201) (lf 119311441666201)) (node (lf 65427854778423) (lf 1153056753664835592) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 14497022008) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 548928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 8855220868584682405918) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 9298167937122211463254) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3440973) (lf 1153051259327840312) (lf 112711552835717)) (node (lf 59926403915789) (lf 711647911599128592) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 92364614402088) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 12348489755) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516339626131) (lf 89619862028304) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 774702704428941336) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101173961) (lf 8264961095818015064110) (lf 15101173961) (lf 15101173961)) (node (lf 16175194345) (lf 138005085618292) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307280490633) (lf 900827139132686376) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543159) (lf 6715398554930970476572) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 112162400469046) (lf 680011) (lf 680011)) (node (lf 206716105719864) (lf 972885281047347212) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 1335429) (lf 9445872513899808129212) (lf 108861583835156) (lf 1335429)) (node (lf 10478164998020038606860) (lf 11543273516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 85767544635420) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321693) (lf 131948912214080) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325703) (lf 3326247) (lf 15571026024) (lf 92919001325703)) (node (lf 31338833174565) (lf 123156241842260) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223011896) (lf 1134993975837982750) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564517) (lf 891797947497889800) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3162467) (lf 1153051260267364422) (lf 87420906365063)) (node (lf 61026049777679) (lf 9297969740255699828752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 7895990184446622285868) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 16509747227) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 10939990040) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 963853888912883736) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 8855401021365870575662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880275) (lf 91268592222216) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 134150485868566) (lf 2483134469)) (node (lf 999886538786652302) (lf 107214463991860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 1134992876326518812) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1135017065582329928) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476787339) (lf 3359035) (lf 135255903092846) (lf 11476787339)) (node (lf 11342766217) (lf 16107044931) (lf 11342766217) (lf 11342766217)) (node (lf 125907840311429) (lf 9298122870339612098590) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986864231) (lf 118757658820620) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 3375473) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745468561) (lf 918813494458548240) (lf 11745468561) (lf 11745468561)) (node (lf 15906480325) (lf 100067101294636) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590573) (lf 1130504672680280102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532435) (lf 1008895937198424092) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633258007) (lf 123155503644696) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 900818887158333492) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 972878683709046792) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 17181212708) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 109962102112320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 7527046288075924013086) (lf 4362575925) (lf 4362575925)) (node (lf 17248821471) (lf 123158993305676) (lf 17248821471) (lf 17248821471))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 1153030367398641702) (lf 81000834017446539126980612)) (node (lf 7181033515) (lf 6641530507245635469328) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 95668786282536) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 8264843990133075312664) (lf 3557187603) (lf 3557187603)) (node (lf 14966907023) (lf 11543412780) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 118760410406980) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330428896601853558792) (lf 10603487262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 8855193845887406506012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 131953475846196) (lf 123159866687640) (lf 123159866687640)) (node (lf 135805928259798) (lf 91268860657676) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 134152767569976) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 1080973869248479267) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 7527082316872943042590) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 138552827412566) (lf 1892547) (lf 1892547))) (node (node (lf 7527046280383705464964) (lf 3391829) (lf 972886384317087812) (lf 7527046280383705464964)) (node (lf 11068532865973856059404) (lf 6715371526736136437776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 11274813480) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 13154607172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626117) (lf 9663963152) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 7379481339386699038744) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174915729) (lf 95663149285422) (lf 16174915729) (lf 16174915729)) (node (lf 141303419347177) (lf 1130537662458789992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972861642219094152) (lf 1134999476013858856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 7895990175650529263644) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 123157516910646) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 1153003977508569102) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335431) (lf 17249042672) (lf 130851816718356) (lf 1335431)) (node (lf 846763051944411276) (lf 95668450885678) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716906541208) (lf 10469507100) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369933) (lf 1135024762163740736) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001391241) (lf 3440941) (lf 16510550134) (lf 92919001391241)) (node (lf 57728185999399) (lf 138551552344148) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 109961766567966) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1130531058946473992) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3424615) (lf 140753059381352) (lf 10671480971)) (node (lf 16040452267) (lf 8264961079325340647440) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 810742495222071340) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 2097179) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84023517546404981246148614) (lf 756694358065217564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 8265042148516679974936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 138550143057966) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 14496628744) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 972878684648570902) (lf 4630814725)) (node (lf 1335331) (lf 1135014320561684532) (lf 1335331) (lf 1335331)) (node (lf 2056381) (lf 9298239962830412316700) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 123158724870216) (lf 15101321375) (lf 15101321375))) (node (node (lf 15944059559947) (lf 3375425) (lf 17181884534) (lf 15944059559947)) (node (lf 12416524453) (lf 16912449603) (lf 12416524453) (lf 12416524453)) (node (lf 1026930679425286276) (lf 9298239963929923944478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 10403037198) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187983) (lf 3506545) (lf 1187983) (lf 1187983)) (node (lf 16174669969) (lf 1008885487811330064) (lf 16174669969) (lf 16174669969)) (node (lf 8707854107422429315212) (lf 1008900880973955116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 1130531060959739942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145159) (lf 10940022812) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 6420178592157042720796) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 7896125296833490157620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706416615604) (lf 972886380290555912) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1543626759) (lf 3277077) (lf 127554489745446) (lf 1543626759)) (node (lf 99517413531813) (lf 123151745286179) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 9297933719155262193694) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 1080981565829988436) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479093899) (lf 3260743) (lf 1153055656166457382) (lf 112710479093899)) (node (lf 15772000427) (lf 8264843985735028801552) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 9297969753449839362088) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161893) (lf 1130511268676403222) (lf 7584161893) (lf 7584161893))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 7895918115857467949080) (lf 12148170899) (lf 12148170899)) (node (lf 1974477) (lf 8855446056262632734764) (lf 1974477) (lf 1974477)) (node (lf 1080995317913796782) (lf 1130538759554515012) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1261038683667202056) (lf 774711505823563816) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 100061195796534) (lf 778333) (lf 778333)) (node (lf 135805122822326) (lf 127552744914956) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1122313) (lf 3522847) (lf 14497120324) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1135017070347386952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 9297969747952281223198) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 138554572243056) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3359063) (lf 1098997069488488516) (lf 1171471)) (node (lf 15906218155) (lf 6641602564839673528336) (lf 15906218155) (lf 15906218155)) (node (lf 13490495625) (lf 9298059825442386935848) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261412394) (lf 1769627) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 810731505810817156) (lf 734172511369134104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 6715425574329711493144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 7527172397661583638574) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 1130537662861443182) (lf 1974509) (lf 1974509))) (node (node (lf 972878684850651272) (lf 819749701120606252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825639465) (lf 810733699129049116) (lf 3825639465) (lf 3825639465)) (node (lf 1827019) (lf 109956800512064) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 108861181181966) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335443) (lf 141304157569248) (lf 1062968269248233492) (lf 1335443)) (node (lf 8117414155484147122316) (lf 1080959579020197934) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 9298059818845317169180) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 15033172032) (lf 16980386013) (lf 16980386013))) (node (node (lf 7379454313395251101828) (lf 3359023) (lf 134155988795496) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 14362632278) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 9298077834343338311710) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1130538755527983112) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3359083) (lf 140753998905462) (lf 11745222791)) (node (lf 12819226767) (lf 79170474868752) (lf 12819226767) (lf 12819226767)) (node (lf 12249124504285601153092) (lf 9297969755648862617644) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091627) (lf 747687708499165220) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118207768879251) (lf 819744752848519196) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 8265060162915189489688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 100067638165556) (lf 135804250415315) (lf 135804250415315)) (node (lf 64329148440629) (lf 134149546344456) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 101166076067876) (lf 13221568645)) (node (lf 417827) (lf 100066497396790) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 6715371534432717832222) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1008918473160163404) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932939) (lf 3506497) (lf 1153029267752779812) (lf 42333143932939)) (node (lf 15637881001) (lf 6198790635077291409424) (lf 15637881001) (lf 15637881001)) (node (lf 12027664485213765386246) (lf 774711499179786280) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 118757658837006) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 95669055717520) (lf 9298167898639304491024) (lf 95669055717520) (lf 95669055717520)) (node (lf 1827015) (lf 918828887621337132) (lf 1827015) (lf 1827015)) (node (lf 9298240007367613317292) (lf 1130511270958104632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 9297870667660967264284) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 112162266251316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896983) (lf 1153049057083326472) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 135251071254566) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 131952334995520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107757) (lf 7527055295275178770462) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1135030259721961556) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3424585) (lf 1098997068683182136) (lf 95118293082253)) (node (lf 1417261) (lf 6420178585559972954128) (lf 1417261) (lf 1417261)) (node (lf 1477237857281671176) (lf 8855256902879259574312) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7047028777) (lf 11007123492) (lf 7047028777) (lf 7047028777))) (node (node (lf 83417800140907063963435012) (lf 131952334995523) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929043885775664726162) (lf 7895963151853741735960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1646737) (lf 138550008840236) (lf 1646737) (lf 1646737)) (node (lf 202317723713644) (lf 140754334302278) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 101715094462601) (lf 819747502097350696) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 7895981168451274506268) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 8265042165009354391606) (lf 778323) (lf 778323)) (node (lf 7852597305) (lf 135249326424076) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 17181474884) (lf 40133852274697)) (node (lf 127005875364007) (lf 112161125466188) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 8264961087021922041886) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 1130485978969063432) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226311) (lf 3318163) (lf 1153051260133146692) (lf 25839664226311)) (node (lf 15906218149) (lf 9297933711458680799248) (lf 15906218149) (lf 15906218149)) (node (lf 15638143177) (lf 112161460944936) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 15838961772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238247673875) (lf 819744752580083736) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025331) (lf 8264952076524132401176) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 918829987132964910) (lf 16309215443) (lf 16309215443)) (node (lf 2105585) (lf 76974940848136) (lf 2105585) (lf 2105585))) (node (node (lf 1286299) (lf 963864889196724268) (lf 1286299) (lf 1286299)) (node (lf 4362543129) (lf 9297969746852769595420) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 13422362688) (lf 2056403) (lf 2056403)) (node (lf 14020088513050138345532) (lf 134149948997646) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 1106053) (lf 9445872513900345131228) (lf 140751985033230) (lf 1106053)) (node (lf 10478020865789331144716) (lf 1135001672419401772) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 100066027552796) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 13690830912) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869319544422404) (lf 3227943) (lf 134153707094086) (lf 79791760605869319544422404)) (node (lf 8486322021408760414342) (lf 13691543628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 963857187447767070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 1130504670667014152) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 1098997069622706246) (lf 9961448981879698046982)) (node (lf 25841409253391) (lf 7527082309176361648144) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 131952670539816) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 16846274670) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832447000599) (lf 1080953530968047640) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 100065759117336) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 1008901980485746734) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577896691) (lf 6124994647185017716744) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 14496743446) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 98966985769012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007679) (lf 112160655638556) (lf 1007679) (lf 1007679)) (node (lf 1135030266232406172) (lf 9298077857433082495048) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 9597722763) (lf 3424567) (lf 135255768875116) (lf 9597722763)) (node (lf 101716168335525) (lf 15033983072) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 1134993975838146590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 9396248588) (lf 7449944167) (lf 7449944167))) (node (node (lf 149534722342924) (lf 3211631) (lf 1153056760912593012) (lf 149534722342924)) (node (lf 131403384938639) (lf 900799095949033488) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 7896026213243641315372) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091597) (lf 1130537657895387172) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118207768879239) (lf 89620667334684) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 117657945423896) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 1080962874132135988) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329169461) (lf 7305658325498614562824) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 130852890460196) (lf 13221666949)) (node (lf 1351717) (lf 12215148598) (lf 1351717) (lf 1351717)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 23623114846) (lf 117661435084876) (lf 23623114846) (lf 23623114846))) (node (node (lf 24740957888517) (lf 3227973) (lf 972878685722312742) (lf 24740957888517)) (node (lf 3154485291) (lf 684626313834856464) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 6715398561528040243240) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 1130504671472320532) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 131952939434128) (lf 702645109048705048) (lf 131952939434128) (lf 131952939434128)) (node (lf 1958031) (lf 963864884029325356) (lf 1958031) (lf 1958031)) (node (lf 13503521126143666995246) (lf 140754334187576) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301653) (lf 918823944785068062) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418967) (lf 756690503600504860) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622395033) (lf 9298167918430513791028) (lf 123709622395033) (lf 123709622395033)) (node (lf 13798700558169410289718) (lf 78074720927756) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 127555697705016) (lf 13355786375)) (node (lf 1368103) (lf 1597504) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 9297942726354516951070) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 123159664394326) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3457357) (lf 1153052358839484472) (lf 112711552966797)) (node (lf 11068316684945203691532) (lf 8264852992934283558928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14564270279) (lf 1008898681950699560) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 12349300792) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321931657349) (lf 1008913528579162128) (lf 86321931657349) (lf 86321931657349)) (node (lf 33538930286629) (lf 7895981166252251250712) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174915785) (lf 100067235512366) (lf 16174915785) (lf 16174915785)) (node (lf 17248952559) (lf 138005219836022) (lf 17248952559) (lf 17248952559))) (node (node (lf 119309428007061) (lf 918826693899681832) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 783712101364776988) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 12214501430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 206715971502136) (lf 1108004264985149452) (lf 206715971502136) (lf 206715971502136))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 14496727060) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717040857240) (lf 1008892084880932892) (lf 101717040857240) (lf 101717040857240)) (node (lf 6241820749) (lf 138546787287104) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370119) (lf 3457321) (lf 15839461484) (lf 110511187370119)) (node (lf 22542605918217) (lf 123158389325908) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 10603724830) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130512367248523272) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938927759) (lf 3195235) (lf 1153055658313941062) (lf 96217938927759)) (node (lf 11142328850567594852366) (lf 98965710602256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 8264925065921484406828) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 16510050422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84022336846697872777953286) (lf 10201096216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702859460773) (lf 1008889885857677336) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509764628) (lf 117659421818926) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880243) (lf 101164197019656) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 135249997512726) (lf 4630618117)) (node (lf 999903581552459926) (lf 1008905283517022260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548467) (lf 10469670940) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 13422461000) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624500363) (lf 3391803) (lf 17181818990) (lf 13624500363)) (node (lf 15637749927) (lf 16107724912) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649893058) (lf 117658348077086) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 138003205947404) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956877) (lf 3408241) (lf 9731956877) (lf 9731956877)) (node (lf 16174669997) (lf 8265060158517142978576) (lf 16174669997) (lf 16174669997)) (node (lf 13758931085) (lf 918828887084367916) (lf 13758931085) (lf 13758931085)) (node (lf 130307497500845) (lf 1130511269750145062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488007) (lf 1008892084880957468) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 131951596797976) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 8265042163909842763828) (lf 135804116164759) (lf 135804116164759)) (node (lf 138554908754148) (lf 1153022668803866632) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1543577607) (lf 3391763) (lf 101166210285606) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 112161125400640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 774706002963824670) (lf 4362575917) (lf 4362575917)) (node (lf 15101305049) (lf 131955086458956) (lf 15101305049) (lf 15101305049))) (node (node (lf 86321394720907) (lf 3162439) (lf 1044953871946678310) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 702640711002193936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 810740296198815784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130537656821645332) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 7717953587) (lf 85772107743256) (lf 7717953587) (lf 7717953587)) (node (lf 1071978770662473870) (lf 8855401020266358947884) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 138003206406212) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261021641035644936) (lf 10940039198) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 9297915703657241051164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 138550545711156) (lf 119311374549144) (lf 119311374549144)) (node (lf 135805928259766) (lf 101164465455116) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 135252279214136) (lf 13355901063)) (node (lf 88859811120685952419553314) (lf 1080973872671359048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592311) (lf 810734799982854174) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 9298240000213807661152) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582794) (lf 3424597) (lf 1153030369411907652) (lf 7527046286980976582794)) (node (lf 11068532865973856010252) (lf 756683906530738192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125705) (lf 900812290088566824) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110232232) (lf 16845930564) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6641530511650192507012) (lf 10939924496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 8264925054926368129048) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101141137) (lf 1008901980485582894) (lf 15101141137) (lf 15101141137)) (node (lf 16175177961) (lf 140753058881640) (lf 16175177961) (lf 16175177961))) (node (node (lf 972878684850667668) (lf 11275624488) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 8264925057125391384604) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 131953610063926) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 90169483231246) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597575) (lf 17249042656) (lf 134150351650836) (lf 1597575)) (node (lf 990878240020267148) (lf 918829992434565166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 7527172387765978988572) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 14362001472) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3457325) (lf 2097368) (lf 110512261243017)) (node (lf 57727112241161) (lf 1335380) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 918821191039942686) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130533257969762312) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222795) (lf 3178857) (lf 140753327816812) (lf 11745222795)) (node (lf 12819226791) (lf 100065222246416) (lf 12819226791) (lf 12819226791)) (node (lf 59928551710789) (lf 7527082324569524437036) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630434348) (lf 2097307) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 84023517546408279848181766) (lf 774708756574732316) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 109961363914776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 819754092523339828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852679253) (lf 127552476479496) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 140751985098774) (lf 9463472261)) (node (lf 303139) (lf 12080930868) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 131951865233436) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 131954818023496) (lf 1827031) (lf 1827031))) (node (node (lf 24740152582155) (lf 3408193) (lf 972868789983297572) (lf 24740152582155)) (node (lf 11342749833) (lf 16913031292) (lf 11342749833) (lf 11342749833)) (node (lf 1026932878448541828) (lf 131951999451166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 1130494775464869902) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (node (lf 11611218065) (lf 1134986279256752144) (lf 11611218065) (lf 11611218065)) (node (lf 1663175) (lf 1135001672419377196) (lf 1663175) (lf 1663175)) (node (lf 8855504637150434525356) (lf 1130537658029604902) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6715326495144419672198) (lf 10469531676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669491) (lf 711654507326717980) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 8265060178308352278580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 1153030365385375752) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617368583) (lf 3162391) (lf 129753513033766) (lf 2617368583)) (node (lf 99517145063557) (lf 123156241842240) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 94568603549726) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1135024762163740756) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3293511) (lf 1153029269094957112) (lf 112711552835723)) (node (lf 11745452171) (lf 9297861653864642740240) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 98967321215016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 1130512368188047382) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 8264852997332330070040) (lf 16308936883) (lf 16308936883)) (node (lf 1679505) (lf 9298167914032467279916) (lf 1679505) (lf 1679505)) (node (lf 1974385) (lf 140754334285892) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 783718697226534947) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 774704902110019612) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1008906378532094006) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 129751768203276) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 127556503011396) (lf 13745036271623)) (node (lf 100617059377319) (lf 13423108168) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 98966650126366) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1130480481410842632) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204107) (lf 3424599) (lf 140751985475652) (lf 17043571204107)) (node (lf 130303739125901) (lf 6715389541134645952528) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 109962437656616) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 2056408) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733704834072708) (lf 756694357796782104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93091568025198314593222676) (lf 810731500105793560) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 8265042160611307880494) (lf 5839167571) (lf 5839167571)) (node (lf 17248952553) (lf 1130538762775740532) (lf 17248952553) (lf 17248952553))) (node (node (lf 237595) (lf 94568939257900) (lf 237595) (lf 237595)) (node (lf 3825639449) (lf 7379508363183486566428) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 963880277192015936) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347548) (lf 14496677902) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1098997066267262996) (lf 7158066364012550996100)) (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 109961632350236) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 1135039055815114816) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 135255500439656) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 14362001475) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 112160789856286) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 140747891343368) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745353871) (lf 3178861) (lf 1153051262549065832) (lf 11745353871)) (node (lf 16040583343) (lf 1008885487811166224) (lf 16040583343) (lf 16040583343)) (node (lf 12249052438445024641036) (lf 98967589650476) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132507057873069) (lf 1130494776941264932) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301511) (lf 89620667170844) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 112160387203096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 900818886352961588) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 135249057988616) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 108862657576996) (lf 10000375941)) (node (lf 1351843) (lf 918834390481076278) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 756691603112132638) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 1135019264605585484) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 24740152582149) (lf 3522881) (lf 1044953871812460580) (lf 24740152582149)) (node (lf 15637749897) (lf 6346364587667236257808) (lf 15637749897) (lf 15637749897)) (node (lf 12027736542807803314182) (lf 7379472340983537303592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 1130537656418992142) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3277175) (lf 1543675923) (lf 1543675923)) (node (lf 131953073684648) (lf 123154966773776) (lf 131953073684648) (lf 131953073684648)) (node (lf 1958087) (lf 7896125292435443646508) (lf 1958087) (lf 1958087)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900678) (lf 783715955963707422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 86871887822876) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1008905279020630068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 1153051256106614792) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 17181229094) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 138549404860480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107741) (lf 783713202218582046) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 15033172052) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3457353) (lf 1108004267937939512) (lf 112710479126669)) (node (lf 24741897609229) (lf 6641539514444890226704) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 100066832859176) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 16845668388) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 83418980840614172431630340) (lf 774698303698001936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 8264898033328603856920) (lf 1482805) (lf 1482805)) (node (lf 1974497) (lf 8264952088618760306734) (lf 1974497) (lf 1974497)) (node (lf 202317723713640) (lf 127557845606504) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 119307280507017) (lf 92369916002344) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 8264916049926136627228) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 109963377180726) (lf 778315) (lf 778315)) (node (lf 206716105818216) (lf 17181016076) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 14497136710) (lf 40134926016521)) (node (lf 127005875298439) (lf 112163272949836) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819226783) (lf 100066161770526) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 10402988040) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603766799) (lf 3375457) (lf 1153052359644790852) (lf 25840603766799)) (node (lf 12684992653) (lf 94567664025616) (lf 12684992653) (lf 12684992653)) (node (lf 14564270217) (lf 1134999473396285480) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 16846258284) (lf 1941613) (lf 1941613))) (node (node (lf 47830433718291) (lf 89620398735384) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702322573477) (lf 9297969744653746339864) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 7896125293534955274286) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 972854494452875272) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 1008900885470511148) (lf 1302683) (lf 1302683)) (node (lf 3825541145) (lf 98966515908636) (lf 3825541145) (lf 3825541145)) (node (lf 1728667) (lf 112155823800384) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 135249460641806) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 1138821) (lf 9445872513900345131196) (lf 91269397528596) (lf 1138821)) (node (lf 10478164980977407000588) (lf 11543085091) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101716973658265) (lf 900805692213428252) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321741) (lf 117653516222528) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209030) (lf 3260711) (lf 135253218738246) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 13690830915) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028284) (lf 1008893184392560670) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 882790748243132424) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3514795) (lf 140751985492038) (lf 87420906365067)) (node (lf 61026049810471) (lf 810727103401459728) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996939) (lf 138549740404776) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930637) (lf 16375832692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836371475) (lf 1134996726496591896) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 900803493190172696) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 1080959575597416494) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662547) (lf 7305586267904576503816) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 127553416003606) (lf 4630585349)) (node (lf 105014031999119) (lf 918833290969448500) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 1008892084881096732) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 112163608428616) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3522871) (lf 17181802604) (lf 11476770955)) (node (lf 92919941079177) (lf 1135039058432458864) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 10603888670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 16845471756) (lf 7047274567) (lf 7047274567))) (node (node (lf 149534722342920) (lf 3285391) (lf 149534722342920) (lf 149534722342920)) (node (lf 8781505959233624260750) (lf 8265042144118633463824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980237) (lf 8264961094718503436332) (lf 13758980237) (lf 13758980237)) (node (lf 139104396091565) (lf 140748495478820) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782161559) (lf 107212853379100) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 8855446045267516456984) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1135006070465888308) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676543674628493180980) (lf 972868788104249352) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 134151425392676) (lf 13221798021)) (node (lf 29140078370853) (lf 12214362166) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 23623114844) (lf 8855446073854818779212) (lf 23623114844) (lf 23623114844))) (node (node (lf 42333143932933) (lf 3260741) (lf 1153022670817132582) (lf 42333143932933)) (node (lf 3020251147) (lf 83572547584016) (lf 3020251147) (lf 3020251147)) (node (lf 118210990497927) (lf 8264925063722461151272) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 118757658886164) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7379400274593406222360) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 1008900880974118956) (lf 13624729743) (lf 13624729743)) (node (lf 1648378493627318318) (lf 891820488761327684) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 31337759301641) (lf 89620801552414) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 7527028272577902870556) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 123157382692916) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805995245751) (lf 81373255860236) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 129754720993336) (lf 10134610055)) (node (lf 30239724216359) (lf 918844286085726280) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091053) (lf 95668115193886) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9298239994716249522262) (lf 1925351) (lf 1925351))) (node (node (lf 6346382602072256233604) (lf 3490125) (lf 1153055657374416952) (lf 6346382602072256233604)) (node (lf 11068532865973856059428) (lf 9297870661063897497616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638012103) (lf 1080956277062369320) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 12349038648) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516339658901) (lf 1080971122617221136) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 8264916047727113371672) (lf 31339638464533) (lf 31339638464533)) (node (lf 13758963857) (lf 900815587818078254) (lf 13758963857) (lf 13758963857)) (node (lf 17248952559) (lf 17181925592) (lf 17248952559) (lf 17248952559))) (node (node (lf 119309428007049) (lf 1008898686447255592) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655849) (lf 7527055294175667142684) (lf 3825655849) (lf 3825655849)) (node (lf 1827037) (lf 117659958689846) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 81373390077966) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138823) (lf 141304224686305) (lf 127553281785876) (lf 1138823)) (node (lf 103914386137229) (lf 810743601377476654) (lf 103914386137229) (lf 103914386137229)) (node (lf 833265998702641304) (lf 1080949679992602652) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369941) (lf 688192) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325701) (lf 3326251) (lf 15973679214) (lf 92919001325701)) (node (lf 57727112241189) (lf 138549404860500) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 8265042151815214858270) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 118757658787848) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497359) (lf 3309923) (lf 1099005866923688040) (lf 10671497359)) (node (lf 11745452199) (lf 819734301314039824) (lf 11745452199) (lf 11745452199)) (node (lf 1925323) (lf 9297942734051098345516) (lf 1925323) (lf 1925323)) (node (lf 110016824881924623630630988) (lf 16509788278) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84023517438318590189256710) (lf 13087473688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859460757) (lf 10201071640) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 9298167915131978907694) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 107761266884616) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 17181098006) (lf 2483200005)) (node (lf 999903581552459918) (lf 1008913530995081268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548459) (lf 117658213859356) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 117661166649416) (lf 15101321431) (lf 15101321431))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 135256305746036) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 16912449571) (lf 101716168335497) (lf 101716168335497)) (node (lf 918844288368394372) (lf 9298167906335885885470) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 1130531059214909452) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 3457393) (lf 9731956873) (lf 9731956873)) (node (lf 11745435793) (lf 9298077826646756917264) (lf 11745435793) (lf 11745435793)) (node (lf 15906480269) (lf 94563637657644) (lf 15906480269) (lf 15906480269)) (node (lf 139104127393965) (lf 1130512369261789222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 1080953531236483100) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 138548666662936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 9298059832039456702516) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980596) (lf 972885280778911752) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 108862791794726) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 10939433024) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 7895981169550786134046) (lf 4362575901) (lf 4362575901)) (node (lf 17248821469) (lf 138552156323916) (lf 17248821469) (lf 17248821469))) (node (node (lf 95117487743115) (lf 3211591) (lf 1153049059096592422) (lf 95117487743115)) (node (lf 11745468587) (lf 7379400270195359711248) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 7379508369780556333096) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 140754333892628) (lf 7584161895) (lf 7584161895))) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 7717937171) (lf 6346391613663047041048) (lf 7717937171) (lf 7717937171)) (node (lf 1679561) (lf 9298122878036193493036) (lf 1679561) (lf 1679561)) (node (lf 16040943791) (lf 1130531062973005892) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261038683667218452) (lf 10603749406) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9076626847213796245654) (lf 92369446043676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 900819985864589366) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135805928128694) (lf 108861046964236) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 17181376568) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 1080973874818842696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592303) (lf 8264952079822667284510) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 131956428636256) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 1044953873959944260) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 8264898028930557345808) (lf 11611234469) (lf 11611234469)) (node (lf 14564270277) (lf 8265042157312772997160) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 13288824902) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 702645114753925252) (lf 9664225296) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93089501971846011145191444) (lf 9297942723055982067736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174882961) (lf 1135002771931004974) (lf 16174882961) (lf 16174882961)) (node (lf 17248952557) (lf 140754334580840) (lf 17248952557) (lf 17248952557))) (node (node (lf 7969822186296669536392) (lf 783720904101576748) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543157) (lf 9297942725255005323292) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 138550679928886) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 91268994875406) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204363) (lf 141304157569248) (lf 135249863294996) (lf 1204363)) (node (lf 990895282651873428) (lf 95668451049518) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 900805693018800156) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 1080987063388209216) (lf 8389369885) (lf 8389369885))) (node (node (lf 6198790635083801870468) (lf 3506477) (lf 129757942218856) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 688195) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 7896125284738862252062) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1130534357481406472) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 3211625) (lf 1108019663248212084) (lf 96217938911367)) (node (lf 11745419407) (lf 900799095143661584) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710733) (lf 8264952087519248678956) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824868412175078228012) (lf 2097275) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 87421443301523) (lf 783715955829489692) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 918817892505059352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 7379517383576880857140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852679221) (lf 129751499767816) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 1153055655092715542) (lf 10000343173)) (node (lf 319523) (lf 12080144436) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 138548935098396) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 138551887888456) (lf 14967038111) (lf 14967038111))) (node (node (lf 42332338626571) (lf 3440961) (lf 1153012775078117412) (lf 42332338626571)) (node (lf 15637749925) (lf 5756068777307456864272) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 138549069316126) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 1130511268139532302) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9731940489) (lf 3539315) (lf 9731940489) (lf 9731940489)) (node (lf 16174653609) (lf 9664364560) (lf 16174653609) (lf 16174653609)) (node (lf 1958091) (lf 11543248940) (lf 1958091) (lf 1958091)) (node (lf 9298240007368015970476) (lf 140748629696550) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 711654508668895260) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 8855355988668131672116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908639412) (lf 1044953869933412360) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 4764852231) (lf 3211543) (lf 130853024677926) (lf 4764852231)) (node (lf 99517413499013) (lf 123151745310784) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 6715398556030482104350) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 14362001492) (lf 876645) (lf 876645))) (node (node (lf 86321394720901) (lf 3342663) (lf 1153030368606601272) (lf 86321394720901)) (node (lf 15772016811) (lf 85771570872336) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 819747495453573160) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 118757658902550) (lf 7584161833) (lf 7584161833))) (node (node (lf 46731190509573) (lf 3539325) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388627) (lf 86871619387416) (lf 12282388627) (lf 12282388627)) (node (lf 1843401) (lf 123156845821996) (lf 1843401) (lf 1843401)) (node (lf 62129856946281) (lf 138003206422598) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715094462613) (lf 783718705078321192) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 7527046286976412385308) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1135007169977516086) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 130851279847436) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13745036271621) (lf 3195173) (lf 134153572876356) (lf 13745036271621)) (node (lf 100616656707719) (lf 13422362691) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 819741997895434270) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1130481580922486792) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226315) (lf 3359067) (lf 9003056050843736145988) (lf 25839664226315)) (node (lf 12684992677) (lf 774698305040252944) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 7896125290236420390952) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 15570526312) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733705035423876) (lf 774708756306296856) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973740197) (lf 7379508360984463310872) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 8855337970971087274030) (lf 7718215763) (lf 7718215763)) (node (lf 17248952553) (lf 140754334679156) (lf 17248952553) (lf 17248952553))) (node (node (lf 253979) (lf 918828892922937388) (lf 253979) (lf 253979)) (node (lf 35737953443865) (lf 7527082315773431414812) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 1080973869248479296) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347516) (lf 129751902421006) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 140751985082388) (lf 1089541)) (node (lf 10551816850382935736334) (lf 11677491246) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 918820091528314908) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 16107044928) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793767399558) (lf 3424565) (lf 17181769832) (lf 7379454317793767399558)) (node (lf 10920940896786378440712) (lf 14362894422) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 46734412161093) (lf 963857187447930910) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 140754333794312) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 1153055660595642472) (lf 6420178585566483398790)) (node (lf 16040452239) (lf 1080943082922835984) (lf 16040452239) (lf 16040452239)) (node (lf 12249124496039062568972) (lf 819749694476828716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639725) (lf 828752501791981604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985504407) (lf 900809546141335580) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 1008889885857841176) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 918833285130879028) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 17180983304) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 14496858148) (lf 11074117765)) (node (lf 1368227) (lf 100066497560630) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 8264898036627138740254) (lf 1466523) (lf 1466523)) (node (lf 193520556818524) (lf 13690896460) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 24740957921293) (lf 3547567) (lf 140751985213476) (lf 24740957921293)) (node (lf 128105521160329) (lf 6641512492847125954576) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 8264916056523206393896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 10403086356) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080959579624636560) (lf 131951059927056) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1630351) (lf 8265060173910305767468) (lf 1630351) (lf 1630351)) (node (lf 62129856929839) (lf 118759605100600) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 6346436651858344083484) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 1135006070466052148) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 1153052355618258952) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 107764488110136) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 524323) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 7895990176750040891422) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 16107044948) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3293515) (lf 140751985377336) (lf 95118293049477)) (node (lf 59926403964965) (lf 6715326490739862650896) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 900812289283194920) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388457) (lf 11141341222) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321931657363) (lf 819734300642795536) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 92369177608216) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843345) (lf 98967723868206) (lf 1843345) (lf 1843345)) (node (lf 202317723697256) (lf 138004548747372) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 119309428007063) (lf 900812295390167080) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558569) (lf 9297933718055750565916) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007711) (lf 918834385179476022) (lf 1007711) (lf 1007711)) (node (lf 1693418338862825528) (lf 972867688861040652) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 127556637229126) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 1008918477656555596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015575691422) (lf 900806791725056030) (lf 105015575691422) (lf 105015575691422)) (node (lf 7852597349) (lf 16845438984) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750411) (lf 3408225) (lf 1153055658179723332) (lf 25840603750411)) (node (lf 15906218125) (lf 8264925050528321617936) (lf 15906218125) (lf 15906218125)) (node (lf 15638012041) (lf 11274977320) (lf 15638012041) (lf 15638012041)) (node (lf 62129722712141) (lf 15972810779) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238650343447) (lf 918823944382414872) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 98966247473176) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 8265060175009817395246) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 78074452492296) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 1008913530458210348) (lf 1269907) (lf 1269907)) (node (lf 94298575369917379513745432) (lf 819740898383806492) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056395) (lf 963882476215304256) (lf 2056395) (lf 2056395)) (node (lf 141304224653533) (lf 17181032462) (lf 141304224653533) (lf 141304224653533)))))))
set_option maxRecDepth 524288 in
private def p33027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233a92bc38902e5168647d88888b3b16842ce8600a4ab222c3788757116224a43a25253a3b22452928c7330b7719bc3d645b98b7217c42dd524f8ba2130c2e5524d8d3a47aa925c495228149261ce88d2907723ec41d524783ba018404e43d18d8e019426643cf879e10d41e851cf806a04ac90d493b846a473a442c885108724ec42152458cea19a4921c5a50999490600281b690b3064c443839d924e21621ccc39d085a0e628c9c06f232548fe91f8da708b6344a91fc4510896113468d41bda0c6072480641b9837a00440dc523da47a48fc820829720c948fe14d829d207548f67ca8f8d05323e2291dd0b120960db480c5239847a00fc12d523788e218ac47a47b7a01a418c0e290248f631edc33087b08e77005c069914a8e6f1cec32f8736a46b1f9c30980c3236e1c341758953112b24c444a52338f3e1e8c7064899917e2262918c6a104c548be05280e6a45b1e143d7422f886210ac319822ea457044c00e522987760ed4223428788f611f4143522788f20f22912c65d0cbe1d4a911c0c31845093611a802b05c60932910c14102e5487e052811ea43b18d4300521b814a03aa3e9c7ed10291f3e3e786690fa5458e0fe91630c01486611f92178d920a1a457c429117e22ba452c943114948563e08b84a33b11f48ce52138f9a1f2c1e385b487830f042da421983f60862908c0a501d1483e10081fb01d1483612082d1003947d602891f4919b0e94138481f906e207c46684bca417004c33c52098d6a12f624784bc895b1254256431d863a1d4a88bd1170fb64372903c48f00ba12fa49cc927127148161a88446a4071f5c86c5201808a05ba8ffc27123fb220441b51fb829216742bf4b0ba3f62c2c3ce8b06a3f71e7c3d18b3490ef21dc8fcc94b107147de4408914a3eb123c25e808323e723348f8c949106d3d0e3ea8f089d9b3d0c1b38ecca3df16148f6c95111db250c47651eb892a13dc01d84b2a3d319e43f7878b0c01479e35c86e6a3cb0fa41fd8dcea3c7000c43a89491039478621488b312b222aa8efc46f0905339e36d8ce6a3bb25444a0c7e1105f20bc4a051db8c121fd2252c48d094912e624784b8a3b3252446651d7846a09323fbc7e70fed475603080988feb1f9c3fa51d18fde47428e9c2cf088d0bce1798446a3a31e1c30051cf86ce1a0c017824e81570b3c055811e81e305040b740ed81da001c078514388f6450a8e5c1f708ea05fc11151bf88de46fa8dbc45b0e1a1fea47ac6430baf121c291c905120e22ea116c1fd0459147e28f85d70a45202e302863c8b2f165c47a886e82ef187c40541718fda202440587850d2e19e2050c171001205da04fc0a1000a027a827c045095d208e2be853f0b69208600188231041149e054852701d521764a1885ca0471a4c2564ff3809a013c028804b009246dc7f99023209e0c5c11f91c520fe472c36490870fb2418415483bd04fd472e8e2907f047e472c1439061078e1f6484351cd8d0609328dbc04d009646dc29f8fe8a36f013c0258049236e1b2c43f853f1fe9472e11f91ca90ff125c43f51cb85520ef414251c98b4613328e3c6bf0509471611f86bf055a0a0a190c0ab0642047a8e1c359088d47061a883caa37f114424351bd808a05ca8ddc2db068146e60a081ba9153249c45451b78a7e3fba8dac5290c0146c624a91b0a367125411e8047003946c625a854f096521464a58850a35f252449151ad8a6a14ee29d85ab0c0146ae35080470961232647d88c8a353252c43b51a1866215c243fc5a509ca1332416c82d10fd02be10080ae90e70c541878446906b21cc3218835121121b68d0886ca34f1b2414251a5847e0a1a8d1c147036944be30e912ea343256447e519fa31a190a8cec63903fa0474117519b847e1b2c143519982ba231c429c92710a5248649d8920914320d445051978fda202a8cac94b1185464e3658284a32323f4479c95911e5463e43188fe9123253c448518d929a23fa47ac82f11e946160fd9184a317187c29951318c4244c28c4c89f128621928c2c6232309461e461894b122d46162348218a3071e7c22b87f8a3031aec372517f8cba1f32377d08b0fb6418a376c6ed0cba1bba8bec247207524be4348954906320c4497515788b2455a8b5c45522d545ee1e99179887a0c9a8bbc0e1043145d61208243088d45ce3eb9062a2e31fb4233872f101945163f39144a2df1f54845516d851e41228b5c7e70c2e1e7c3fc516988da45228b3c8b510c7253c4315165a29e120a424c8bb024a20ce4198848a2c70524116516186e6457e45a889d929e22728aec499093618028adc5750b1145662ba8596925b24b43af51578c2e1c243fd515586a2454e167845f088d45460fa86170411453e4a688b4a29b11840b38216a297086410a846102e545261a483b0a28f10140f851458c2e1fe28a1c1fd033e08b28a0c69d096544fe43a88819292220245ec8351179242e40f890b0cb5226e4ac889aa27b050400e513b83fa08ba89cc255058124b6496894d929e253289bc1f708e2121c1129135916644ce4ac886ca26307ec072912f88ca0862896c46f2257113c0fa8487017e22ec1058869906621a2894c1f5017e082c422c1250917218c4a78844842f07ec10b448989161054244512783ea182c22782088c8f07dc31584710445191632385d30c89) (ReplayFast.packedGroup 6 0x4bb63108216a5d714b425752e98d520a5413752e78c762062192c3250d8a4692463c47b0799223e44788c685eb0bd496ec6f925b94b96320882711fd4b8e1a88392a5c31b2414142d785ae19e292cd25923e14b7e3338730a5bb029c16c529ba53609ca941c05925054b1e01a92c6a5b7476490452d98d12129a96bc185097d20964128102a5ab00ec34984b0a5a711ec11452d186a6052a967c6bb25294b363108214904b210c41252c9a4b212fa956c2ab00c6455a949c633045549de3bb86eca4bb1a4c944450d8a1a02ba8bdc47922f5495e31c822aa46b44cc11152138d021b72901c6c3099916862d09260a39b1a6425851b7828206ea8c1c0cd003945de319913aa2d3187410a515786321b14141485390a6000a0ddc1b70376452e23d91298c7244ea4acc6cb0999253e35e84cc85e71a5c179494ba2ba4ab24a4c6c924250a161548284810f0a44043494383f6452a49ec459225124de356925c90b3017442c493188b648d2377c6ef2121249e01a92c89237079492b49138d72252a488c68f24ed243e02e9292920f1f5490149058ece0c7247dc235239923e63f391b6841307d4104421f83ee087a112c1f7044923de3109176849708d41254251846a0942124c2350491093e11a824e841707d4105420d83ea0832102c1f50409081e0fa82068953123425448ef87ae45a2111c1f7044508860fb822084e708dc139426b846e09aa25fc48f097d09be11b826e84db08dc13648e78fce455a45fc7e723051fe63f387f88983123c26047fb8fce1fea453c8bf114d21ae45f886a909722fc42548e5920e2412470c90711dd22c648388e690bf241c42f42cd91620b32415c8b1105520f6458883c8a1323ec284482991f620a246ac8fb11a9237e49888e491bb24c446e488d92622232423c931108d1ade4a186b691b7250c46d489f9286227a413c94f104d10a64a78428827f253c09f48ad929e2382379c9590de517964ac85e491472564451488f924e24f240ec94910391e0e49b87828de7246c37946b792261ada32dc9110cb52136487865a8bcb23dc2f2482791f21792284c8df0a1110a64568428859b223c166413f909a04fa001c827000520964128002903b207400148299052000a415c82b000549463fe869724a147c602b91f0a48b01b4922526180ba49821e8c49707a10a1e11f8286a46308f4918424d8d0e09328fdc49b23f5482602e920882ef1fb40bb493b853224ea827c495209d408e24a902290ff01b443f432180d20c82897c1fb225d052e0ff814a85b3090416c4283847e0a0a140c23f0501084e0fd8212842b07ec10a421b83f6086a131c23d04c5098611e826084bb08f412e425f847a097a13fc23f04fd12be24a84ae896b125425a46fb8fe21bea404c7ed1011201e3f68806900b1fb440244cd892e13321adc24306b515fe24d857e84b708f412d422b83fa08aa118c1fd046108a60fe8228901b1fb4406514588ba4512258c49509610f1e03583c6a5431b1c95051c580d247128cdc06f233546ae24a91aaa2e3187c8b852cb832e0072964c2b9258f04d404b52c580c608fc155831705054b0e0979140a58305b400b80e689db13b424b85a307a149f634c927ca57f0d0c8a98344a2ab11e48aa488b9162222a941c29325054af62f485b2a48f0ecc22351f7a3ee1b728d3c03b09ee491a1e3c23f078e469a95dc5f90b794ae631a85b6a56f08fc1df86c905010a1611f828505060ecc439473b8c421cea936c23f24d94ad62c292b391fe23ae4a788eaa5630aa48c952afa2ce1202956d1d10c0205242bf52ab846e0c2c13744a7891a129a138c23704e14a0e11b86a925054aa62318446a54f0aa41de8410a4bb08dc8f8830b24b9207e353881ea54b048c041521780d608fc1e39216a5471a9c25e5193847e464a94ec1150039464e1de9192a4db1b24936527b83c24a722d7c5af24f513ae03684ea8a97152c30052a1892e01b42d884cc92970af43b1c7630dd1247e4a5891e90b30eb42c9885924c14a7e0f1929d806e027294dc88b116224a28ffc69323fd12ce24a8041096522ae4ac88ab08514a660e085cca52f117c1cd52958f0a1f2a943d28723e112ee24784baa5270e8c930529183c64a3e01b8098a4b7017492d9260a51b08fc8c951c7847e471a945c037012d496e92d888aa513125425952878206210c46852858d221aec37352738bf217cc2d948c39186252c02e927290ab252442a5283874609c2940c5f90b6549f624a804124f949fe181874486f30e0c1bc8446919b08dc46643bb8de21c4a1dac3b507760bc2921c13d032513ae35e849709d6490a8e2c317238916862d088d4a4fb14c4258527b8b5218028e4c4970d7613ac8e451f18d5a12f2491d1f1124549e63c48446a4ef0ab4486c76d0dcd138627086e89007252c486865a85e71cc439a880305e549d611f8284a3f347e40405273919e4822938c237009e233635988cca4df1bd439a526d877e0a12935c48d004e129a8dcc1d7237147fe24a91fea4d316ec398526785ae111a8fcd1f91185499611b86b3075a09c28ffc04523fd498e35f82ad0eee1b9a930c2370d6a09c28ffc4f50965021e11b81c7074647fc043525f873e163c3e8525d91aa1684137525b9162235c904514183ce0ae404f42fd800a00548a042f185fa0bc42235259a32a)) (q (ReplayFast.packedGroup 6 0x1532582c87712752bce57980c9160951ae34e946aa91344fc8eb548789a612f2a42c03d01cd520e3bc82bb2641520609b8035013551fe0ff8201047e01bc00e547d851a020aa3dc3bd04fd51e676f82951ded51de33e82950db951d630b845d0ff551ce89a8484a8e3135c7a5531b80de4c6a429c89511710576429815ca8df1a3c3745459a8b23baaa36c76b0dcd51ae27784aca8d33bac2698eeea8334b647634e8b80865062743ce8b09a23a1aa2fc69928bd519634c9464a8cf13bca2f54658a561d82a31c051097d51860ff81fb02dd517e29584aca8bb07fc21c843f03fa06dc0df81df0795515ea2b824ca8b701340e1807ea8b33bbc2688ef6a8af21f441d8ff2a8ab18ac17654538b1e0e7c02692438386490aa28c5a30799513e2388484a60b1b2c0379304a89b0e1c12e544b8192082aa24c60b270d511e8c2803d281151160d581af003950661c894188e431c8438d8678a8871ea43d58678a88301e4094543f88f618dc0d8822ca87b18a470a543b8cd219743d9543988f6067c11454378c6e068411554358c6e0684116543388f606b411454318e4a14caa17c60b284550b630594232857463c321484b90962422a14c69d26764a24a13c0e1043550962fc85f30b6d0bb641a822485d30bb420c82e8a57718d495d854ca847116405f820aa4df18ac64647618ec249baa10c277079d507e2348808a7ab188c9ea54098c465022449c3ef112550760b38398a83711349eb54198d3e098aa06c6232819505e31a84cb0a994fbe23093ee91f3181c8cf88f8a82b1574409541384ea0f3a6cbc3ef07c6365aa08c1a503e14e6e1f7939aa81f18748a6540d82ce5022a05c0dd230950262348216a80f11a48c2852f02ed501606e8214a8071b2414054018c1222fa9ffc2c512614ff62be814aa7f700dc04d53f980d209fa9fbc2c50e16032417553c9a7922542450c8a10fc94fd6229824707e60dd29f9c511015d4fc612280b105c94fbe0b38212a7db1a6c12f535d8d2e4d7439a53eb8c261fea9f4c70b1c4d4f9e3c5857ea7bb02c49ee53e580d609fa9f1c69b04b94f8629085dd0c794f7e12382e706e3109c1b853dd829a084a9edc69f0d3620329ecc73d096e15329ebc2c505d54f562349196a7a7184c47c489f8e42149c9c448938f4611349e688b50906108420f82eb06e6227c44953cd912222749e653d18906107c1b953cf829a161a9e6c2eb084e0dca9e5d385116922864508946a79323b42c441098a2204229e3c279244d4f16414884c8e471ec488c471d8e461c7433c53c387d6477a9c7c95727012516472894481b3119c9c740cf81b2033a9e0c2530725033e067801c8213042405753bf86a20e5a9dec699251123be45187c111dd4eee8b287f891e3228447853b9a29e1fea9dbc61b10114dd69ba851aa76b18748978217007a03440af801ca74f115c9d348a5914a21ba9c7c61b271d4ece34e84b0a7631b1414053af8c3a085a9d4c46527514eb643588f0a75722f44a3538f901e4e3a9d4c61d26dd4e9e1b9889f12a21fe29d2c6d70ebd4e8e8c2862305fe465a9d0c167072d4e7e1298394a73b036c8c2539b8f461f829ccc267075d4e5e06d8212a72b18bc2e08652a727170426581a50b714e463188652a71f1c9c8cb538d8c1e22fa9c5c63322854de623e9378a71347443d9538782a208229c2c94d117d4e0e307879d0ff14e063ce9144a6ff0b7c214537d869222aa9bbd3770a394dee229860d019208360ac820ca6f304348bb537791be219a9bac8b112a94dce34f825ca6e3254c46f8520a6df036c10c536d90c6216a818c04304b53e9630e82189f0f03f41128871824a211c4384f85a0623e1c02e805b1f093e1e8188fa500b23e1a818c04d009e0144818536b8072097a270c69309c107660a081d9007a05ca9b4c03d02ea07ec1088600a27b019c89e53678d6a09ba954c7b30f5a0d44954536582860d6a192c06906494d8e31b822c9fe73fcc0425361870a028296cc58325b14d7e09091f4a6bb19bc3d9535b807e097a3c4c78906b54c16350804726094d66021869f072209829abc041095d4d56350804709694d4e45a8484a6a30b64223534f804e02129a6c66f0cbe1eca995c31726554a96010804b25494d2e2779288a693169426f8958a68f0acc1c38260a68b1a840239288a6871494294859ea68314d42cfc59f0b321802975c04125d54cfe18592e8a67b150c30044b38d2613c4259533b808a492a2a5c5470a954ce61c28260a6670da499953378d221b9299ac68d09494cce345824ea6631de427886e8a65f1de4376532d86a20f32995c133067d4ca60a0822ca64f1abc1375325a5b620da991c06f05094c8627d86ec8207028c1858102a63f4c74142865d04c2097c1bb82ef10e6111c1db827ea63b0bdc1c0825aa6371b2c14151f385de111a040c04b23e247cc040483f80c60272065c81d107e032a98cc1dd23a9461e25291870db94c5e02c83a304e14c5634f8260a6270d4423c83cca623179c2db530f8cba097a986c19b02954c2e34a825ea613232c416824ea60f4b6c43a5253a4a612fa982d275050609848aa825ea6071a8413053018ef21ba297fc03b095d4bf617c825ea5f701840ed8096a5f346a41ee824ea5ef018c1558096a5eb46a412752f38c7208b2978c03b09f2026a977c16708c2) (ReplayFast.packedGroup 6 0x11dc112529d82364a7208bc61708ba26b41044111822e0442aa3c25702d20e62a13c16b284d55166b68dd519ca4fe4aa1c3e52a7d536607e847729b155067f893f9209954fe133904c935b24bc8a249a9912a219a389c75520d21dc43bb906720ca19f437886a50e86249448f87130c26525c3fc89a9135a1e4c401553da43e001490d553b8f5a0e52a9cc7ad072d54de0b1816b003954d63d68398aa670fec1f18b82aa63459c243552f833e0472a96d135090d54ae34f87acaa530fe41fd8b5caa4f11bc2388c60aa4b0f8c837552381fa087aa90c3fb16d90446088801caa3f058400e551d8f3a42c2a8dc395072e5466021825e93ff27f44ff8678aa2f073c42fc85f11751bee3848d3e8a1f143c37d551586a60072a89c6130c1e38eaa88c6210435543e3c8839aaa1b058c00e550b906622eaa81c2172a06086216bd17505ae111aa84c47108da31eaa83c03f261553ee23794faaa0b24c42448e3b116a2534a505503807a03aaa80c219042e00f490d54ffa98653f68b384889fdf099c7f754fb88da358aa7ccc27292e38eaa7bc6610cba1f42a7ad477073553ce223917505a619e2a78d473239553be8d78742a3e7117c1bb91f2a9db44fc12754eb8e0e429aa74c0b10251539e310852f04315396031827ea9c73c548aa54e186ee111aa6fc73d0eb9537645e8484a9b7093c89f8270a9b318b411254d788e20892498c45127a624c44ab8421117a121aa6ac47b088d534e237846d1b2245546f554d1a98e39c2a64c3d50911531e70d84512992531ca6852fd807e4bf2a68c451091246fc24383f907c60fec6c884711a0637ac5d5827519620d44a5154cf831653363168222925b1c1c49693eaa99722f475654c99c3611441ea8489298f22d44a693831cb94fae38393eaa98b525c72554c38c2e508aa60c8e70c2e24bca11548786a24cc2a3bc43d06011d2e18082cf06851d263a4874b0cf1231e1a888c6a8b7118410b531f854a4c7aa2bc6a928ed50c60159456a85318142c453238d964c8a943c057250d021e02780868e77001c39d54198d3a50a28acc62922b14e8e3459418a7430144a43539f8046516a7a3c61f28613a1e7a38e86a70f11849d0533f88ce4e8a7f9c455270d00860108ff2a663117c9cf47eb8d264cc23c1c04f267d1bce3f586f283f31fa43c1413f83f204fa166c239059914262488508a93f1164a25546f88ba527aa26c06528dd464e09c9192a66b00cc99a536780ba4d9a9b7c69f2899138635e84e0a5b300c496c534988ca4dba98ec2b32639445e0369348a1b7445c3ea87d921b523de0fd88f6823b18e408e547186fe51c2a36c69d28d951fe24b947ea83f188ca0f52d589f24b524acc06f12b148c6023923086e30dc4172544b8c2a512aa5fc615090a459ca2554bd8432511c07554bb8c1e054c22e8208a97309d491354b7889a1202a14c4ad0c4250a2a5ac6112845525e30a9496823b11f408e82308b531b1c2d484cca76b11949da54b381b64fbaa58c17f0c8d52be31494ad8c161902756c3fb09113aae7568eab0c0152ae0d892d28b2f165c11154a987be12220aec0a300520572a53c62d0302088aa52c639021e44eaa51c19f08f60f22a50c4512705527e30b820aa93b301c0608df0a937188410c54998e5e05daa4bc0c1041552463038642a91f018c155809aa91b00e415a93eca8f3142c8da4287850e08b2a38c1430f114ba602792e8a8df13a4a40546d808a12d2a33c0330d1a129a934c69724d151863288810a8bb3a8c0918eb29e8f135426b8f46a4db01b4950926ca8330db412753098d32519a936c5a528b947de8fb826ea4170aec37649e383fe08044f189df003947e6346803323f124de02e8936a3f34b641b693089ec300cc99a851324d13d76019868d23ad3d2e00a920a9e7f153c3984f379e6e2afc0a98aca9e6f05640aa8ab69e4f21d442a81928a631a6402085309daf055412745318a6212d2763c6810949137626e93bc9d77467c3fd4e8f8d1e51b22fbcefb0bee51bc7478ebb1e4e0a243b686ed0aae206275dc2890d1e0bec3b6890d0cce1cd42a786ec921b1a3c4864e8f851252422fbcefb1e3652342fb94791d1d17de77d8f3f0d360a2417d8f37289a3c6c9f680470086007c01f948d0bee49b47478ed71d76012c7ae8f4b1d563b1c7b094710246070c8fc94189e7f3cfca37526d80d249b2990c069291d3cfe78d8f3f1eb9464e17f852f01d917de0ff85f70bfa07f403583c7077a464c2d981bea4db04cca474f3f85363b6a79bd48d1e3639f47ae829d1e7d3ca63b883449e4f3c9c1468f369e3f0114a304f1b9e52156c78f946f0ee60a2478d869b05f64c841448ef7052a0a7476f8ee524da513478687d51e0d3c6ea37949728de0a2478d4f1fa8de0a2400293ed1e3d3c6ea418f1aa8df523473e4f29a91a39f43b982891e520bec1a24f2985123c7ea4b948309f63c6ea378f1f052e0a4478d4f1f9e520a3478f54979db60a6c77b54958d3212b2a49c1a703d951be3b686bf28dd523e10081fd062e047aa46d493291a3b7c488c6bf12215236a468ee505120a2ca475493a91a0a247728ef70532523aa46d48d03ce3bcaa48c68f0d7e2432a47cedb00724fb2a46c13b0512027c27e8ef2a9173b7c1478ef6a7db0bec9f653478d3e4d1a374c6950ef20adc37449139226))) (q (q (ReplayFast.packedGroup 6 0x113ca7783208caf04846728b8d181a382403c81531f06403427e809e8bef188ca04838910190e460a98e088157067492b402b805602ac1fe832d2af50c8622794f90412525c0a98b9a84b3188c8c282ff101902ae015832d29a2225467280ab1baa0f9cabd40ab865a385c67287ed08be0d4423c91550bde17dc37e880d232e1eac36b8ef704b256e4373402ba9a21fb43f9845f05b60d7409083430eaa1c9c1c895bd015607f41908351088e0bc4add82ef072a0ff4833802b1f990c8609083432b7a0b443bd906e85a3560c5c18ce4815756f41c894d102420d0c39387550fda1fcc22f82db06ba0b44a948ee520ce02ac1a8844705e256ec1778fcd072a00ae81d802b0d0e094443c89210cae144c28c946d20bd02aea6881212b7a0e4416895290fda117c1908cd916ba559461f817f01550c8609083432b7a0e4416895290642539438e8f8c8723340ca688121068656f438991a32a5211ec393845f2b62188ca04933f101a0e443bb923d20764194a7295c0ab6356f438991a32a52122445a88631756397461893218c22113c97bc1530411468e23d8ce51ada56c499047139a06534409083432b7a468ca9484350e4e117c389862328124cfc40683910eee48f481d906525ee5706147904c8e2704841a195bd234654a416d8489116a218c4a68712a34704846728b8d1ada468c64343e599ca2e341f28dd4ab7f068c9e343fdaa5233941fe8b8cab7b225470d55bb88be111c177839297070f9c1fe8b82a4c7117c3d5872b100d096612c9262ab731aec1e555b78182081a2f9c5f32b6b034405755b388ba525aad8c47b27f209fc0359256ab5f48ac92b4b9388ba45420e5c14d03951c762ac8b928a1f1c742878678874b41741d2906eab5b0d441e455ab80f60742ad4c5d1093e43d2ad3c0791cf9569631c95a3845a019c89d55a188be05ac06f8212ab3f00d404b559d8bce17ac2a6425988be0962acdc50b0a9956564348932ab1700d404c5543ab163ea212cc2590d220e52141c6c900d20a0a1f2c07907ca3e32190c1210642358c63d8b83234703f403c83fd1fe23e3402f9595012d0c8609083e7064241341338b6d00f205fc7c6902100c2468caa1538f88ba4544435938eab2b001c08f4c6189fe1bb2190c32118c102ae8108ff100ce468c05555458daa1d72846c57f0c013fbe7f78297052240e27f7cf8b05163e227bfcf7f05260a447ca4f7fa0a60a747c54eb3a11a423c3ab908a8643099caca42d19ada321c07e8ce508be04845c6807905a209947598fef06a24bdc73f83211efd3fbe6728dd507ca5502168cb8d08be3fbc1a883c92a8639fc7bf8e7d088e019c168811eaa87117c0309543012d3fbe6728d6d1baa55147f75585833e5614a5154e38c7208b4a71913aab330a6481c5585879a1b24141806904514bde22f92f72a87095cac25321971a550c6ea4eb3a6423aca7f4c06900d63fa2190c321088d02ae7728ff1088e019c055559780c649d2acac3e72099564e37e875ea2a711f48a9559182f208b2ac7c07b03a5563603592baab173e8c1478fbaab1311b41f08484ab0f2e9c36a8084ab0b00dc1c95583ab060fdc1f08cd8ab072e0c1ef8b5c972701e403e8b92923f2d2c5e4891f00f23e3248fcb4b07c2300a3a1c4510ff11c4e3aa906f0ee21ddc3b3906720ca41a433e86a50de21d0c492891f0e22114438947d38fa63c62a63c44d298d560662894b5194155fe21a83530e3348ac89d4715a55e081232bc7190cae1c52abdc81920dd55de31a8958a8ef117ca3b8392aad7100ca4954e3832e48aaa63c393088e091416182e4912b22540b394c7281239c2a62c853283537a67738ee308512256a639577298a37a41a8956b08f239c4231957b29c630c46ab8e6f1cba113c05f94b51e2a219c223889505860bac37e870b02ee392aabec5f71d462f240608cf8aaf7531440c556ba98a55ac0908340aad75314a68881908c652646188d911c96556e227846f29a754c4a4b4de99bd20f54ab58c31298e53146f48e7108c655dc40c949907aa3c54a694de9aab637a4ab5557984aa0e4aab6c245072937a6aad8de91861556e1f18dea9bd3117ca639577298a20646f494991dca534e2278e4b29a64abca4b4de9a98e531440c8de8aa4b03044224de9aa4a37a2a77c61129f15316a6284032ab55316a7783d5298a0cb4ab5cdeb1862355c23694b722ce55aaa62d4ef07aa53eca62956d2ae55316a7794fb07aa531c22f877b298955de3f68e70aab753bc1a88c31089e556c1968d571cba52d443188b5090e122423883f91962340c13a94a2aab730c42278d9108de121c45a8863292e556aabac169072555ce24094b7089e2f72ab8c72502ed531661894c5089e4abaa77cdeb07c653bc244956d916a218cab6556f889e525aab6cc312ad7355ca5a8e5ca9df0f8ca77906ea98b39c4618872702ee113ca6254efa98e30c422783e3091222d4431949705b61d543b887670eee419c83490650de21c54352891da9de2472ab4c6110415559e78c9174aacb331c07e8c3eaac7017c03381eaaac3077c116555f85aa111aaaec1a5098e16e2aadc5531c9555662f485f90a65555e1fc8488aaab090ca8a555383420472aa8c6032299553ea858126a5970674965554d80be026aa88c0e52a2148ae08c922aaa9701f436d82a0aa93) (ReplayFast.packedGroup 6 0x534423187ed005604845c18ebf0802488ca62875506063a8c2238f290eee1d9c43983111faa3f4c7eb8fcb1f8a1aa4378805525361d1275fc55300560e44ade953306620ff265fc28f1fa52e0e01594d108c655c45c1812101da3f72168c391233a0b421f2cdeb06ff1f0473242d1a9a20b448c2802b06fe206438b8fdc86ff154cade952929a20b448c28391005654f4a9942d1ab7a53441f2952905a217ba189c4630fda0c0c1ae837f1d161ff443984472076419c826831106261a1c7f8906900aa1abc13788832352093c019852d20bd17be40c942720dd0b46a9082d087cb02c4ade95291c3654242f742d1ab7a534423187ed072200ac09082d107ca07ec311940908220d1448f877720ca340c3b8880d06fe3a2c43995c12075247e3b993d487cb56f4168802b02424b7420883e51f1a542448f8ebf197d4d6eaaf935aab0315342618570aaff113417546f78dee15327c1c4631f062032a42c39700860e529add48526b555f6007800501d517de2fb80e70402111aabac2552ae955e601a948eaad31184ab454f9a9f200e41c9556d899e4cd2ab4c16726b64fbaab2c5d1212954f61988410aa6704840768b831f9954a6a9495331ba954a670d83e1175554861988390aa370a4c7d44e478e1a391a286c2d501a614324a3c46d09010b0e1618326914f229c4a3550d85aa4fcaa7cc393271e097a933c69b0e653e2e3f892668e9f1d3c3a88678835b06b40d4801c8bef10f416a80e7007a55e21c8c02b02420e442fb8401067525067ca8f8b051e3e222fbc02b024253441a085f70ef64614231802b2ae22e0c7ee45f7824200ac1a094d108c60e44a7c87710bee0e4405883d51b2230c44a085791c3553e623194272ae203b2a62c5531705521e3b7880c97072e0c5ee80c11a7d509e190941ea5bb567c01a800f01cd32fe5b38079197d488e01581210aa603b26f4d4c529a92e0e05f9222912b188423094268f7f1e148bf87ac8757101c19d4391912a0e44a4386230fda11840fd802b28124614a23816307560d4423d943f22ea111c96e80a7101a0b643d486710cce00743e581ad07990eae3df8391290e46140589409029a50342308d9112820b1470d844d29aa54cc45a88b71dc63b9c6f4885d105e2e0c3c88bab1bd6073c1d587e0a9df15f430054e588c205acabc47198c72457438c4895912a20646c88391290e461401595bd1962048407e8bab1c360fec7f885532a795356226848690df21bca63c85d039d23dea1f85ca8e7711840fd862125de23dc39d950d28b54d6e9c7935b0725521e44a94871021522e4a69382a90f1dec44a538f87261a7c1cb489580560e44230812129a24f5437e8e1b1b22355c44a846f17560feca5b88b51122506c0618e4b2ae20d029b6c7b90b794bde2ac85d0a45f18e4abf521f88c205ac1cc803f0425483e45688eb0a3a178c2c251e786a253525c1c891170610a28d1c14d2811452e2e185709f070e5434d951a9eff183c3fa4f018c3e1c944064e17836256b2033c06703692e0e1a3956d05c92d5631b8230872330c4a6884630fda00ac0908d911c2e02fcade83911c3611bc75f835116aa55cc7728fcd1fe22e0c45a922f08f6224401e94c696ab386c1fd8baa8723364422c80f301fa0e442378b5522963afe05f95330af12d565aa958122ce3ab21c8cb8d072238246438b5d0c72495c432913b02f2217423d81cf07d2375270bc02b1b2234cc6a38895089e11bc5b38e11890e459c5ae4b9ba29e121a5c1cfcd1fe2487c002922e94af453c8a24a538daa1d7a4d6c153271d260e36387cc928311cc6f549118c72450a43cc9ad29851efe0158d568f57067c1a895ad05060f3238bcc31017e355a35bcf7f1f1a413414a906484d31c9c40c402b805653441348819267d19661fd898280570cdc015432187125022134cc3104d20ca401542699c365344227826922e256f4015832110c622d4244848707aa521ca7d46578a42178c2c445ef8af230c22cbc941116d15e62278485116a218c10586111cb909a6a68845f00560ca41349499066e2062134c269005615e420094fb07aa56f4618844f255e0c822bcc2692b7a00ac19b857916960fecabd4579ab7a113c1908863116a1224243846f2a4109a63c895bd00562e346068e09072238046b686112b6e03044338865108e237c476915b0b1216342f185770af21284251849f04d20cdc70b42699c22295c52985210252049437f807501fa03dc643882b287e235c32d8dd509761b3c3a087bf04d21ada136c7c10aea18b42cb402ba9a21fb4090802b0bde09b437e87270e5e0bec17f83432afa45542088121112a33946068e171c021b5c0608fc91fa615c427f89111ef60a347e545ef88be50241c4825884db00ac1ea94d10fda1fcc22f82db06ba195c18182cf065a56f4208839f22aa17bc77d880d07121eac1c38ebf06023b6c343802f04a221d443c888112420e4424488b510c62e0c28987170cb21bc4780831923ce3b7ca45826c970704849078321006a2f24ad38b4a87232e341c88c0c8e2720648cb448b891604a232bc02b07aa534422f95bd0cae45c440686030e2633945c68c0d1c12380403c81532b6e4db40e94b5d8c224bda32bd4d102420d0c22f86570ef6526238ec44f2ad1195e01595bd0712195c1ea8713891222d44318c310643)) (q (ReplayFast.packedGroup 6 0x30aaaead5d72ba9547e01e951eac0b218ca4f4c3d987a0fe41f18c3aac07113c226845117bd58060328039013553863158835044543361c094e0a17b347c587942d17fd42d631486409f4f05a40b0922a9f4342f47d0828f05363e9a7d0cfa1052a42d285ed0bd1f6e0a3486655ff88be010402294f4abfb11bc5cd55fb899a19a42bf55f981fa284aafbc6090e8557d630486071c05165e2cb8488abe711840fd9515a2ea545422355f18b4a171aaf7d14f091157b6334865d0f5954ee11e82432a7557ae3c88b9b88a22e6c3a155e981ba526aa9dc6770cca54eaaf3d4a108a2459263bc47728a930f661e83e718ed4e6645985df0bc222aa239c473273138f630486070c0a38f2176c62b08e20bb2af2c5f90a990fde1fb83e115d5578e1cb87852a7157864728644abbf11342288afaaa9f553c2445539a71e54e2aeec6290b29576e1f48b0eabb3342422d8d6eabaf33a422d8cbaabab338c9c18ce8aba7043ca1b55d1802200140ba55cfa93e459ca6a55cd88f65292ae4c47119614b06064870b2581571e09c9184aa671e8ca9954cf834609e41e743c3878621ca6e2c69f0f5d29663d890b1023f047ca678dc4823f1e7c52c4067823e019a2f7c5ef19b233441eb8ce4ab23037cab9c16504250f16206906e828f0f140a3411f802e004408f4147828e1e341ad43b188ea0ec2106c455041954fea04815f2b8e50e2106c611041954460799438a6b718840b295c89fab06647ea4e8b88a20f5c9c6914f23bd1c5e31c959085d3069402f81f0832300ac0c88dc71a0639bc38b8cb11c36112c23883eb090222d445c886310624d6c17494991c96525c6188e8b27a953a607e82c7858e04929efd4e923090ba60158dc707d6112c24088b5113a22446ab824705d2507c9ea87910dfa4f7a9adc7171962386c23881911a0600ac6e383eb0896120445a894d1ce24e3472e4d3388ca544238bc191024246741a142e998621c5c0158dc71aae114cab994bf116a392c448889d0c3e0ba46998370891703042459496a31305449ad43d987b254fa3fbc24720950b1e058918483230a240c882c71c3600ac6e391891cde122445a894d0fee4cfc73847f79b8e112c9f591311c950b1e14481911c3600ac6e391891cde112c24488b5129a355c3fb8e71283e1e449ea86fd058d1fde38487f6ab97112c1b942c7a30a5024058814d279902d616380b505d556060799580ab93038410a55c7a88e0442ae2c1b10239570e17f8340ab83132c03855bd88a21fea055d22b015600728f4c6c723d156ee3cf95b98f6242c2ad8c15522b5569e162845308511fde3cf87f6ab3f13f49485587a67e0d02ac0c6352b013926003801702e5391ea04944702e5354e448842906c60b9a37dc6fb1c9235543858e6c8df7354c38386fa9aa7391c6a9549988ce52627f9c3ed29fa3fcaac1c467088d557e0ac9014aa7b1a743d9553388aa0ff475f55218032004c08f55178e821b3c3ae54d38f821f82a68d51709114df6239937ca99f1e8c72d4a598f3a36f2172c45d14b106460c882e50652340a3c7c78f0afa0d6aa63c3d7128d53162748098a897005c07452dd8f4a183c0aa93a6832b113c24341919b2200ac96e8e1b1862371c8c4844f090222d44318ebf1cb900060ca80010321509e22794d2a6b7055461353159d7e24bc9c6529b87da4abc7f943fd82b20ff28a8c03501d10f361ab83cc8723185c1c842e59aae0b94681457988da37aa172c2e5066220642bc4849909212222bccd031862454405f802b1bd6371c70d846d07ba15e28a8c02b1b8e0484172833104ea02fc181802b1fba41748a8906f23130fbc70d515185720acc15d84051f3e412c84f9151004a013c97490191112054441d95869a671e4498a47a18dfa1e4440647978f2e1e8432d4d0d8f460dca5eec6bd0cf10b96172802b1a2e46241728d0d1a6611bc0158d1717ba55cc45a886325350b966188d910056371c96e8e1b058a0b9445a845922d54c5637e880485cb02fc43182e50bb2508a981c639085644ea96ec46f1c354b069eb89a928950d863c2943b0f990b9622c81f510c62244214820506c20b9294dcebf1a8d488ea638864a3130fbc699516b87de12128a8c03d25813ca622e8f289fab0d5ca5c4f8b88e2121a7c1c69504c10e461c8916a9e53218c4a6915106d6451275fc4550c2205641044e8b8dfa4e925c1c03702d92966ad9892f27d5247e23a94ce914b218c1044659808e4c0a1d8c18b0c5a0ec445282228bdf17bc6cc83eb1ba917be1ec83df1b450ff68c48372872325544348ff2862700240088096862300fc98a42d18032002c074402b824200ac1c894d10fda118c168835108f20c440fd86232812111c16a94bd06260f541c48f010bdd0c4e01594d108c60c441c882d108f20d443f681fb088e0b547c59175062652e413a83cb07fa0cc440c43fda812058ca23940d0c46118ca0f8e8b07fa296432c906e87fb05c400e86bb00c20b02189c1210056534423183110c460e44168847906a21fb40fd844705aa52f48c2940d28123e0c74583fd20760d1448f877710e60c4c2fbd5c120c90c46168802b02420c442fb8401068917de188881929a2118c1c882d106a2048401587ed08f217dc7ee802b0e2d17de5c180e70bee08049ad4b83807e00f41c9431187220b4423c8351073e) (q (ReplayFast.packedGroup 6 0x499cb46853295d71fb43ba88109227244c32c86c32d49244e32c86c3099e4d14b588e8d09a23a2232cc6c3099e5aec01c8bdd12263e0c32c8cc51eb25a9c61d806300c23b54797805f1d7217fc2fa843b088202240f38aeb1e79331636196bb1226196401c8f8317ba017c0308063027633142688ef8998b133c2ff85f5087611047a78f2d1d6e3b4cb53914115d63cea489c4cf2d76244c61dc13b013d244e5ee805f0bea005436187f10bfe1fbc11e891318763d6434a8e950cf130ee5ee80610d863b540318f2f00be3ae404496bb0bfe17d421d844115d63cf40f38e9695d708c41ea829307460f245758c3b01fa33142a686d50e9a336a489cbdd0876018403196bb0882244c26896b507aa0f24b6696cb0866110476c8e9b1da55b3621984411e623cb474dc1e31d355b2e1d1829319b95ad621984411d2e079c0f18f3b1d3749341cb4e978d86133c9a296a692273be45ee805f0d86133c2ff85f50d2a244a74ac6b90a992f76b5d8039099e04ec04d46c39d2a2f7436196b31e9d3a5636184cf1cef4d14363c7ef1e9a39dc3638f529cef1f643ea8f3b1b8a3d42361c23d0fde1fc424b96cd0cf21b0c35185f50bda17fc22291e92bfe5b1c26b8681091a133cb658e831d363a5c29f8e770616015411b96b524ce3a543788745124a24a4401888b0efe09bc74c82931b8a3a12b66d6c709ae133c73dc69f0d361a04246853f2d9a0124036806f00ca39ec7418e911d2a3a6473b86a90a7a3a5c378830b2da25b0c74d56d1846e1dfc1d6865b2d9f222c13956cd8cba133434f96cb1d223a642d187d51d355b2eb5d96c982765802b63cef917bb08f434a8bdca8a34a34a288958ad8b01340e3934eabff1fc43f784972bfd54ae3f787ed2a555b0e3f786c693071fbc4c156c189a24b62b5dc2b32d751b1e36385a30f9549ae34084d724d537163f787ed070e3712b5fc7ef0f961f342c7839f0b415aeeb5d82b71df15a9626796a48207013c09181029b2f365c6e783dd1b3916862d0920697bb1fc43f7849717b95af6096921aa4cf1dcc93356bb9dd21fbc3f687db2a565aea7a4c7f10bfe11142fa85ed1ea63d2424b91e8ad771fb47b18f770ef65182b5cc7ed0f595ade28c84a4a4cf1fc43f69266ad6b1fc43f687550eae3a54933c2fb24cd5ace2679344a69f135c9a756b189aa135c7a456a5a68a5a92b57cf5509a63a7ab56ce911eae134c7a656ab9e8a1f647bc56a99dda134477856a79eae13447a656a59eb23d3c2698e92ad471a0433f8f50854f018c01c82a701355a86326859e9d771c1c75d569f870a48e28fbc6a923ed5a764a0829b052a40e2b4dc523128d488e0a9922316b95a6622d87091d755a5e1f18946ad2b054c5c99693a31e52bab48c0270d0a129a128c02f0d160942188c387062121deb489106887f21dc9994439887e10e41e456919f72134c87a568f80be0262a3ec02528f95a3617c9506a60313fc98052078d6a481a980c2bd26015a2e81d904d051a3e32b44c03304a15a1ea989126aba357449fd554daa9a1532b42d42b040d5a0e30296818c52456cb3fd2b30c7d59f60bf967b88ea5382a7ac45f04a653d2b3cc6170c7a46348a256778dae0f9c3f247438e861f5c24251dda3ba1d0a3fcc79d0c261f9c2ba8629101623f447f88eb129a16143fc87f5083614542f256758eb620c44815673890a59c62918644acdf112c8b553c9a71a1e949e443c788aa0822141c283078d59b645e848884b3119c12c55b78c2a56da7eac4051fa955e609a9578a74700bc9d1544988aa5122a86c1152a190dc622983709ec31a5c7b053cd88a64f3275dc6091d75596e227965aacd71694b24566988de11b46b2566788b61fe2b32c4590415598e3158c42acc305a412b8392acbf304cb2ecd37293e3812b2dd2af04150d4e0b083529363269c3ce89b0acb318ac3148cac98ef03f463b56578c562ba2b2ac92f27a5594e23894a6aca34f4c57b554981fa5522b27c63b0ba1593623f8446ac9718d42da55e58be25792b24c06d0999591e007800501cd57fe365867895db18aca154abb95da0fec55d450fabfe12ba169c67905a6143ab22d0eb1f65590e22788f49f673ebc7d98fb6ac831974266563f88b20822969c46310190f1e1e392d328054a06940854cac7b19142918488ac77005c00480eaac7305140b756378c462032970c06925c158d63048b40a3cf07f48f35633aa6e085ab18c49b0cea19ac3e685bca1df113c10550eba1d643bc2699102ac5f43ac7d78fb389a23eca875c4d509ae43aab16c6070c0a37f26bdc6070c0a35eab15d42d17690d4e2be8352ac53218c996c8ff0c894b869fc92e12659589e3038605165558960d395acac4746ac256904f0d3a0e6239cc623230a0294a5e45bb8d2e16ec39c560fac1e12bab10c6090c0a3832b0fcc131c0a0304591561d98264316a168d36a06740cc86e83ad2189586e2c288e191c222eab0cc153039d585e30586070c0a307aaffc0472bfd5856303860514f952fe22c94beac270bb4591561188c6510c406560f88c205ac0208212ac1b182c3028ad0aaab1184aaa8397072a08f4a9b560bac06513a90bd2170b654c3611e823f058120d63649217050d0d4e1a9930c844318ac41a8220ac1318243038b2e8bef17dc81d54f388be53cab03c8eb0b09575e304860b0c0a) (ReplayFast.packedGroup 6 0x125424b90710c4a3ae483a84d51f1e28bc09d89648953189475c84cf002a3af426984d121163e547649065095202c409b946f2522218c435900f11fe255c322914506d62592254c6251d7a134475c84cf2116134c7ca8ec920ca427c3f98015001a3f4c0168ecf1da24a4498c8099201e409c0e0813d095223fc3228a8c89533a34794919909513b463128eb91d7a1344269813b1f2912a64a68e8d228a1a242544ecf8ce2198c2898519212e1dbc3984ec9802a00347644ebd8c4a3ae42678497002a003483f84d71f2241f475e90611d93079c761c13b01313af63f986630cea1eb431284971d7241fc3ed90849d73133c3358663092e3af475c90889d7b3af42698ec31d923e7a765d13f26653b26331866b26013b0e267866b0cc63ae275ec4cf0cd6198c24a907b1d731dd43724eb586a2117c9e04eb1acaa527a74fc4032c49189e3138642847308e411d84288c4b189474f8eaf9d0a259e4b38e958c9e42524b3cef51de618c48ae46258c4a259c53ec54f14f11896312864511fe218c4a6946f0a3251d24b3c6450c4a23fc7468a7c92c303049bb462594f225842ad862492c33aa474f962928dd18967548e9f14f218942a789611d2a15644b34e9588ba185c75d93eb0e0e17749ba4e798f3a59e2312c0b11cf23a5406086249d2b29e43f986710cc61dbc79f462594f2153c7548e9f1d2a080c3f986249d2b126424a85331d2a3aaeaf089549d5339e424a864b0c9e3bb4775915c9d3f29e42ad8a8c9d37194487f4e9990ca23b42c34e95a70229f2546c965145f4c54546496592ca00ac5174e918c522a7a746c863129a2e4c2c191449d131eb4a8e4e858ca23c5473dc6510c92193478c915c9cf3125483d4e7789fe4cba73ac3b7248d371632e86670e69336e031927a80ff048c03f4949809a252265ec88123b24b5c13849838d061b724a4c025038e0a5c04248c38146048c94347fb8c66194a3f8c45b0e1218243fd46c98d0a230a363c13d23c5063e0c7924909811a7e01984a687830f0402386a12361196627a9344881f11748b294748783103c1e086591eb20f0466d8f568cb35b1c207c40f1d3614f4782440f8d8e3a6c74886a51d1a1d5c33e86592d761fb436487f1232a252420784e51dd20a746798cf10ef639dc01388c31d8e1c3465e82f91d61103e746867d0782196411e8f41053a1b7448a8881081e3d4434f95ff1e922f74796440f8cb2009c7638f630d3e103a4a4c6c71d2a1b1c4a447f18d4a1d5c378867d0cb25aec48b89250dba515c14e87831e551b2674287db2a563a62363ce9b1d221a9474687570de219f432c96bb0d8e245c48a9195110246bc6e289830d923a2474c88c325b239d43f88e7893075aec3c1d27f26351b266e291951d1a19f432c96bb0d921e0c7968f3511864b647548ec30fe30be4b4f46c99d1a1a943788e9f046e0a540278271073e4654746867d0cb23b4c6e289831ea63dd424696910f2a200a363c4971d1a19643f885ff088a17d42f6823d1da63aac8f496c30d923cc4a2b8e7b0d8d3aae7b289131ef13a461e08e9102763aac27e8f569d5700e439e96bb0bfe17d4aa64e91ad7613a273dce9109ca39ea74fc53f1d693a6e1e08ef09d1b499c7af926712263dc2274c4e92d91230e01696b687830f044618ecf1d1a3a563ed8f409d1b3b3c46183c11293244c4a44aeb922a476436049498fb63d12489c77b1d19230ea958f088d831a9c9d044bf80a2008c0e48084881f5aec2ff85f50bda17ec9338aea87833a5448986592d760f046e2840f1ed63dd435396a30d923cd425f89150d821b743aa8e8d1eed1b0614a8eb91d3112fe3648f3500ba1a9c3f7888123b212fc2c787cb0f9e1b041cf8f7324c247c414a8ebd1d3213f4961440f9d2a3c441e089130cb23a7c46189491d961dec207494992923d3a461c8c31dc21b263f786c9077e1f32461c7550ef609946e296a30d4e1964b5d840f1d36481c2c787cf073e3aac93082951d5e3b24b609195122e230c27e81e70b993b2675c8e889d5f3ae473c4e9f8782244c32c87ef1d1a103c74f86a71d921f2c3e6858f0b4e0efc7578f2d1d863b4496c805b25913b261e08e8d0d923ce41e0865912263a342078e9f1d5f0f046e28e8d00ba19649518e9b9d36233a755c8831d37465474d4e9f9e9e3b2c4a4d2d9118247644a486c924123cca4a4c7ef0f961f342c783bf240e3cca207c9130cb25aec3f78e97070a0794818867b0cba1a6c20787cb077e163c74f89491e9e3a4c7b48f33004e481c467919505f2129428c8eae9d3f13f461d49499d3e3ce414a96be91873aac36e43c19d2a12dc32c96bb0fde17d42fd8f4d1eca37147b188c31d923a5c32e87cb07821f32461c4b70fde17ec2fa89491e62230c96c4ed39b8a3d0a575cf5f25fa2baa74ace951d9f244c77c4e959d9e244c3bd8e949d9f3b3c7468ef49d9f244c74a8f6e9d7313f475bc1e718753aae74f82951e713a563dc8e951b8a5aaa74dcf771eaa5b047674e9780864ce274acf6f0faa3dda746c7ed28c1244e48984fb0ef21fb44098f6697bb0a449384aeb8a323aaa489d6bb265d1b0e3838efc8cb3133c361865912262f748d596ad1d1a2bacb574e8d8cb2133c5ee91ab0d86244cb568cdb95d63d6a5eec4cf268a2f744894aeb8ca22baa662c6b90ec52f76b5d85ff0bda))))) (q (q (q (ReplayFast.packedGroup 6 0x244e78c89131de93a462ba8db78c1e4f2268dc025009a021268cc67d14e529c65388d1b1a2a1c1c68c4d1b8e1a1c246db4a719b72346c3858dc894db29b43848a7086d70f047488f211e4a0dac7604e919d9a0da41b68ec49d0f326c22d8c4a9cf738dc60e8db1262a38b2576c9ad1c592ad6027947c954b14b490d4a9f8ca2174254cc28f009e0094974947d11f60c0c09091ba94fb0c5ca3d4a7987820a5414d8f1c94e70c2c02a91f694cb04d48a04a49ab4e22d251cc7a3049d288615d9276941b1aec3e549d1857230ea4dbc1372b15269e3d88f7693431b2cb35498f806e01840ea809892e305148b189678856085a4b2c44f0c162bb410546eb87da3dca33ac153040d19ae00680d723051646298953d101912a600492408933100c98944978b2641f224ac2350d1a00cc9e244318b221792006ceaf154a29940068eab15690036532843113a211c47578aa50fda12a44b88a990c0a003454f849503f653841768645031628844848a49117a28ac2438a0d0896455451c400d9d5e2a94532800d092e126431a8f650a9912a63358a65136e113c2548eaf154a420421889d108e229f447a466b9d5e2a94532843113a211c44c7940d1472112c32283ef1ebd12a67578a790dd6299421889d108e22a9453e800d092e126432288fd226608940798e870a99125655289a7153e26dc5529693136e25c45528a65089e082ca1784950951198e45e8625889e5a5a218c1fd08622a9473d8966886318e44c79143233a3d3c21889a71d222994b349643136d10c67a4898f0c4a3d3c4c7866b0cc619d43e588150f5a42cc858843113420d4420193868c4b41fc3128ea912ca29ca8a2c735101941fe83f898ea27f23b4471507f8b8a259a4c7d07f14ca191448488bd1d5a263a89ac7b922b11d963048f74895312a43b28a0d1e8f2064a4c44958162080c24c849509523d1c3b2512187f658f2875c44b07da1212842c44d289d2ad654c94a115691b0e31b86c2a103159cb0a507f9d5e2a92838c77b103140f682d90ab06163ff2813c84b0c7d0f0e1e192269f6f05341044fb388b22d727c8c79d2ccd3db6aa1828d0536433a767cecf20953d5e847907d1fea24dc8284f1b9fae411417190a09df33f3c81e82e321013ae63d689e29d0f18d42e34aad8ee61cca544ce871ed91d9654489b7018225c2006c00d0eca156475c4a33ac525122338cfb10ce23ed2361c10d0d8528ae23894d493c7278c51591210fae4382515c7d50fb643a24f1d0e7224a1f6488f49a1945628ca338c4d11f7515062378486893759d4322443194921f0454f4015ad9e235a006c66b0ce21d4c4d08663092e005400684950a822ab432885570c9a154424d87ed22ba10c437291971e361d8419489e289371934328849b1eae457433586630dca125c24a96a91df13d5e3358663092e1254a2c9301092e12547ab4ed982a656da4f1d45913c52ab65528aad0a9e206475c4aad8c8a23fc4a685411f223b645568a651f662a2275cceb914f13ece7bc8ab49d0b116496044a9956a12a44db4a7d8c5627424d0ca7d155a19c4742854f1512198c3988ab50e0e26848534a7d94fa150476c4a7d8dd629f44b38aa51f2319c43358753233a27444db8a890c56524448488bd1f0629927c7c0c11fb93e0e23881949ef311449f54f7588a223d27b9d653226a513a7b8c181205d3dbe3058f6b889e48da7b4c6091ecf114491b4eb9892a3ae483d49a78c1618144d34f6581e60bb27b1c7a327a13d7e29184849eb7581447f4f598b9642527abd4691cf93d569c288fe9ea7182c49e4f518e4a4f52436c86d0c893cb6af4939d1e593d3e24b8637034250fcb184f4da90e507a7a4c6391db13d163088f438f46456a7a0c62308d24f54ab88f3c9e7f119c39388069e7b1c9ca5e4f3b9d7e4eb42c44f3987de1e7c22888bf274e255c20f94dc9e6b1bf42994f31a29e513a797d3ab0fc93cb639a93d49e5711a410d4f298c425012782c81903210ec61a483dd0f820ec2778c45127753bb622b916527193b663f681fb0c46457276ad167041128ae3ce8a2a9da71144ac44eb9892e422475c84d1213d28ae3cf8a2a9da30e6c0f283949d9f3e7c146905c9d93424475ed06306d240fa537cfef2d1529a647f894d2719126e5348a6f0ce2198c24c849b14e61cc43838efb1ee21802754c61b0fda126424d81fd1d5128864e880fd14413a163758a788eeb18cc30e86528dd71bac3ba82bd1d0a422a754c6330c013a362f382169d0b3a14268849520e53a1624b907c8dd7125c83e84cf0cd6198c37584951527422c26890728eeb125424b8a9321d6133c33586630dca125424b8a9321d61dd443b4a939d0a2a4c3ba8e8c9527125424b887694672a4c3d18a329d1b125c24a8fb29d0b198c33584cf092a125cb1786e51f6d2a36839907d09a63e4a517d69b0c8926863f9862510211b0e23e913a8c4b15742ab89650fe612a431289a10c3a126424d86c3136318c430046c38aae259453787f30ce2198c2a88a690e621b0a312c1fb0cc619d44d887ad1e0d12a631284a912cb3aa451789651d0a3bca517c4971de2134475c8ef892cb259424c849b0c96193c30049659d0a4252254c625099e125c24a8eb9095241c483a84d51f1e41cc4b2864511fe25348a28a2f03ce1f6c82f4a2f802a003476149658952) (ReplayFast.packedGroup 6 0x249c0f3903e94e708f411f9039052a41043bb904a944f0484005801901ce265c2308469048e289451883d5091222d44a694a11451265e090800b0032039c075862103f619b4332823f002619dc121823d042e27b419d847905ae3b74770828d1cfe0784493497782420c0c19d40bd824225dc05e833a8edb04840fe952114e502f64bb8121144e0874a908a09017e030c05e80b10016004c3b68ff1024603f47c68a15132e2ab496680988edb25dc513876d14112ab6061854f14291db6090821d2a4208f415c83410ee61dec536876c94e73b94a2e82b91cf929b60918f9e944f273431c9143141202fc06180b1150a526c4d94977941202fc06180bd016246744e68977230a26ca4bbca8514c211c44d98ab10c4208642308a351dda2a523b6cfed05c63fda05eca0907aa25dc11f8241048608f41cf80c3017e4cf43b683cb07922ab476d80bd14da29cc1718edd144d29ce12082431dfa289e2238565144d29b611e80b10242002c009809925423be453682e31f2e1de484b4a6d847a3e243bc930d29ba410205ec23d1db602f405f80b10242002c1208013048629cc2238d191df602649508ef920860b8c7c4898500f629b24c2c9850e12261a821c3d50cda08fc11e904320aa3e5c930888323524ccc8519337212f4c3484b94dd89aa277a77dc24114e6090c11e8edb29ba111a76dcedb05c63beaa6ec0bf0186153c513549b8016006ca4d4a27934625fc2308a2707da2932556d33d07aa1db4556549b8c42250a556d49b155a1dcc05f80b10ce6199439a8733230a537403d854f133d2ab605f86730cca09041218e7f1cfa111c68c8aaca937048433986650016004c04c87730a9e1cd268cc46308d22664a6e83ed133929ce3398665047a1fb476e873305c63bf23b6c0c312ee048421584792a5a048c5398341047e002c009823d0eaa1db481c8f89057a02643b987692082133c8218d1920891db6171876c94e702c4a79949b13c91db611f800b002608f453980990eda0b02539c755047e133c371877320aa425c3418a730ed24282a96c47b08f2548411e8fed05c63fdc3b983408edb39fc73e8f9722ea1db4a7fc47906814cf699e80bf13654cf605893ef230a53fc99e8a312a3f1e8c547533d81624fbc0fd83d5047e090c061801b0cee08f4a8f8edd2a5a188496682191f1210ac09183c91fda069c2bf850b267954b651387a514f54b3611f82430c424b3410c81d52a5710ac1e4551f86d254763ce8a28a9ff02c49f786650cee46143da8673047a411c1718aad214525dea8e8a0929fe030c1448121047e08f44bb8403068a547c3bc87732d3a425c1719040aa3f0a24090800b0026026c0f38565047a289c123903e92ef25dc1448412aa3b0a24090800b002608f411f8fef0136547481c829309fe4102a8ec2890016004c11e823f1fde026c145829909fe414aa8ac479064d53fe1448121047e002c009823d0bee5a2c27f809a92ef25dc14481210016004c04b94ff1f3d25de058823f047a01cc03c8fef2d16100ca6e897708c20864061862112fd53fe11f823d12821ddc1a254f393a602fc4c954e38032004c005824123060484073823f047a3f347e48fcb1d4610042019175012e118c7bd828d13d6274ca7f8992a9bb25cc05f8976a38309d48e05489818603045f04b2780562c9a577c02b15dd51f66ad8d4b17c226b45b4547b801e0014074514983160f743e08475229151cea398222a78f0d449e3546986a2100c1cb54618c2a0304b2d48278fce183c41354578c2a054c33a849f10ce219446f88ed288b14742f18586a88711bcae7540588e254b4aa453f3830253829e4c10f24ad4f1623e810d04514ee640b90a6a53b11f494e53b5893e18342c653a7893e41ea9c2c49f20e54dde4258126a67318a440553138f461622982c57d035616da291c5230c814be63159548a5af11449dc8486a597142c234872f22e203942a7941923154b26261964a822b0b3c068811527e54b060a688631725217e0e9885f09094a763199177001a08b2437c47110de088a7b9c3fb08a23dca708c44f1c214a1e9578b5c9e7718440ac8f3aa4ff0094146804f291209c293dc091011a0072938c0a5007a0032933d13b249310ac10c5247a9fa508a920c61b0c6611a410b8fa5288e45dc11680a5001948be0a883ed29fa081234fc02f232a46a476b869e9a37070c68d4f8b88a23e2a0aecb9302ba51ba915c4512706453c769521b8d8a0c6473a8280a30f1a0435287570a32461a906c0410a6212d489ec69d10190036006913ca3ef0034b1951e9801a55528f1c00d29e50b4e00682d2a3570034b084fa7801a3e9a8ccc00d2a29460e00695f2a2cb0034a8f5163801a54da0d6c00d035902ae00680aaa2bb0034965515b801a56ba840c00d2a7d1d3e006874e8e77003439d4749801a1d2283fc00d29c53dde006922e9ecb003494e4f4f801a48aa088c00d02210b5e00682d69e9300349da4f25801a5112390c00d0e413c860069442819f00340674f1d801a48320b8c00d02e119e60068678803b003400e4ef58d52013c14b80251dea09c478e83e901093c7634192f910713bd60278683052e00944418889235220ec12783f501093b363bc86e49d8b20440c84ec185464c12274c2b509d13abe0ef84ef28d6173429485250b393aa603182ab253d)) (q (ReplayFast.packedGroup 6 0x28d20e8c44f047e090c42d88b5289e12144e6846b08de4e2c1e583d3143a262c0bc9379072207444b68a3500f210044f64a9b8c2e113c923896d153622d4a278485139a11bc9bc8a1c953725349c08a94881f19dc33687cb1366113c121823d15622a6c5228edd0c2e11b43e086252cb6103c52b88b50f221e7c4318a35172605341cd845f14120b8c8244edd87c629124b1c9692702258a76dc45f06013a0e1478e829daf0e948594ecd8c1e1e748ee4ebd885654ea753c6091d4711441f78f31117d39fe30495f71a33463485a4aadabd21cd2437c86f083e4b72553c34925b9295e52b848484db062c1364a43889e4a1a51fcfb9206a070c80f49a58c0a26924e0c47108da2702514c62b133318243204981947e579c52149798c122e6a2b2c56512f226022b2c565133228a252ec6231e55280652e8a0314021c1c4fb4a818cca19dc3d94a73851219b433286e694bb2974553870b150529763868709150127c63cf951c93b3077c9e4497992f205644b9499982a226924a0d69d1282414c1469040930b19b4332823f047a412c82e828f051a427c9808f9e92ef46b4940486fa71a453c875456582a605544cc42d18c5a060443742118016006406c957101d5083e4ca80c3134506de005801901ce526416840bd88aa4a6a03bc1210016004c00c80bd0aca01dc1088791041e06dc8f480e71f9a0af43ed8fd2836f28d410782110f2201dc2b280bd024208f41ae8977012a26140db8ec9047e002c00d824302e6265c21583cb0b4e0f220dbc121047a02f403b8211130a083c2b289770f2206da4c3c1fb0fda11a48ba41b7812a06da1b5c66d047e19dc3e583ce836f002c1ae801b02e6006400580eb0a16039c31081fb047e004c00d867704860dac4cb842b079206dc31c908c930b3f241b48fcc92ef048403b820f001608444bb9319047a3af24bbc20f0242002c0098099047a01dc108823f0486528c09092272a4225dc3d18a1701fa271a4bbcff106d23fb2107c23d0aca08fc03b82c104220a2405e8013073e083c7e48fcb1f9a3dec3458369004a093c43a888124c22f747e78fdb23923f42107c1210aca01dc108823d047e0b043c8800b0026006407391e913e21b8c4c28977047a08fc005801901ce0b043718985130e1e7c0fd866d0cca19dc121823d08f229741f78ee920760b5c1b6820f201126160fd87ed08d253fc8ba431f8fae41ba108c0770aca02f418f898508f611e410849978016006407392ed01d5261e11f823d13b10846090842b130e0844332800b002619dc00c87ad0f66265c4f8809902ce039c7e849f18cda199411f823d1d9a0b024cbc121047e08f44cb89d985821b8c1a0499780320484005801b012a05bc8c2854f01d5084621581210cca002c009867700321eb44cb80e70422567c00c8121001603ac11f823d058214bc1a08777232d265e3368665047e002c00d823d230a05bc0f182c109f63b324c3c1212a4219940058677048608f400c83930f5e50240738fc91f9a3f147e38367130d261618f80bd0242199400582410cee00644c280e71d4e3a8c9544985847e01dc12183cb0cca19dcb5c81fb0cca002c1208013048600648c1844708d248b218fc1210016006405e8fd901ce3c240758f07063e11a48ba8f0129fd0c7e00c800b00ee004c09080bd1fb2039c8f4906b063e261423c95211ff6261c1f795f91385261e4df80fd141d261618f80190016004c8f48f09047a411c8358f07047e090412183c9088e05e4107901506ce27c45128a31137e11c4a6a8b9b1166174c91a431f8032002c00991e91e1208f4823906b1e0e08fc120824308f6528c223820f202a0d9c51283fb12f101de2b286650cee10044cb87af130e04840058019073e02f4202807701d629cc23c8985060608fc82c86730cca0aec15c8331063e426c7cd873321521aa497492552145261611e90470242002c00c80e704823c240fd8243088e083c80a802f060608fc82c80eb051219cc3328ffb00aa0aec15c833104d6426c7cd873311061a0c35490a3232a46a493f89851dae2762539c121144f154c1a049d9857614b484d926b20ed265e090800b00320e7c05e85650802101403b80e70036391a4c3c121001600641cf80bd0aca1004202807701ce03ac3c8898708d2507c78085511031148e2918488930f1594200816d82da25dea8e8a3082db1e7ca8f407782da461403b492793e21e7c50140778cca19dc3d78fd912ee261c493807705723dea4c3c23d1f92002c00d836d02e63f1a4bbc9790f3e261a0b6c23d1f921994005801b0cee05b47e3802f124e0db43d98fd8924f08fc7e5823d1f920a2415d82b91fa63dec34186a9009e536a2b2ca0913da249c05e812112ee002c00c80eb047e004c121823d06760d14913899720763fbc2b2809a932f0d1411f8013047a265c7f7828b258e07748284997847e08f42fb877720dd25de11f823d1f923f2c1458fcc924f02f43368665047e08f44938fc91f9625dc147828d1fa64c047bd4977817a249c1ea812112ee27741a2918513263f74923880f0c16279a4bbc97713ae11e405e89271d4e0f544cb94e313b9265e05e892713b227ac33286770f5e1e7c7ec4927824219940058677047a00640738997041e11a4230892713b21ebc91d877b0689249e0908013047a0d145138a731f12) (q (ReplayFast.packedGroup 6 0x48400c836b2a061dec99f436b81d2261c23591311412083eb3894d4836f03a4234897704222062074c76d233a15a41b58845132203a40db897d12d106de058836b0c5606dc4d7876d048208f410789a308ce181ca48830105da240c48486fd065203cc41888bd0eb6264c39e94a91236266a074c845024208440db800b003225ec4be80e910323f724bec569089a265410881b71e8d25ee422856913220dac4b4c9a5246d21162b4836b108a25944e648458ad20dac120823d0162030405f8f6f108a27122b4c36b048208f44ce89c30c5650b44fa84670ad202c40608969060115a61b5862b036e296c4ce942d13ea119c3058643120220bc481884711fe218c47e9133048608f410582070252105422a814d044628941cd81c30ad21e444be8403080e28ecb3b89dc908b26ec233897a8edb21144c5876d14c1262e4c58a60908b04840db884529320d02422c211036e20621b5c211005628b44d58a5507de122445a8863005628b475f8a8a836f04840058019036e0cb40738553041e0cc411e8fc9047e3f2c4f68779197d06de090836b0ef606da1b5c99f06d6154c107823f1f961da47eb830b14390dae4cf82110aa621144ef836b14fd277e4d9861512792116107899513ee27d4422956e933f090411e84670e4e0c024bbd185024219cc3328977267e539c39a498b950a509c4d9497f889e5a1a4bbd3d5036d25d6226940492c7266c05f89f288ff11a43118f4c86d727dc52689a3142a182c896432188aa525a108c1210032186c1b5846904220364407957129790846530836b130e25d4108847d08f2258c24488b710ba262c52289cd02fe56ac2ab8a7484230844530897512ee1e444c583fb06421ee42cb432194c225d41b5898708d6262c1fd847f047e0c841e78179091222cc89989cd2a462872190c36b12ee0c84540897786d604844bf421186d6084450e497586d6261c090897512ee11f44bfc259068125de1b5897512ee261c23f825900ed25de1b5898708f20daca078a35152a29841b5940f0cee11a44ba861b101a1bf4a049185016216444c3846b0f46112ca078efb0cee19b43e6814d047e08f48359077215e411c82c848503c2075c34686b3116a3e6c81583ad279a49fa4bac6650cee503c3d9420f93e2083a4b9c4630f651db62378a1c8ea75494ab7436b8eda0dac3a989b3018219447e847d1889e48ba3b6c55115090dae30d86310ca61db42e085510cda1d4c33b897303ba079c1b587d1047e3b5c4cd8f8f147925ce11e823f0cda157433285570dca25044b982c113d2277c36a909e92e708f411f866d0aba1994318861b0aae1b944a0800b0aa212c409080130ca61db42e084cd0cee006c2bf81c103be3e144b989751cfa3bac76f8eef28b23bdc992934e92eb1fb411f82410486111c30084670a6e14e4193834092e70f5430d876d0aa2199433b842b08d620243d9840713ba264ca3089e48edb19b42ae86650aae1b942a8875302421fb400582410026090c04c8975261a0f544bb846706521db4223846b133e25f44b9946112fd267e4fd8a4b133e518453349fb80f63e7a4bbc61b0ce6199439a8077232e118c2064975847a08fc090800b0026026433686650dca25044f489df12ea1b5403d8f94923708fc12095148ea7048400580190aa203a2108c12108d23e943a9880f04211d4e2348fa5016250244c3847b0c62186c3f68a611dba1d4ca04861b0016006ca0f906f1236194a3a9c6770cda1f3440c867306061d4c11f801313f6298476e8489117620cc09280f3061625dc92b91b9209925de31981fd01e6495c328897693f71944847497b8e5e0c024b4c72f149921c607e8870826b10ac120823d066a25ec180813512d1271e0ef8410938308fc11e9057208a0a3c84c49b993ba26e44c98f6f13cd26fe2278615041125ee19a813b13da19b411f823d1d1e25024b4c66d0cca08fc11e86e7128227b23dac45d090e22ec47294af13f515a6121823d081f117c1c941d1946a006c0058175136605b433286770f6a557c54a411783a2103c2b4811692c70fec1f1897a8ad31994005801b0cee08f40b795348acb11ec70b4117956207444d9816d022d103e55881d11366159455883d503a226cc332800b003619dc0b787ad1dc22a6ca3e41d183a23b6c4d989bf080627041ea844f0cca19dc3d6840f151e185c24288b510c62534104814d1dc227e4758912b14f615a44b1440f8cca19dc3d681d11db626cc4df840313820f542278611090a22d44318209029a3b844e3840f140644ac2b48968938f26cc0e88edb137e0f5420195e7138311aca1a89c0937f0f540b6844f137e2a3c52b846b08e250d44e349bf889e26fc5188ebf1df354cc431841f26a526fe2278a57262a11ac2389435137d3b6e77c81d11db626ca77dc3ef07c6288a76dcefd089e3bec51883ef090222d44318eda9df73bec77ec46b08e250d44e64efb8c2e05b45cd4ef9956208fc0e8953b08565894a1a89c1136608f4541c617089e121c5418b9a9dd31dcc18049f1817e03044fb456593e2045e2b281169dc3090c11e92969db73afc5474ebd88024702541c791116a4b041cc440f940652fc54141d19366103c33b866d0f962ac40e8823f04860f541f783cb1d7a28d20e8c617048208f454d8a0903a2218c4a6946f28ea22fc05886fd1db6) (ReplayFast.packedGroup 6 0x427414d80211fb60274277802e813b012c84e909305520d3c7ce829b202e027442b91a90a5a4e8ca3590ae805f098482d82a921260d3c7ce82fd22ae42ac025909d053600847ed927d214a1bc43ab8683202e00bc11a89e11306245c8d488032746093c3be90af06ba54f217ec04b213a0a6c80b909300de01ac843902d09aa346c41c84ef23520bf44cd434f807613dc0f3883e8043098482d82a92126405c01090af249a3e741a785431a364a948168ffd1fd229f21a7c04b213a405c04e885723520e32010c26120b60aa4849804b213a405c9d1887510aa008404e834f1f39027626782a909aa421c958928d12b2514c8164021a02e4e8c43e883b046a098482d809d1f3a346c010902d03824a9a130c04b213a405c11b826120920a3c295809d1f3a13740208fdb0caa42bc9d1887510fa20ec9528ffd25b6262a32ac4dd00823f6c11b82612092012c84e828f0a5602747ce9093202e3c3478885431a363abc8164543809642743419017005e20e441d91a9123223ec12686dd05b642943aa92512165137611b82612092012c84e828f0a5602747ce909309ba42bc34e934a89bb013c025909d051e405c84993a310ea13bc26e89a2813b405c0179093007613dc92682b92586079c8d3809d14ca27848578ffd205a01247ed93a301461b1a295c2612092424c1378f9d09670ae41a7426f899e012c84e828f04ca013c26a908709ba010429e8fdb071a21d444084b304dd0e36849824d0719137626e90a50a560b8c9758fda8a57012c84e828f202e00bc13288fb10ea2204137853d096714fc81e4261ad6609821a7c4cf1d6d0986350909300964274130829523d63e72130c0470d420acc12f8f0d04c20d3c97e8fdb268e42bc849804b213a405c2598f9d09ee3ada259c67f216612cc010883b12321b743aa84e18ca22062259c1c1038610441dc902c856f1aa4352905b215601bc097c2a922ad040e40f84be8103482482d404b825e405c025909280ff0204855404b89ea3ff425994831fb641b401487591f3a267c03f8289056e0ab4025407f89663f6c3bc86930fd6331427086bf2156421c82d82910205012e824836720b63ff402584b31fb601fc41c883723522204124824f049a0b6c32a90a504de519481e412f825e412432c9092825f04bc8e2905a825f262c0978f9d051a08d43498f0d1e22123c35a84b309e23f6c2a290ab2126520c836852b214a1a1c171824d0de249fc43a890b07461df481685430a7212b48fd91b48a5713c4295902293474b6c843499f8392424c8ff901693374e8c857412f80be04bc15e92f0932b49344c9c7db215d262e29f90868f0714f4855438da61242921bec28913161e0c857936f26e60e341be906d29f21e4e14e8f9c8f071a94340848d0f26213411b878320b5262e9ac9031215e0e143ed906c930f13f4849498180c600e418e497d8ef60d0a4bdc61102b216224bbc4692c6d221611582290bce49222e4c6010b3e19242e447638d721a5415b876282070c2c081888526cd25a6b49944892b71904a4588fe92730fbc0da426d88ea09b2375c44b0dd524ae1e08ec08ceb184433a491b82b23d12482c1fd22a522ae14e96c490c318dc98247a7930e4902157c2af19b51d6615e8e7686db1a34b44425186da094238cc3c11d01159e1e08f228a1f114c6a9442783fa1c621d4c46f1bd10e6ea4a850e86c711848fb42d38e920b4a1a7c3c123e50c761e0931e86370f048664305880e55d2170c2431eed039623491710e5e039469993590e9509c63028cfe846718143048cfc836b3d7c320416d86ae066491341358fda560a099d1bf116a2534a508a948037298411f905d08d610ac33686650026006c33b8243047a1144099847d08f21f3485987ad216205b4a9d839b07aa053424288b510c62e4c4d98167036a40bc1d689808267199433b8e89142d04b6339866d063a03a4096813b1f3104b6074834f0ace02c48c280e9120a08f482290ad026a04cc146827105c23c0c77f846b025904ce07481331ff104b60968845115504b611e9045004a241414690ad060a0b8444d80e9026a11ac2138417090e22d445c8863106208cc7fc830d063604b450d89ef1fae0b8c1b1875910ea2204974423381d208cc1a7c1391fad08ce856823d208a0c14058918504650c16343868b07524282138c2dd060a274c19789ee8467028c11e9045004a0a3402a90ad0fe619b4119836310ea21ec43e8271127220ec84c875d00fe4a944ad89af099e2074990933706960d3c3d390a886c7093412790a106c60ea63fe90a884e31aa402a887510fa220441d8271254a0ea41d384cf09aa42ac81492a12105159e07490ad026a08f4822842b0ce6199452d88610ffa1cd4854891b20d224ac4ee82bb2132159c36a8a4a925719b41448e8f1381218607490ad026a27d411e81391e350b8607490ad026a08f4822846b08562184459892b05c2121c52d89f50eb61c2c1718a4d2bd22674b328611149d246e121823d07aa0da41ca8a2485c308f482280e90ce6199448d89f508b20b844ce8aad2141246e07495c710892416339866d047e41744829056908b113422789948edb157c40c456981d219cc3328f2c81d303a44b6421190324f52074ca6101d208421b5c3d70692572a108c211154106de8b6905a81d306dc07484690c46)))) (q (q (ReplayFast.packedGroup 6 0x1a047868f110dea4fb41799049215e0a6c51c424d82723f6a0fcc02d1f3a00bc84e802120f2233c49281f905120a7414a829b0dae1b44836905b2092071c7868f1126364c8c181831905ee0e0485593e30e8a1bc485241f9a12620e40109079005a3e7401390b3153e0704042804f009a014482d902d1342421a0e3d3a1210d0276017909d06060c64974905a80ff46548d493351eba144c16d85ba805b424c0109079005e427403f905b255a42ac0e395791fb600b48c390a5013a41241558063253e405c8fc90af049a41b40fc87712165093603f905b05563ada0e3c02f213a0a240e39049053241b475b9092838f01fc82d809d82760a9a041d57905564c6ca86831506064a341cf86cb258a3ff44ac858f00c608fc017909d1d52169480b902d027a014c041906d28a207141ab8193003a215c01c91a912764122041d5791fb6028c0109079005a12347868981228241240908235104901fe03f904901065234852408380fe412401c802f213a008483c82b509d204ec61d90870136020c8ca86c91fb60be4abe964725de096a041c05d119e4a8a03fc02f213a1aa40109079051e01fc8438083122e484c04e90a50eae1e0a04ed093038e00bc84e86a9051e01fc84380650106245c04e90af004241e49098755253e405c0fc8eb720d907e6017909d004241e449d90b310fa1ff44648f60838f00bc84e86a9051e01fc84380650106245c04e90af0d2e008483c92130eaa220c15c906d21264a0c81690b30b4a0774b3587fd0b9e199c2a88730813b008483c802f213a47e43ed9093202e41b415c929e810701fc843802120f200cc017909d051e1a048ca91a91d8e519c47d824f01062454440809c8207167c849409d84ca14f429f8ffd00aa0722041c35d05b6144c017909d0d52008483c92130eaa1c2c3d190a526ba42ba040c66f0e6901fe0109079006600bc84e828f0d0201fc15c906d0102233c46b91a91116093c1ee9260810300bc84e805d254501fe02e802120f200bc84e813b254600cc14786a9119e235c46a91a91116246447d936724260b6c1818755067d019e92c90aa805f00bc3ac8f9c805f424c017948320d900be017905b009e008483c8027052201fc0338889107623540429093038e40b4275824c80ff0274824802120f2133c26990870d7a1ba2033c067210e00bc82d8291009e01fc29e81c880ff262c033c09d209208f4017905b0522013c0109079004e243c9b39261205a0c0c1cf808111ae20f403f80850106424c80b81c10242010c0a081031e9e019a081c09d209200bc82d8291009e072427d8762810300bc040409d805e416c148804f004241e4013868d013a040c41c8837232a46a48ec8f5d049e4ccc1af836503f214fc126d209210d07e6857869105b6008483c93350a26519c8ec8881005e416c3468237091a3c2c7878ffd03921d8485282df0e0614f484386b526ce481c48583090aea22bc0fc41c9a0b642ac81e9326820700bc82d802120f2027414880271292424c81684eb210e00bc82d802120f21a343bc84fb260e093c999835d215e50ec99b409d805e416c148804f004241e401384cf09a6421c84986bd09d614fc3bc902d266e0e8c857933310ea2204135853d207900be156802e80ff134c25f404b8d221de4373404792920a5c21f402fa65e13ec8494021804200bc84e8693008a13c4944402f805e13bc849402f80424cec85787db008e41b4025802f0552416a017d06d2126012c15c8f9d009e1aa404e802f004201147868f1103ca413c9de90a500fe14b42928529028a05047ed85c9205a0934a189087197a21d204ec04b00423c3478882b91f3a1354849908703ca01fc82781450a4a14a42e4404b80423c34788804b1f3a027482d810309aa424c843957712b21664a3c904e8207027482d823f005e008499d90af008a040c849904f25124ef4676865d0cbe174430c879d0f4633cc8d58cce813b008404e810383ca424a04ed093013a012c7ce8021008a3c34788904f2512197408184d5210e4d0c2664103804201149de90a5209e012c7ce804f0d5200bc7868f1116b201fc29685250a5205147ed85c9049a421c43a8cbd028240b204ec021002201fe02291bd209e05bc1c1852d0a520862025c02103c230ea017c02105120274836802f20920a6c1478f9d055e416a017c6a11d2d0086025909d004241b403f802f013b0a64023402f804241b4025909d132601fc0179087004241b4849804b213a405c9268f9d268a135425f8b05209101fe0179087004241b4849804b213a405c26784f71f3a0a740288102805f424c26f802f008f4d14824402fa1260084836804b213a00bc4ca8f9c805f00bc010906d00964274023905b04de3bd2023c02120da405c0e4804b213a24ec43e883b10ea215414c909309be3c3478891172aee2564816858f0b32013409e939f032604841cf85352d424a348cd9479234100be010906d2126012c84e90171e1a1a9c35486a5210e416c85584df1256445c4ac92ad06324124816858f1f3a466c49d804d038604f41cf8f268043012c84e80210d4e0adc8434021a126012c84e90171e1a3c44130905b05520d3c7ce80210046412402386a1263a24ac18e92fd04be421c034806b1fb60bbc26a8ffd205a486c09181c300fd0086849826120b60aa41a78f9d0096) (ReplayFast.packedGroup 6 0xf5454141bb80360cc44b68077036e04cc04e823f20ba3c647898f1508a218243f381bb038e58f41ea81c9141e288c23782c5237e0e848f041c9801609040098243047a00642309199072a11acaf541c793de11bc5cd879d13f106ee00d833112da01dc0db823d02660274825860903764f2c24441bb87ae0da4afe8a10826706dc04e87e70266006c4b68a55037627f40158077145a290423683d7069252dc45a81c713ce0cc450c8f132b4d071e11e87f6837704cc52a809d003625b419b832d13ce2864237802b145a0fac7768a8a836f04cc07488148267157400dc01b1551040e789904b1e2e4dfc853401b803602760748ab0803703a4409809d01d2040c5308f191e2a19b43328677048604cc00d91e303a1045e33986650e62429c3838a4d13ca04cc1948a14820703a404e86730cca07ec23291310e62040c099801b2acd040ea758a4c813b03a41a0809d02060c0c00582410026006408b8709036e006c78c9182836f199433b87af124e42c2097c47d0c6655843ba41178cca19cc39990a6820703a4409409d868203a44b6809d022e040a04ec09d020727d4a60899c813b26cca6089fd1ede46744dd408588c2059c4cb93ee81070fbc778407f8c124b5a037cfff14da3f72031c61f101900be09e8053103900b602980a3104900860109079005e427401684cf09a2135c8438f9d2126018c04184e9036d018e017909d004241e401684d71f3a1344843806309d24122031c06320da00b4267802120f200bc84e84d1210e040c84984d71f3a01bc0ee81e3205a405c49d887511024c5c041905a80df018c836802d099e008483c802f213a1344843810309ae3e740329093010604ec82d92910132405c004893b10ea220498b902d0b4a14fc0dd4063805e42740109079005a135c7ce84b3212500b60378f9d005a008483c802f213a018c41b91d90d8201fc8434063805a018c03fc4e52125018e016855b0aae1564010907900de3e740138063005e4274843850100a21a9c8fa934f2546070446788d711aa46548d4888b12323b1c90985cb0c6a01fc7fe92a51fb6021439e809d025e1c2c47d904905f20cfc15982a320da416c1f4925a825f00b42ad85570ab2153c0378f9d214a126c14c919300561cdcb1d8e46810b00bc84e90870d4e018c010907900de3e7402892a311aa246490988cf235200b42ad85590a9e42ac2a68757214a0a648c98527288e1cda03fc06f1f3a00b42a791a900c600bc84e802120f2484c859919524d6156c2ac80270a8a42ac3ab90a5053201fc09c8737209242bc40087ff0fb64b64a80906d26c2405a033ce8d0459018e03190a500ce01bc7ce406780ce416c144802f213a3c34788829d053641b4042904880df261c0164067805e427414a828f1f3a52348244063805a00bc84e806320b60a540334063805a00bc84e806320920a6c033c9871f39018e01680670512008483c802f213a1a04786806322ae42ac35287570de2260418e8f9d007e3f6c36485191182231446491d9235e24841dd870f05b60df40e34067805e427483689870f25018e144802f213a008483c8f0d1e22003c002806900c601bc7fe8f9d210e0a74836931d025e0be41778fdb2436019c364412fa63a096c12f83770cba197c439828105b239d2042c69b05f64fb412e8007000a0e041bb828510e6199c16c8e7504fd00b60168f9d004241e4017909d0d0207e48ca812f210e021408181c9215e093485286c91fb6098436e8919107609bc83688ab212642cc81686512be109be09790870206008483c802f213a1a04042802d1f3a072485781f9232a093485286c91fb6098436e891910762454440826f19e246a4153904905522a6482d42a7804241e4042802d1f3a072485781f9232a093485286c91fb6098413782b319e10986017909d05120a7414d906d06224122126c1c9215e00bc84e802120f200b47ce802703f24654763851321661dbc09c41c9805e4274010907903f246543ed92d9212641b485990170ca207942e84103805e4274352878280ff46a40109079005e4274340824f0f4642bc3fe807e810b00bc84e8755025e421c0109079005a3e7401381f9232a3b1c28991a91e1a3c44859808520b6256429e853521561d5c85282990e6e1ffc0814085a12600b47ce804f04ca00bc84e802120f2009c85986d7025e421c32885d1038214fc29e808523fa0722097c02f213a008483c802d1f3a009c0fc91951d8e144c353812f20b60a54849824d24261d54859865126be15c2126c6a700a2245448c91d91076518c9a7858f253104be017909d0d4e008483c802d1f3a009c0fc91951d8e144c097906d0fb60a748498aeb215e42cc90987550272429432886c9049a15c209cc7fd24d104be09790ab055200bc84e86a7005a3e740fc91a904c21dcc09c8fdb05324cac7fe88c306060cf214cc02f213a008483c82db05f6412414d8f5c82731dcc154813905fe0d12130c02f213a008483c81f9232a42943ab86f10d923f6c130826f8ef642ca130c02f213a00b47ce802120f207e48ca926b0d0212346788a6b0536200c8248795062242ba097c2a9005a3e74017909d004241e401381f9232a3b1c289926b23523c3478886c5025e0c64140800f000a0ecc1db876904c242943648fdb02720bc40754261804241e4013802f213a)) (q (ReplayFast.packedGroup 6 0x1ccc398841d09211cce21186730c16109424847318ce618ac53184230ce6182c47a47218d3a12b2247c67314c6123c54e45698ad2108a38bc79128d11c0e058814d14b91bde31b81c704611bd68af836a8dd31aec368c6cb0dcd14c629684b489e311a4298941909e22972070c0d301c20072365c6910d1e25da363c4cb2c951aa605281eb2ac600d400e466782ce0d4c9f78299034a02240f5400d82260032332c465272d167e0b581c88a63011499d93bd12ed13c62988976884713c42118aa2884f112c3d186650909108e2118605152d108e2138ab314c626d421186232c7a0fec33344238b3e26d435484230bbe17843158a37139e112ca04943f233a05345238a1f2cd2251c1a488b5113a569c1b58a0b0f220962362c623021e08ac9339447019a071a354c3ef146d167e2cf8a9c884f19cc54b842711d64cb2248c493092207dc31592e48d4315f40d5816325a11a6e0cc81a305311a6644286878216041c00e422988fa0444114448f952e18a424684930c0a202c247842311fe1f5cb03467f821650ca2f2c47b0e2d108e24984910c82108c47e841d0836179233cc47b25e519de3048d19117d108e2498491036a108c21292e48b3f167c54b44b588d2188c9068a5d008a51b425a869912ed167e4da859f156613c433b8aa2891f124c24795dd23224ce233bc629101623fc47584268b3f1234249862308d219cc31486052cfe167a339c4f11545197e0aa865e8cdb147489f8586884f123424984268cd7517ca35880489e313c45314667a29a2632278c4f10aa22a1a332c8e10775197e3d183ba8cb3071c949465592261802151c465225e034410b80df0545186630d880f0ca513c6278855d1555184e3e780208bab12bc25680052c8117263c8961a8a57019404c44f18baa184c29584f115221b54246848f0c1a172426c88db11c5184e2ea84f1091a124c2478491152e1b5430684d911b222b4475851b0b0a1bf43c889768bab155c53b45cf82be02aa2e4c48d0922146c28e870b016244bc50245bb82aa217a278c9b509e2157c4b745a587c2290a2cfd3cf042d166630e8465225e002c10b452b88a2184c295458b8f463cea2b4c48d092618440a98e992641150e3e7809c8a571234248870726ea4faa150c6d700f2091415044f98bd2592a278c48d092255bc30a896089cb184c26fc70725ad13763ce8b9a897f1c1ca3a44b3891a124c3ce860f23de528221fc45108e21d0a213c79d0c1e16121ddc58b0baa16321dbc7910fc90e9e322884b28810e8e8708fbb0522433a1d0c3a121f2134c88443a189ae1354876439587de21ba1c6c8712a910e0e8c7832087034e346db89550bb60df6472880a86e30f8c1f483dd16e90d9682f906509a241821b1c61b10190d7e0af8298869f0a2c466433f807613e492e416f807a512c0b7431d8c6606b411643118fe60d743cf87b120d50c263158ca685fb54c4105400d8c72142c31081c905ee10ec219822d001a085a17bc1fb12e21802177d62929750b7e3bd93d485b311a439c42d3964e36b210cc46504310ade21a9178802b017400a9208856b4024159c2b3056a2d1c0ac8b90856b05440aa8c1685672fd45bb81531b550abe37a86f6855304dc01a805f242205c44db400b801649c2153c00b24f50a8e005929c8533002c335400d80160032142c00b06c50a0600582d284df002c7d342618016459212fc00b22c506b600581ac8157002c055425d8016457212dc00b22b5093600590808487002c3a7424180161cea11fc00b0e9108f6005907e83f3002c21341d180163d920e4c00b1e9d04460058110838f002c79241bb80161c820dbc00b1e41033e00580ce82e3002c7a44133801605c2096c00b0cf10076005801c80b301649324117a4f22022081c24706e103be1098215085603a62f3822c81cf25cc402409d8f82008200cc4612bd1002e0e3800a802703743108639021e499a005c1c9036e027400986730cca002c39890a714020cd44f4811713d5002e11f81c920ba3c6478a81b7013a004c0e880e722ea11ac096855f0016043c23e8fff14c226cc1858133066a275a005c1d10026002c19a89b88017074411e904b0ce619b4332800b0cee006439a80ef214e465c7ee86030c3603a417189ff108a48dc4dd40e7839202740e8823d209606dc00986730cca002c00c842b08ce529439a80ef214e3f740dd82e3065e27dc081855f01cd07462348568838f155400941038c0e071c4228103246e26ecae78990838f296c0e3899c839302743b68012838f27d47428a12837727a44f2870b13a506de009813b013a08fc11e8a73128104ce4f795cf1429040e2378471137903a64fa899d01922932073c6730cda199433b8a5513fe29fc50c9443135502762b08012812f3db4aa190b7052a4302042c3fb296d01de3159404803718248cf938c802729840db801b00260cdc4c289ec802704cc04e84510c1206dc4b6807701d20cec073801308da121c96b81031169004e11e904b047e002c00989db13e6091c7678a23010a025a081c6fd047e4174228800b047a282408183a7074240bc83792fb1d9e27b2073c077047e002c009823d003226cc0738fdd1ede53cc4b180bf13763b3c23687b508fa50d404b40e992da01dc0db823d02660274074800b003206ec4d980e71fba258c23681d12c7a) (q (ReplayFast.packedGroup 6 0x6bc0e38f1d0ed123ee43e8837a86a10d4a1b81a1022602ac2e793fc90030d645064519aa06029c2238081a8e24d944bb86610101050e0a18134802f005c0a1935083f318e499481f880ef01dc2ae85188e2b0fb40a887148efb0fbc77c94b48edb0feca7e93208a3301dc2a88e691c8a2ce415080771c2a1db428c8c2f284e467441b45198a321df45d2941f10024f523bece450aae12d472b877d1c5d146672283fb091222e442388dd106214642ab8e2e913305e413a83d28a331b54529807b0fee146426d488988fa1e9a3b6ce691c8a2ce470a88fb00ee1db470a4801a81a4cfc9ae476d85421db46c68801281a155ca048dc31cae38bc0a6884587de127c213480196720a844008cad01fa2e941fd82c7891222e442382c690031e9c23d91851bce02c41f18489116a22e4448884710023544385941a90031cc45d2855710011df624f87ae80ef01dc73247439042222203bc7430aa601da17ec44f05f901de3be8e150e862ce44828077121e21144918c2f1aa2259489588991959248e7228c2f0eda573c6a84077920a0a8459c8077233a39146a89659106e223e303844d11e901de491888f1a7a325c03b8d7c911f181c4478cac924750344888dc30eda36346a8893b1bce112c8b588f5058a0d249cc490585422ce449189051671248e72286070e6232b417680fd065a3632485c48907f62d92482c32d1215238e1a88403120a50e40cf847b25c2528a3a1c74311c520e606f801c8fbf1b3c3a38923269d1d0e3a1892705422ce470a87df1aa230bc3058f6f127a44ac65680f3287220e23efc7df1e8e39146179427106e2266a9788388fbf3d1c48547439cd20a8440c940716721d0c70a8d51113239123a1c2a10e8603943ef893b8c0a181c71c47df8542249c3a18e1510324f543ef892b82ce0bfc52e47df822220dcb2c88f50896370a3a1c3411672249c3ef87431c2a181c65682ed01fa36323efc2a10e6350240b2873123091e8636b93a50f421f7a03bc44d00ed223e176923701fa1134685400383260e7400147c5a66a223c3e248e99032501a44cc44d0c0e030c385893b2922177429088e9117a2264495493b889a23fc4848891117a24ae48a842129a9249e40c8f58924358a4a1749178f460554a14491581861c2c175478b8f1605242bf490f8c16181c610490b9c8a23ee3b69427185d238e7828b38825b1cac38f812c91c30d5c72348d98f460554ae547058da61c143af45f386920f74a99411188fa0b3c232887d00ce08a4088825d0be644ea033c19702be019a466d50b090d232697c913311fa2286315949085430a8473547eb807607ca3c1ce9b21e50a863c182a1167238543f58551119220dc45048c9a71620e4a138e448fd738541508783119230bc8ce8837281e1faa464c78316723854464876d284e154472248a18c2e509c45048c99c2a1e0c1508c2f281e1db43f5c7eb1736183c72b48c58c3a21f42328171042e003c2e748af87c6477a450cb9b0f3a38e23c1ce651c2a114430487832cb220dc47a488587de12223c1d19d0f051fae6e187a51cad1e0e7328e150f0622d44a687eb2bed21f623295908e5b1cb43d6487381a217a4055825d0295034e4108828801b18e49ad8621001a495c069926690e31b5c1f987e490df0a74a8d485f88b6124a426c77b1fb9211642280c301822f6a422cd3d017e308241fc7070e1234f241dc70b07510a8673582a1174920e62368de68fdf1fbc8e142a19c2a0a8441b83fb2bce395a41bc47119590a868ce82a088470fecaf742a38c3a0a8a150c2a10aa21d8a017c423005d00b6211802c82bb108c0ae4495884612523cbc4230f2d000e21180029057108c415481d88462072414c4231099200e21188028cb7108c32d48258846242a410c4231051207e211882085431d8c2ae82a0900344bc05887f71c5d0a8670a876306820a8440f880110722094400c47108de317a150cb3905423904aad8d8a8543185c59c880105ca46fc7f9846f116a22e46d98b9b25ae0fec431888d08be1e4437e965b172602c40a694f519ee0a843a5481f903e20dc41cc3fb2bce394a41bc81f104b114424388b5129a4fac9c18e38903f11bc2368beb1ac22016232831c824f01ec09348019b160b946be47ff8182515a3fbc07b02511fae3ce8e568f6b41ec3d7c65120e51e4e230831c8ec71d8c3bec77d17491e0e8df8d8c8efb448470a476d88de3632036c50300da15323a4c45b0e911436088850c8ed31444ada40bd88de02f21bfc37f00411d8e7318b391ca2172c3ce802b0f6242423abc4571d751d3e1f094f08e93124c703474588a211c447a4743a262391239dc6090e733d5451440838f3e020a399c6d727ea0fcc450431d8c3a3e9410b803d08f60c74052917681d356848a693ef02ce17a4068825d01d210d40a580aa8e6303442e746738c3e45c4285872f0c021e1caac869d236200242bf45c9ab9e1c2c064949f084226a4abf456982aa4c4a069c0d304b912ce1fd81b489274e0c8c6880a892311bc47a40cb90c62534211845d0c2e2e4c10593eb027a00a406540e586520392247cf5b2921123614c95728847124421186730c1612342498a63089e2a5c24784b30ad22acc4c695d32aa625bc50f912d08de556c5058487150e17248b844918922273a331c6631211124621186730c16) (ReplayFast.packedGroup 6 0x36ecaad8d5e89732e3c6d48a331825129e228844f186d09f613e8b36864b12ec90484b900ae41743568fff064a42b218fc46f2cdd09f656b8b0d262a2d02018c0310c6a002c4d185c3122609f428592e729323c543d890b102860c7c859859b0b461804844852920f639ec26984d11f3e1d6484f431f8f6242c418f84a58c8a242445e94c884fb00c431d881904f90ee626a911286b307fca7742f3807601140f542519c7e30b4707955b1b1101466d88c1d02b238b2018c9a10986133c00580a10c76163c4d18819133e4064844839f0d62234c1ce84fd1f3e0144921902f0a9e18ec4d089a31032002c16d84cf0142406426190890d62233c12890b1232a267ca1f85a7004200c427d909e80631ec49a6943b2c2e18ec4cf88191e2a028480c87d30062429c09683590fb241bc1dc82f2806319f47898f17099e191447f84ef10c641ec01884a70d9212942c0851525ca49bc31590ef17791ac62c784b909761ac402d88fa84a346548d492d904a241ec9aa904a934718ec40c9094934318ec2e8863b133a3d1c31d88172129267e20681b32af5267631d857093373cdc5688ac502a22c1a10dc465003a07640b2821a932f0fecaed4995861641424c5c465042d25f6827935704251c7e38f8219a69a25da0d9c21903650dc6a1f840c84330dc410c48fb8042169c817427da296425210cc3fb07de2dca0d9c37117020fd46ca4143a466369c3ce8da08017050c59b8b23001609f4b2b8ae9101611c448488bd2cde2c34a06800b0c7609a40a18b2304fa2ba42388b372cae202c48488bd2cde2c343d48901105e1e448988b310c0e188c2328ac707f659f410b82190fc22c540b1838903b21ee40d9427d8286002c591873122422b1a12fc3d7036906ce3f681fb22aa06cc1e7827d04ee04b44be93d4810f0f7c560400b8286002c898825f286e595cb0480868b3f17a4988425fac12264ca5580d1acae021e32088ff00d325345918b4129422cda005c63b102a050c00580d100d1002e261800b010d034631d8815028644c4068400b81e6050c8989609001623ecb2b864111fe2534b098ae315c2528457340d1931641ec5988b37093e2ca2005d64f0016021e31d88152129002e31d88150286002c034c7b11335002e07981432262589c2cf806901a2170c267863b102a11942c7800b042e26542f485e726d901a60a1817901be265a005c00b04be4224817805f00d23e7c82e86b5240e021c46b906f107a0e1455a904a8b3f167c3d8863b102a050c4cdcb0b2161167e2328213028644c4b1385c301e608642f485e70b3e26543dc85bd02f2265e1108ae88b3f058c2cf499596462b1c5a08b370f3a0fec8ee499396462b1c5a08b3724562c52437c7c90f8e3d2a413c86f0745106e20d882693234ddc322498d8f3a16224c5c46528320e6a06fc0d101bd261e6d494011c4126169c68ba093030f841f68d9a870305541c0484b8c8a212c0944671a1aa3eb426990d687430e8433840df81be071a4b9c5eb015d25c601b8a5c91c304b44bb48bfabca592a41cc1a70931039619680e4875f112ca63423b921222f4b37419b834a066a0ecc0d11071050e0fd863b2262076431587d3028608ec1d7893d05da190407e8909117a3ab45b89155170a0f8cb1e443f865a2eb21d7d131127a18ec3e9862b0c82242445e88ff129a11c4b378dc116fe5284b3e89711b9a23846cd423b83b2050c238862b2262080c31d858f038221f449e88bf06ba50348a6816706a64fbc40a85e90bce034480c801d00920694817813d12e6170c17686412c1e03d447e88ff121241ec451894d117a00c40ad884f10aa20740c9823704762abc1f1843f075d25ce0d285b500ca07aa49ec605127922fe43e81d9028611c431d862b22620bb432094e101e603f447f890902f222b4475894d117a59bc6dd8d5f022a3704a508dcd281246140a6815f0162007426588bf0b8636c424f9444917f18d484a85b510321d34af241438c761f4c0ec862b226207ec70286070c8623f447f9133129a4be46b882cf117e2e3c8e58dd922aa11e40a148bf83b218ac8988e050c0e190c47e913325f235c416788ff129a23ac456863b0fa607ec43e88bf281a45341a993ef22aa20540688dd9212a007423a85c30ae208943a680f30996567245fc4651c1e21f48988e050c0e07ec6d487a3117e3884a049185029a057c05880d12852163400e85e3093e14846fd86fd0b86248c4bb955d24520d821abc357026925c6238862b08ca07ec47e8909226622f497c91cb21d6366c6af847923a5050e6d481fb1c1e4e3471094090286391a4b7c4650bd215f410c821701be05ca4b0c065298907664b081d9191a44845ab41d98ed225844b7943f0c6e18ec206897107f641bc8318819102a493c3939409230a391c4bb81d90afa0d842de4971970a2dfc1eb844b145d09a6a0f826912ed25be4b0943f0c7625bc5c78dd907d20d74206907120dd25be3b48da892db10dcad18f1c92cb096c21a93fc92c718143038c9492c323ec6468ca70c8a23fc484889d129a22f4a508cb7281250340a68c7507de112c7b149498b86557249ec6071c7d11ce1f384728337066c00e493b8c0e1e7438391db12a2254c4aa88ed11be239431e85dd0bb614849ee94289247170c00e82a7282124161ed8aa68ed31a84ad0825b0392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1408794ab02d604046c98b712cd2270a0b5c6c508de275c4e189d702021b14237863b102a05ac4d28c3693af04043628baf13ae15845d649d788de01fc3838b9c8e6b23e49e9870d0bba4dc2362c735020218ec40a816b1c423814609864511fe253425f85611c3d0406362810113a744845b849bda87e083a4d1c6070c0a2e5a362c6c5001604044d18841ace214a2362c10f295618dc3628101224221024d2c44f138121065a68b852ce21892080c1010e6b50fc42046f98fda20649ea941f0d2e1cd433786f9255121061078b22820318dc3628c130202191447f88632cb9060ea4f8d3682032e3c702800b021e52ac4de821d182604040bdc56100150406090863b1032191447f890110c621746ec89cf030605ec52f8e0f0cea02ec063881f108204044d29004939f0fa4b0c8e0e939b1c2c52949c58e1a01fa4e1c45113830fecb39452988de53520b5c16b0a5126f69ce800a9377054c6d049b9816219d24dbc70b0eb526d60e3822c936711348ef416b8c6e1a840b580d7019a1a1c0e3822a82d718dc350816b0d32071c343852a934b156c2e8484b9276320a0b5c46102d6084a107c00b1326083c69b89a501862e3c425807b135f15646fd49a59c0a083e0059669041e268e8908b689327002c1a049739ab21c1c6ad497195f62af47698af48a5744ec21b897324cd098e46b852a807f098c021803f14b9235e01a8970915718d49c446e7a3361b9cb2548598d7a16ca41ed0db221d209e22e862b09251e3e13f863526364adc1de85bc8e231b5c3ee46e7a336485a364c6cb0dc9045e3f693d50c46045a358c1e7212914de29b85b8851f4144147903e898b1314373424b8336092a08bc11702591ab635a84c08a8b09ec2a246a38f463292262c4c50d7616e2341c66122fd17de91094088a8b1f241e745378af61f32038c4c700e10a4e31a822d03560722145c5f705160a4cacc428ba0820a2c82943a38746209c7d68295218d06f60de8f928a2b197496f42518bfa09421b6ca9320f90d6e8cd92190b710d56a3d958a84ff466c9fc93b104fe500cac643258a6e1802128c5fb0f1e111a057c01d03b202ba125c5c32591063e2f98dd8810f06ac1ad400b810e2c8c125832d001500c6364909e8017092c2a9800b0062585c04385148063092c3418031043a163c31d8559212a17440e09437034209bc2a2853f205e40648569089027a016c356818e84971a8c34180870016092ca4c8858849700c41aa863b001646743e986831e2a4554043858f2c2e267432284cf098623fc8448863064a233c46b91a9107a42542e184fd09f613bc125836d1f3e427c83d8411115609421aac3550d47021c59143558d06021c00586b129320d5432288fd22661a8c97c8be51ad623ec6b743558d06021c358800b293200c41aa87108d631a0c018899d099e130c84490950d62233c8d4824b068521667078c1311f63882388c64511fe218c7078c131c4252ec5c746a399162ed447d8c828d0b099c67046838ef64b9a1fbcdd31ba2127c6e7436d99062ed45a88ed91901034639e9580810f002c018808707ee3c541b6919d2cae3c648aa80d087ef021c140c32d25cd0346b0683f6810f021c2a980870eaa268c01882db0d06264c2e1839b20f603443f9872724c63cfc85387a90d0a0a0411f86a3215a1bc448e871081a300c44d180870d06264c005836d2c1a03442e183530382117ca1f9435286e068408c826f039210d421b902f2032095c182813d1da24fe4774853f29021efc82e90891d9e21640104993810e1564b2789a28d071dec043d2e7010e5264005836d2c1a1a0ca1f80d08d074b9c043949900160db4b068031132603441aad43706aa101c1a14087934618ec8a5800b00620db44d1960d0c764b9c4ce84cf249e422435888cf2352092c043943f2cae190447f8863158e2b5c9908b3684970d7416d828904a6412c1258f5d0d0641ec27a909e933f52ec59b43f78c82242445e899e810f104483783f7010e2aea4d1d0950ef6268a2b2c4030ac9267e56b862516290e6e256869d07350db64d2832d0c76267c3e989a506da3dbc227803110323c548aa85d7135711b463e49a5933e0db47b7844f0062117cb38854118ba5a5caab8c5718720d44200825326620e4c3c8814d224e219443188ed11fe50a42ed880a9343071c9fe499fa33a0db4227943f2cd2175e2eb86448e5b1af42dc436d801626ac1b685530c762064a4c89a486ab044c08c845f06a609bc00e825701c6551c1c9947706aa1cbc396436d935e15644d784c3099e18ec00589ab0fa6191448488bd11fa44cc018835d05b6163c40c8f15211226848aa8325119e46a484a84ef20f60db48258253133d22ae455906e935f002c4d5864511fa44cc4ce832d134126ae0058645121222f4a1f89a989120f8c60249a5977a3da461b49a1977a4be45f8499f980a52a45e748fb9d564e02469c60b0c0a302a364c4d12111166e7078da91d7e304a128d67b1bb100c6018855304a1109e3bd909484a300c419682510ab2002c2138b1b16062b342c0d6291d7d109e59b8b3115ae2c345808b2907de127c0ac846f084d14a6a1f840d036641ba128c00b04a2191447f8863097738146d4832118250946018832d0016191448488bd11fe218c12884bb1d7e0c7c5f84515991a31dc6b844bb97fa) (ReplayFast.packedGroup 6 0x18ec40a81ad802a05ee31d8f5881a711ec069413f8c76249a086c63b0b96109a069c7ed0c46511c0fc940880db150c58a40498c0e00542b0810d287a387c31e88ff120622b4418817b0c72043c9e480491a6e1c2c47c89b71c421cf48c29409016246dc0368520809350f470a93c902f2529421595cd1bb2043c303863d11fe253447588fd11e6297c9ce80db035a38841098e0f0bc61414283870727d61fd40a691b722b2161c20b879900921f0c09f80d2835b25349ce8e211c1e4fac2ba841a82f700542b0810d287a38543038e1f0c7a23fc4488085191a4fcc21084151d760cac7108d370e16461405882ea821b04340bd8c13295e240442e95cd1bb206144e7417b802a3852086c607002a596432088ff010a218c1958182802f1fb48c29447002e03340d693c48203511c2fb409d8f9e02746ec4017a30a0334a0484690c4607ec23d867f05320a1400b871b043102166468d711c2a11dc9f94015802a2e742b8817b00160edc00a8085114212ca042c1010c7605ec3e9800b021a07ec00a86dd0c4611a48c295032c760b54042474f889a112c68a417b82021b0c1db810d002a05ec1fd88d5273a1d3c2268d21189627e4b3e474f9142121445991331bc652c464e44b39a863274226862b09661d3c3028dde914311b42388c788df311c43a7417b821a040431d88d50df20edc00a8c9d0c5611c40bd43b7802a3812086d121021a002c00a8101163234b4604860b2846218c47f919d11423202086c101076e11f40868b5502f224624bdc44d089e2f5a48cc0151c0a30941fd844f244638fa1dbc0151c0a309464e847107f6182c1db48d5802a1b72450c62b0c811b767028c9d08e225ea360ca29231a1fc2340c70b1c3916961f48453069205546864571a33a040200ac101233a005227ecbe11a56352c27dc46d0b4905ce2288eba802b05cc00a8b5682e718ac00a860702e6002c3218909117a0abe5c7826994562da20b9c62b002a04045c79491121222f4515832b16d103461ac8e46810b282472340158c8a0214450800b0c0e18ec47f8903115a211c418801502e631540688cb4836f09d41604173802a2284574401591fa44cc04288a10016040431d862b2396261c40c899d140a005431a84c3230a511ca0493d505b258ec0b982af036d0346061870b0a4204943ad850301a1005600583030c76204439b8269141644542b884ef09f6133c26184fd21f644748858fbd0d021b04353801500f22354868891904ea1b7468396991985282e4b988f90e1639ca502c00b01da28124c3c8a10016181c4c349edaca22c82042c645010a448464640858c7622843e988fd226618ac8e5808503f6002c08089ed0c4611a48c294472812540cb1d80a702e628248908dd8941311e490249878c562c8c57e8471130d27b631d881525ee4252134cdef11f234aa042c6451142002c47f886313da242445e88ff10c623f489988a100162824238864704d202145f04a09914223fc431800b030528164f58fdc914344844504a0387364e9a450cc8d0c0e18ac32088a10c5623f489991cb121222f45018a2b140a34aa501c8a10c5623f489991cb1bb1228631d81011142158450486f90c5611c41958607140528262b088a11412040431d86f988f207ec19586f8836f188c9ea8dc5036d28262b0862b0202387c7109699065634da501c4b312e222c62268d5a914328144588a0514062282502c32b0201280e47e88ff121244cc43188bd0306191c1348be107f6280a0c1c1831825280ea4f9085182522c6b1489ec912f22c444b93d69163181c47288b127c108fe3f686351156474430081b7047e1324af24a01a31e52b24ffc70d1ce527f681387f693f3181469d49f79d561fc24fac493192927ce2498b2a8e6b181c39a49f1996e4f4c62a493b98ca24ec62e49959fea265484748d791ae02624f7cb95093e2e824f6cc55293e2ef24f5d48915ae032457e497b9c9e3274315897091b311342288d40815f3c7405746b587f6236234fc7a312f51236004848c85530aa48e745cf82ca173a346c68d0d3d005635a8014808f009402349ab88e226aa4f4c00b00ed279e23c8ebc93cb11c4a3949e187d2534a0bdc93d02f5277e2338727101905ee259844d02f6350a4eec46f08e2316a4edce111c7d275e237847118cd27162378b009387124c5d049718c1225c24c3c44d09650ede31583b692e3114425944b98c160ede22781b4836f118c0db880882030edc08089d28943182c3038be6876f04046b84269889e449c0e2944e820325c4890962d020249bc70282691c4223e469b8643076e23fc4a6898718ee2c8c31d88150ab6270a134c3b718ee12e413440d38946128406944b98ac22c8a134c10124de190c4b883b71c0a31dc480882f120620c45918e1f0ab637ec13489cd1a6d09a670f8dfb0daa381431d8819138636a413484b89387383c6fd839b2b510ede0808c8c84d30fd41db826892e3268c4b849bd917a0c7a4b8cb8f02022d5c3158643121222f4aab8b5f0c56190c48488bd0a522da419a800a8d8b11bc4e2420f917a14a203fc70700fd05ae6eb93d31a3d040608086c502d6002c1078971160226966c189311a2125c68908b6e841f50fc4d2860902d6002c3628101041e25c445a894d2b7a2bf43868b3092e314a44b849a582d604044de8b4082d7)) (q (ReplayFast.packedGroup 6 0x18ec170834113d20e943148231039a2ada170c55302f708c4563410d85c201a4086940d0c7605ec1d5961713d218a423790b5039a242445e963d2aae0f541f18c2d179e30141a882528757187c39786f682f750344f486290fda11bc2a9961702f642d40e68909117a26a20bdc33711c50436170800b0c76043440c817a874b187c39785530ded0b8603482e1144e5034b0b83a510822f821d2d12d2ab6350a170c46f144e08c44d1801500ee18a411888f5089a2da2120c60b01d31814616406981d22d04228846f090e01a445a40e9848213f4237833b12f21e4407483ab05c10cee8a685e722864bbc9f7863b01d255f440a833b080e0b843df95ed004246941d28dee89fb13f44f4889508de18243148f74912b18a423781cd186d13f623784fd0c12580c24388b510c613746a594c3185913f62379603090e22d443187f48483090427e4763944e0052120c63b102a09040bd44fd88de13f431d88950ec618a461b897116992256a1f8c37169a301461683e12bcd13f627e89e910a718a4227860b092113f6227860b0c7611bc243912d1176239427e94af0ec513f6a1f84fd16d10b869c3921f05c120363058d1122563d4ca8896689007239499c47f5986e356ca178b408fbf18a447a47c3ac06575c47a47bd88a222c2129c25308be0e4c998814d0f225a0a0e6c60b2c8506160c281cc8f434ce46df4241802a1a8444a8015048206bc12d43cda292229ca69419983320f32281c503093a3cd20a5c42d02951e6602284b08d33047c873414182824802343c5cb21b910f63ea802086035254180443786921a62130c437087a10141e4410b84ba17a42f3822d045610d4085868704c2052a3c0d0dd067210423a3c1e9012653e2389c42d2a5504262b081088df711649fb42dd88da113424088b503ea0b72084c1090aaa392a16ec15106920b7237bc4630e250dfe3e7837f1bd5176609e81570059143e13d92948007053c001436f880e07a216ec89d10c60824102836f06e6176417182dd0a1d0b461fd82d08647111c19183d28de7144437b42c385861d6a34cc3ed22c243aa1cdc44d0735042640c8513021207042ad9564807f11a431193db007d041e08380930bee07a21fec4030e3504261fe8e4a815f036c3438699033a02ba067d4a5279210dc0cb819d04ba033c08445439032150a17ec61505f90a8e22782a287fb1bcc70d420d88aa08343d183fc8de71bcc37d832b1ce2114473793eb12ae22f48df8d908e370d44ab446fb8de61bec39b93b88de739bc3798819066a340c37fc6d7213e156c37646f39cde02dc37985c91aad1bce6188d570c464614a04914d0e1602c40a68dc7112639722fbc16102d20072160c3cf259e0b022b6c623229a150e9ea935d283d147e1f194be8a0b0c1400e42cb8a0a1cfc37f82cb0de512fe2ba858a8853246c9d6937a87d715d44c643df84ae00721d4c17904b50e6e9eb885313650bee31b89b4859b0f7c24042c9885e0b54a8140b79756157405b42a39d7e0fac95740f988de0f5c1a48a49136502de5d584bf016e2eb45c78b9d16d20a8c07c870b230a02c41d48b7081f32e3c1668b9d05f622241818b6916ae2b1c385844d1456030c45a88b9112222b44238831122a147c09281290ebe4e943ad82c901f21f7a17dc88916d22d5c3858a2b117220c4529856d17290b365ce82a396d217245a640b7975a2e7405b84bf05f62e3c15193a908ce2dc456382cd16ae0c745c2912f07c602c442480f32526037c2a18076859b4ea456380fd0aae4ea456382c707de2dfc1cd89ef0f5d0a8e3cc871a816f2eb45ce84bf06521f0c2fb8b8f03f60a8c30d80b681eb1bb435b40b78606119c16d87ed13122d5c5638b5f0c7e555c36b81f708e222d445c88b7106220bc9d2875d0e0a1e8437f86ab0e8e249449488030fd21ef43c08b8522aa2dfc2258429059a03d405b88488f872eb49d48b9d0bef0bec2ab85f68f3315b42fb4301a6aa0c02395c4670e561a4440645f78bee157c38dcb71171e2d34aad8ac68bef0ca43768b950daa194484542fb897e4cfc17d4357859e11e41ab42fb897e119c30d919705f618c42af865326121ed42ab8b710bee127c5c48b492ab62b1217dc4bf0aae186c23391970abe0bec194904b0dda027c84f8f9f05361b545ac45f78bee2daa36ecb45171205645ba463f87f22d7a2fbcac3170e556c5a3415d827a057225fc4bf17562e3c5ce8bad175e11449f58957117a46fc5b884e508e22d5c9bc82a3158e24c45b445719026429a25fcbab171e2e745a68bad175e12fc1728957158e22f48df8b7126f23e2c5ab42c38e7a0b0a118c93d002a012472290b5121222f47568e04830b05e40c2823108f637ba283c1b3081a408225dc44d246d12ce20095ac884f11bc875407f88de01fa20dc98109110ede16a8a08872f0fb4b1e404980920fecb1e804885e334ac2948d6485d711342258d1c850b18a432094cb121107e63c895f6810b10f421783968093005409f80491646181c00a943d010a34dc06189fd135d02160fc87ed0c0e00540248077287a2c8c31f8901105e23fc47588630e4e0a14707857505d607ec4bb879113c216246ec814d06a2455452e808508f60bc2175cc132c3e19d2142c7270c0e50f431f88ff11d6218c25d8da912ee1e44ad88e0e84332bdca4f8acc83f3) (q (ReplayFast.packedGroup 6 0x2ecc0fa860b089e52bc47f890910c6224447588bd224e43bcaab8473029a02c461c8c5728d20cd42038791188a4b8c62e94d50b9209142ba8421084a316c173858525ca187c281448f8c52118c56d963d0c8a0f541f183f911fe242462b8c39112222f41a88c5d04a6311422694d5285a10845d9816714ba4fc497144198216005c633848f1ade18ac24d849d1b02524448488bd0832555c19a8cc8893b11c431592ef039a2fba24dc00b2ce21062247c10b093a264ca06862b1af6190448488bd11fe218c47e91330b1e07042478d7105da191caab805317e2449c8778625027a00a40518193066a215c4ea881e891f18ac6bd8641121222f424d8d6917ca123c684449d8c76042c1d5940d1ae20e9631583a5121222f424dca2b1a210e96a5683a488e71894a068bb2883b18d406844199ade28ac68743eb831659ea034c62b00d1042e1f5810a882f2f949c08d6a833f3164315819e87d71554406430d889a0bbe3029236850728ac5e8410b8216154c406420b88c655c20cfcd6b1ade5764249419d8b260082085c3410c76002c49341078c0a2fa2034cbf1160250b4688401780d2005c6b840cf818202fc68a4069802e01a46d4409da61629ba034c01700d20274083810b0c76304c6ec860b2ba64f242aa943d0f9e385470287c10ac2206470f911b03be18f406788ff1a6e224437d409d80d2005c04e41858f822c5204ec1850682002c22f89e9013a11ec1a894390806067c46395ad04de4f04141418596460bbc0c289e90c1642d447e88ff10c60cdc675820b033a3762105c7c11146080c23984170416154cb0f42ef830a248469b419d88f650e420187aa830b304ca0692ef164638847028e0f27fe1fe469b800b054105ae0b58dd080d3005c0348185171e08c400c8c12830b01a400b8b8f030a18ec118855307560d020c2cb8f182608c471081850aa6387a0c2c6090c8a27dc47f8d3711d634cc4f4814d07d6383a059c7c11bdd01a60348017171e15541184069802e01a41188b8e80d3005c2a9819d0c72144c03480770c1652bc47f886301661164a178209158e054c59b40b3833a52bc47f88630fda18e40fe82ef01662eb472f81851ab10bbe3f68afd158e2cdc0c2c9b90ce502ce5c786390a1607f430f87ed0c0215cc289863b075652bc47f88eb10c618a430581f51a96281c0a9867516ba5a0c2c380b3083a1e4497292d305de1bf424d4069854252bc47f886300d22d044cf8ac680d3387c5c794af1202217447f88eb10c623f444d86290c1607d40348aaf1cc215d40a9867516ba5a0c2c380b30832105420e92e505de0c34079812303090bbe34487410e7e14243ca8828833b18e40fe800b0a16182c0ce87ed0c3e18042b982ef1ab2352c5b481530c8a23fc481886311d620c433a85870162127429986fd0a9e1d7c36a8d3885df0bbc4908ac685df248459b96291f6506760058203033a18fc6a582ef16d118fe101800b033a18fc5d694c1158d18fe31f8b3f166e1fc44978fb28c7f53044d68e5e833b58a43fa4069ad2a383a00bc069002e357a034c01700d2067431f80ab17f918fe034819d002e1992246c3e30ded067600b863f04622dfa055c10f0c7252949e4842b032e067414c848d0a5602aa332c60b08de574c3ef8dc2815f19949a4887d02be17ac057463f8aaa01a200bc069002e155440681072ba60a121d2c80b17d10a163e780211aca1f046c6401780d218ec00b810b020e158440c8285180a0f8cae98c2f0f9e1f0488d89d921d10a1631d85611032005c08395d310a639a46f383e320de101c37f8d00835b39143e08de2820f11ec1a894390806067cac2867f020d005e0d68555002e4e744204017835a0e940d68017273a154c1188b4d002a08c42378ba50c5212e419b863e802f06b431d8553002a08c41428b4d174a005c3e78b850b960f8c3e08780835b18ec40a8555035921062378231002a2e745d28b4d0c0e1f7a1d2c3a50aaa08c45ce8b69169a2eb4226870b230a02c444b43a58aaa08c4142cb9d28862da2086c231175d033e22f94a5019e10d4b30410ba29a4fbc06b80cd021501a60348d5f021a01a4580410d80d20a1408689e91082503431d83a5094242d447f886317e255bc6c14841821a18ec1d2880d84622dc23d0d42b2add1d8e40188ba821b0434a0689d2821b04344068bf0821b04345a1834109fb154c118428580d20a144f486291b260cee22884931b110a1627e8bf1050a4bbc4d2833a850b1d8c6c98b710542182414244fd9a22364c43c879d1b1104363058d11248e0fec5b84069821a01a4586410d80d213f408687a10e6258f406981b28f4313f4034810d08d2188c31c87ed03fa18ec3d0800d230a511ca8195010a8620dc0549257129611fa3d0c06908de1d8c03b8629144e08c45b0888f16f10436237810d13d218a40e68bfc8def1f0476644fd80d211bc27e89e90c521e8437b800d1c7a23d42288dcc8def1bdc48488bd237e12241fd8b7c8f4318a423781cd0eca2fea27ec06909f91bde31489990f4113f691f817bace21502086cbfd0c1644b468e4069821a01a40bd84fd0016503403b960d08de1bdc3efc44f0fbd1bdea068ad689fb0d04237940d0aa62bf459895cf15ad0b86b0681cd11ea1134564417b821a01a427e82e1259605ea170c2e1068113f6086806908de) (ReplayFast.packedGroup 6 0x3e7c3e9813f0e36467418195d7000205e40d396590b8e190426788ff129a011caea8291052a0a5c82e909f20960c5c18c84eb2a0e3ffc856908911863f72023d5d70c8223fc43188fd2266191c18a4001a0de3e7c78a839f06ba04fc0e0863b03d240bc1e18449071e0e2c858904b0d16009414b8047049e133c43a887b0b8e2154454858f000248dc1ff46f7921222f437b8ddc8d6f48f435b806b037e49d4004930e87870d441e184988833106459046fb97860f8c5e246f7a95237ea362c5c3012207ba360c605267215d495a421984322c62333ccbb197218945df45d9a90e202209fc13f06ba13f41958269827e002c1ae84fd0c761f4c13491550c76172c7794269827e27a433381b9827e0d7427e832d046204fc22f835d09fa0b3c2ec863b07562044360826913d2002c3e981b91e2a2822360c63b06ba13f42ec813f04620eac408845f059e09a44f486290fa63c545048c8d196e26ac4b8426986ba13f4195813f827e00542ec96590462268c5c78641121222f41348b56827f154c09f46899a6e3e44707467f82f244d21d2cc4908b64e0c6414315977a2ba4a118c54861f26aca6a413f874a005409f429b8cce2e9214acf15053a0a5414d906f20ba412c18a830e84d7182cb42404f809e0a34a76826a81e303c49df41b983723dc433343a58c7620641d24675813a1ada18dc8a511fd04361188b6904622e7447c810c861f0c3c18d467380d6471a333c58f0f9e4854010466588b2182c104463f8c46252c4bb45b5929a30dcb338be08a6f14dc2da45d986ba467427e45d7a6722e82299c86d123d142665187f1189913f60ae80d70a1213f429985d70c0a2e822ebc6290c82242445e85292aae2da419b8b5e8a672e3c27ec4fd0a13035c2c7813e8a0708c45d2449d9ab612745f044a18e0e4e9224ece791a95126e56a8ad110be2b22247cc2d10be2f82239c6090c0a3982212c62b10da552220bd40d19363a1c4fa436f90f250b43ce830885070a0c5dc429995c6595c249418398aa2ba44908bbc81af035c03b836f02ba005c0c18299082e32b4315846f084a07346174425a9663544237888e882f01245d2429981ae38520c1c0d700ee0dbc00b8c971bfe18ac0c18c21089e243c91b4183830652cca0688d91c72124c721418384622e6206bc0d7030605741b780190532105c212860718ee1584170c4770c560b8220bc01508e6105c2b0860718ee577c91b429981ae060c0ae836f00320a642b0862b001625eca028b3085330054239801502ce11dc3158353082e236471e9405091e4fbc14c81b5011206941ea81e8891f27cc59740b988ba18aca2a94e10c82463c05c420788c200540b382132c5a0d4c6fe8b190f3a199ca5982990b8634b404481a51be2599c0f4895107aa101c41787e50db633820c1c36f02ba035c00c82072c5a38140c184258ac227a20c1c62b0c8223fc4318182840f58b400a820718ee1094239d4b313d110960b384770c560d4c20c914d27de17a414c94550112069407981e9080e1e3cae0441995ee217c58d4207ac5a0054a068c770ac22c8206bc01702ba00641b780d7040e59c48df4207996e105c2b08963040d105ea068014874b18ec2a7956486df154c00c433d8c12182c5dd42078016081a19dc60b0c0a2eda141cbb10fe22eea122c6090c0a3292103cae9177a44b462a40cb8c1611dc31594e128aa190402980ff11fe253447380ca8033091400b815d033e0064103815d0aaa585c23b862b039a48dc320844d121222f424483f917c2094e19a8bce840f05741228017033e00642aa825282af031c0ab820684a7234c315864111fe18ec707855b10c620647028183140637ea122c01702ba067c00c80d708de2ef422785d681af005c6464019848a18ac06b8253003252cc1188b991716524448488bd2aae0cd45ad40d7848a18ec06b833b10360cf414193ef25de02c439b90a706de399c6a686c51c810dbe41f8d4f1076390a141c4770c560a0c5d189711ccd0a0e23b862b050635143608e54867b18ac69887491c250cee70a940d08ee18ac72b82838c0a202c47a8909089a22f448540d781ae155400a4245848a32a4642846f0506313ca598b5304620fec64f95e7259632aa141c529116a25343f88cab281a44845a94245848a094ea598252848b091406bc35302ce4fbc06b80cd0532066c044836f0679091664696710489094e00c8014848b11bca6a848907f62d3a0cfc99300ed041e3158107101505760348d5e82170d44230816727de1a6c3a341078c1611c431588fd11fe44cc4318647044a449c2ec90ee80d3005c0348c670c560cec00b810b00d2319c31586090c8223fc4a6841702ce1fcc0cf8d6b296634cc4f487f91ad102e6029815d041101a6122801718ce364c0858069281a02e2034cd7108e218ac085940d00d20cdc08340698c56190447f886300d22fc4688949f0ad6360a083cbf1074a332a05cc60b020d000e22c9665017208240148002848b005c0858419048a364c08582530c5635c42128283281a12843208909117a555c19a8cca884b0a0c210c63b07550e961fc84b8850718aca068471074a0734141876317d10e960e68bea84a7042c6b88077281a0e94210835108063dbc5f4963d04a60fe45e044219ede2fa41368be2848b31646318c6518be118c314848f281a)))) (q (q (ReplayFast.packedGroup 6 0x596432088ff10c6527c64e4107827e11e40838333000105b64d58c7d0a3e3272062d19d177901f603e919d000601ac23187ed027e18ec40c80c518fa0d442018479013a51a402392e3271e1ea40bb816d04f63c5416b416d827e0d4420195bf08f20f2c0b692cf003a00e489c83a3188505de09f846308061fb404e94690f520d449c792e3008e56fc23c919d06a6041c0d38839003a46cc9b592850a8a07bc36282d70b462a2464940c5873e59c4187407d800646746464003800630b4001830d1825000e7b78002805b0d4423c94690932143c1e440038006182c315942d0c8223fc4318b230ad6597a001c003005a01361868c2c805b3dbc001cc131c1e387c305862b0c8223fc4318903106223f4479806b08c604fc31d8819000600b46ec84032cbe38540bb804d0dfa4e94675402d8c56182c32088fd226650b423a891f00f9000e09f860b0c56190447f88632c7e0534480882f060607042c7802d000611ac6ec8107107251a467587b90f221c42001c62b0c16190447f886328aa53840298a5f000500b6305862b0c8223fc431963f029e5994062942d08ea5154a708a5f005901f647e91330c56088c112860b11fe218cb1f814f2cca03141818a51005901ae8ce806b18aa01ac5f0806b1a96209c6ad806ba33a060c5de807d0ac206fc22c818300d6467414c407da33a060c0df807d11f60c2203ed5d70c82463403e41bf8306467465b418383060ccc315806b0936060c1998459037e01ac3158493166d06fe0c1833300d62d020c1d5d70c56190448488bd030606fc5158c10837f060caeb8e2108b248da0c1d5d70c56190447f894d08b61fc491b8e0b08b618ac4ad406b824201aa05cc9ab090d01ae03580b90c5650b4aeb864111fe30dc2da879d1859041e13a8e9e817306fc03540858c56190447f81f70fce11742498239017101ae8ce8bbd233a01ac1b78cb680d7575c626806b12aa21a418a406b97624e04629404d86a2279c33f94b8800304fc026940d0306583409f8001009a1fb42318085060601ac3158641121222f4105810714562b32083c62b0c82242445e8303020e18945914107961e2c444af810684172bdc5648af912ba041a035c18300d5081e3b982de830704fc026940d030618ac105942d027e000402687ed08c60214103963d1825082e0c18be10c563dbc8624183a33a060a103c6fb07f20f9c85e408586a2100c10c404d810a01348ce818d883218ac5704085809a38840c6862b0c12190447f894d11fa44cc09f8001040e082c026863b102a34dcb33879104420d4c358820b02ce1184a7c941d010a10d401c936b03a21974acb83450e9a0c9a110c077123e3762105c16708c20d4420194f8840f01340c6862b040e082a10cc09d29f1082e608942d1a69081e0c6862b037e50b424741bf8c5612720c6c04d02c34674645926f233a320c42f8c4880fb14249c08282809b01f4026813f2aa23da4105923707f2058203ec13f009a059c2308001233a58f41ea8c3d06a253e2026d603009a583491b806ba33a2ba2026c04d0c5611c43e1404da33a2ef465b836f18a9008e03588fe80030004591813f00465034000804d0c565872000c4a50001013609f8023281a00041ea919d009a01f4244926e80fb467409f940d06760632011c023027e000420183d50c7606fc3158219229a4bbc301864111fe253410595d5102a3e7c84a85c30dee01f459089ed040d08660df862b004604fc000840307aa18ecaeb864111fe2424431894d117a582caea881504423e7c2e186f7068a01f42a98218837f04fc00083d5233a06fc9f792ef016258f46458c490e6a32020dfc001233a0f54026926f233a0cf4244818d916a01ae4318314804700048ce8023027e503403b840307aa18a4026806b11a6190447e9133123e42f2035c62908e208cc24484b91176200c600404d8676190448488bd0912093a011c35d027e000403b8403233a0c0c31d88150f9e3e7c01083d5038242544e381e5205e406409e804d0b26008c844928d20ba0eb435982731106221c428839d02b6063430581bf00d5093e624962b15c108ce48f913311661222035c06b19ae09b4671406b8c5209c423894e1036a062c03542218c5618ec40a820b0c822c8c7dc807d0dee15641a2420b8c56148a0f4c18b13c906fe31481bf0c8223f447f89092266253445e891f2aae374c6eb8f911a3d06fe122864111fe24244a688bd2aae0e94645416980824eca0b0c44d198101ae2268cb88003467409f863b000207c40f9816102d206fc0f488150fda118c04e806b034a19d493a865d0d7e546491e41e9800242520dfc13f000207cc09f8167233a07a204ec3512b7e011c2fb406b837e1adc035809c83d3598c5788cc3285a2f3a000c345233a04fc0008233281a07a40bc877b04163e7c83780ed2c2e30f47ee94e1044211d40918b1483d304fc8ce8001046650340f4814d02d21dec1058f9f20de585c61e862b0c8223fc4848863117a0a5433386650df508ce09f863b102a3e7c8378c3d049e07a40bc823305220a7482e8673213d08ce11994e108ea3372127c62b027e05a40b395d70c8223fc484894d117a093c14ac29d052e427c985904a849f57545158666800318ec3e9813f06a256fc0008463008e17dc0f481a70ab2171a023c201076d000631d881520de) (ReplayFast.packedGroup 6 0x11bc632420f88e2083a126c70b112507a66e681e91bdd09163848e4e847331d47a18ca680d7154c035423387e6552a035c06b046618ec40c8001028656e2119c64500d6387c035804d0c7620649ea86fd120620c43af86d50a9e37ea0dbc405036d01ae114800d18aa18ac03582290466155402685530c4207ec31d881927aa507c3948001047201dc11dc50b115508e699c8d4a846708a40068909117a31541148471000259bc68e422982c259c4515422594d24ce20b0c00d00021914484816118e908862b9857526d218d403b420b8f4a4e348f6858c82ef388470793151b5105ae2c08e0e829711dc6b8404d82ee182c026800d0002052c6248d130c56190c47f88631d7e34ba0a5c177009a05ac0a5862b285a00045818581163505de609804d809a05dc7b7800d0002082c62385811899082e7b7860b248e0fbc63a417782d605dc315804d0c160004586818f8416190a0bbc04d02d605da026c18f000201345e9844b246e18145ec404d809a063a0bbc00d00022b742c08ae282d705ac4698001001a05da10cc0011a39083e315893883d30f5c0f4420b88e208ea0b5c14b0aaa05acb0b8f6a82d7585c0b581bf889648da0b5c00109762f4a0a5c00d02d6052a0c7c00d177905de937864111fe218c2cd416b801a2ef42c08ca68297000463a40ab8706190a011c9eb16610036055816b233a00340118b371cc2352c71f93ff1b110206033847d03fa1fb4a048623049a11a40af950305aa111c3c4847f010103be00481650d5203ba011c0230156003416c9437230a11a43119503015250240af94470fda07f4000863b0c72096c4a5863f0a861dbca0f4067a6b6019c0cb850d04b9019e23e8229045a057c03385f1029505ae0558023001a05ac0bb94372aa638145918d371ae20b649ff8e2082ef02ac03b8629233a005c0bb8911003618a46f7807d128a202a0bbc023015600348ce81fd0fda50243119447230a11a40af9503015218e412d894b08fe0d020b5c00d0156008c00082eb02d601dca1b94352aa650fc07982d908d6005c0bb8487116a22e44a68847024a4e346ad80c31c9d05de0bb8b4082d746743148605122205aa0bbcb011d162c520b5d66902d50036006802282d7000417588f4815702ac0114161917a221203ec7a300f9008e0b0816b0c1646740118e0f1a9644b46c4402382c2008c59b416b985a0586011816102ee00040b5886710c6211c47f9339031e01dca558b231a6e03cc05f8124831f00040c78da882ef0584011919d002e3afc43188b502b2113c0bb85410efa34420bbc9c512fd05ae75f8b0d296a34720b0cc130c72450c8ce801702c2177c2f08be1180a03e45f84161a33a005c0b0844b090e0df445d416188de2fc2074c4052825008eae68023233a03a400b85551c1e352c6f28e3f08da0f5ca5f40e9a33a005c0118ebf10c622d447f855501d24ce400b860502d60584313914282d750fc00b83af05e105861d78d610a523492011d19d2ba657340118c2e81d303a4085d5d31c2903a60008e051a6e10a46d440c58f823012011c023279205e45f08c0518262fc41eb89b311de22ca03ec3dd29a5008e8ce801680030d740008017027e035c314802301d201f406292ef048a190447f894d13e2105a062cbb71762217c5dd407d81d204fc0df807d06ba0004034847701d2008c06b8629027e1904a7088ff1212062c4a688bd018a059c794810b02d614a40bb40c582c22f7c5ec94a117a901f6074835d0002035c3148069018a01f4b1089752c6903161ae813f000201a406b80c508060d4407480230c52190463b89090936106445e93870a521e4473f8afa837f5544aeb40e9804604fca0680e906ba000406b8023027e503403486290c82242445e81bf0a52304a0dfc023027e50345f040c58c52031430281bf0a662c444ba8dd2837f14cc69140c588ee18a4a70864118ee03140c58909041e2c3a011c35d0002035c00b8023295e242445e8069037e14a464641bf86ba000400b8c5482c314a40df402386ba058400080d7295e23fc431802300d2242445e852904061554b2f416186ba000406b80690c5205820fbc8f30c5215d42ca860b02ae0b2c40f882b119e1c14a8b865b097a1e540b6c49f0d81058623b81cd1a6d008e305820306ba000406b80170046080c1ae800100d205841708b2282c3182c63b4023804652ba062c47718ee53840c58af48053118420381f700070f049714001827e000c000810b02c203148ce9671065e30f42444001a33a0314014813f0006059c2308001080e05b463e919d018a0584014846d048a329c26e8cb683ef101c23083511faa011cadf94e50039058601480c502c1064e1f58dd8818b064c2b080c4837f1a24710419380020cc4062418392e6350a0bbcd292942348a0b6c3512bc6279a085c40302150316062802902da11cc25d416d8c56588432088ff129a387c3f88e20820f503409f40c58c5600a40358d3680fb18243028d4880d7352c6ad87bd092500b61a894b8805304fca068003a33a000c62a800317c2000c035846300fa113c315860b0c82242445e944f07aa23fc431912721de00a417680a311fa44cc323813d029a05e4029813f0382198c062858f005a34aa062c19310ae281c40f407d9a6e000e00180c500fa4674001833b191a46742a9816d020e)) (q (ReplayFast.packedGroup 6 0x1eec41442b1801e00320dad1310019068e804900d11ee10320ccc62907de112cb1390b5036a2404484846b08e211b441788bd15722b8c56f95570f464e6cb418ad90f72053452e8405033207640d19420802b0054005800c849f11c4127429d8cee27a214dd16f00410a664f4800c852f01d407d8990810b182404242918c6a22fc3a8853684d309a455f423d94023afa109c6bf079d05963028bf118ee2ef2007c21302be173c0b2800f03b1084e43e823d086a11941098873042d059631c816502be173c0e4852a850718a45d240efa86e20dc0d080ee84f703146174273a8463afc6a5425b88964f0a129c44b128d092e91c90310429091e36e81bf1375077e3e08dd8837f05440aa8c0a831b25a460986eb177905b6314880b0c0a1e8c95995b082d7502c02841618aaa014209dc0150a05042e23880da80a300641108b8f00320884028813f16fe112c5ce8607041d03d65d782251741036e225825a80a300641108b570032005411095cd0535006e0ae8d89262a364a00cc55b001a0cac00c801b0c16080c6fd8d79089e11bc243897f1176239485a80d700a10066006832b003101fe2c08d88803300642b0801b0242036c03f8d711c3e388452f80cb191901fe305844f00fe48dc0c6407f93ae0fbc03f84b90c5632da06dc63b103200340b080db1c4219dc08540dba12a00340b083ef13b241ba00cc561001a18ec40c949908ce006c101864511fe240c4848863106222f406d80f51c3e381452986fd100e1e442cd8e0f02d605b400c40f58036113c4eb848681b71584006863b103252643228909117a006c0b08455212a036c9e494a5066a04ec0ef93e508d6121c07a8cea831b31d40c6862901ad06366468cb713ae1d92098c9d72cdd036e0fe8913228650e42f885e70a9604c48448f9f09a6135483d9023213d02be237807facde453ca00401b8ac2006a026c57d0495006e006804d015e4d24a59832b08ca4e7489885e70bd6180c03f82730c56036c7058da50036387206dc62b001a036c13d87571ade11dca2a80f30ab60cd41418df881b718ac0068da71b3e1c1ca4889031062156c19a8d9d0ebe1b64666407f809a003406d846504264d243019131273a52cc03f818d037e3d9c6e4418d837e00342ad8335209e3da46dc8dbf1b5e334c24f86d920ea49dc83d407f809a003406d8465042605349a48603273a52cc057807f18e23ce4659407f801a4d243019131273a0caca5980af00fe112c123817b001a119449d407f82ba31cc03f8c6a809b304c026818d04a61554b0b42538c56112c14b849117e106365de85552b9a574c0c6404d852218ac0269491121222f4006955704a50a5e195800c852300340b08bbc85073834674880b093e1b6448188dd106213649ec875c84f718ac701801b1bf909ce6458c8110963222123cc9b13ba020a0c6c00d02c202bc1238607185e18a431e8909117a0632123c00d015e3092105c60f041508ce1238232813b100c04e404f804a013a138d3570601045e23281168053059c01441578c1a055a0a5c471029507fe0ff8356846305746ae41b9838206e2114c35d09f9035e1ae80d680d30d7403440498a260122110c1c10461045e0fd8116843313bc335418d9826112ca638c0482c30cac00b4103984a23245f8406b88aa01aa044c6350a6d01c61b483672d0501ae30281590c560c6c320404d8aaa3092006c1611a6e0584035962d00e20034000863b011201340c681430452030c39a86451916369c47f8c77112222740818d6e809b0224000800d009a0584038806b2c5a09cc93785590c8223fc10c8e0f018636a43d1920f093e37ea10cc8eb16062c6c58b87a3093e4ed4381920e82070cc467483f302050226035816100e200346408001011218ac6fe880b11fe23ac02684690c461fb403581611bfa00046cf87a32c5a50248c29503029a057c0548220811357d46408d9f0e72380a038c16100d60034000863b2c5a09c403887b10286424410c85c3011218ac32088ff115a23ac4a693d3053237e2044cc8b011231fa10cc07102c209c4035962d001a0a0c32088ff129a4f4c710407184e20584035962d009a00340009409230a0534058829100e20864315864111fe227445688eb052e383c13d8d9d0f464fd419c8cde852f0a7470582971be50a7613d8df71b3a1c2c3d1865685230134035827102c258b400680010506190447f88eb04e615bca04814d052236746fa8f431be509c6026816100d600340008c811b3e37f431584530f46124c4058e0311fe502444e814d27ea338419c8270844308842c44089a7a6254c46f895511ca1c3404488f90c56320a14cce0d1b4e127c3d187b10b0a178c28e851b05c6205487f923121850a5e303863d120620c44e642958f460f741e642298e6e206c11487b10286448a148d409230a0534058827b1c1d0a0e314862b190908a638686808433320c13d8c7e8337064c70a4161833605843158607031e08620cdc161045201ac0cd4219845208620cdc0010e9e345469d8605041d03360d391468113181c24f880b0bba146a038d409230a0d7c0449447019a066c0af84b50b8625242b78923098e1404b5e86e9056201c213dc607093e09ec47f863d0bba176c336427b915a23aca22427380d60134138c0010c76150a12ec6f5298d096e3148938849f) (q (ReplayFast.packedGroup 6 0x4554201800280ff372c6dd84e51b9901c623880db002d01b60358017002611c4017810b001a18ec40c93d529c2062c4958d9a80d70034009832d00d6005c314800d08ca381470f8e210c861c1c3ab88fd11fe36a4899894d02ce247c8ed87171bb101ae0068013065a01aca068da880d7005c00990b511fa2404899882f123e01ac0178de50f4621c46f6402f801a0b3c31d8479005e197440c811680d700340098049865233aa017c1150c460b3c23281fb08f207fc3f781350436090c13c811b056d006e00d802f003204fc5bf801900262ebc07a8b8f174a3a9c3618b56805f2b1c00d802f0026003408882cf08ca005c0fd8b0d16822c8c02481671cfe11041e0950e805f00bc009401b82d6006c13484690fda07ec009800d002e0b3c088804980262c345748a090a662c52017cac7166e2c8c0068605089604441078ae880370584563800d00d6005c96581991645005e006801913d1004e00d8013002e00bc03f8bf0805f005c1588b71072e35c2009c01b002e004c0178381015e383a009c013005e0704024801b002e0d7403680a1010a406403887550ece1ddc3b89013201e404433e86a50de224743874071824200bc00d801700e2067a042c15502a230b2038c969072e304a036c06d005e154c110406d802600bc00d801700da0e5c710406d8fda00bc11086210242006c00b81fd0c72142c96586010ae601b403b854f005e006c00b864512062404484884710ba22f42138e0f1bf60554ac7812707b603cca558dd880db01b430283971c1d01b685a88ff12062404484889111d620c442e88bd084e383c70f8d3702aa5a0c2c382c508a61e443cd829712ee1bf405a82e70eb601c439f8741039e05f424a4013805e006c00b8013048201b40178555044101b656b80bd1645004e01782210036004c017801b002e2c8c237967121d500be062806d010a2d3400d802f002d031600d801700da003400c829c80db021403680c5169a006c00b85811741031600d8017001a0064062844b08de27a4314824111e90316006863b1c4252642a9881881572cdc25f8ad680db006c00b808500da0146b0b8051002a2d345ce8ac7050602aa036c051001a27a4b0b8015003601b4488801b00a200344f48015002e1f3c85a802111fe03144318455292e06b2036c91100d9027631480511826383cb0f815904d5021600d8017010a02740da8ba1271a255c45e8b8f0a5244c45b4409d810a006c00b8051002a19dc03b40858036005c042844b02f502167108b8f00d71cc4006402fa62a2e8200dc161005e006c633402f805e006c5748bbd00d6182c62a912d191901ae4f48629005e006c5de860b191a275cb214069996e0e04653402f803600bc5ab82210452323489889d705d62702017c01b194e00344f49339121222f4006801b00d23234aab83371885006e017806b010a006c5f84085810a00bc03595d718ed0216017806b04fa2c0456b8b4106ba06e4042406b805e01ac04e815d1b263624112838113d200345b8409d813a4be489988fd036a08a40658dc10e763982065c62b1015027600a82a11c7a31dc0ae8d93044a3622035c02f00d62cdc5a081b504522b1c1c08b0c80d700541509635013a2cdc5808b41001a089499c847708ca2c3447f94e102ce25340c58b1528d207e4591402f80d2154c04e802f0196035c0ae810300d6362206bd61718ed032e034800d13d22cdc99c8909117a0cdc5789557164500be017809d84422e745b888c9158d00be3118069001a277c3c8862b127a190448488bd005e31dc16b402f8c5624f400a8641121222f403b814b29c2061ca2a820304422cdc5988b2312d62c043609681026203fc251802f109e056a034c09d196a03ec4f4800d01ae01a428980cb013a319c6538c7518aa2d5c3228901105e2174481883111fe23ac44e815508a61e8c48b865f0b4a0fd4a8b958f06ea15dc3e287e081f701a404e80fb027e329c99c88ff129a07dc65b92ef27022ef207dc069013a18a46538c75267215d447f823d11d62ef40da891716ad01a60348299027503de1908bbc80d30054b2c80cb013a258c32188ff1212218c47588bd02da01a407b8cb7237e323207bc09d0196258c00a96590c8623f447f886311d605b40348ca7193a272c4818831108e041c0b280c12b6e049407d80f710c6055c3829517029d05b663a816d193a1d5c65b416d92c632741908bbd234608e2065cae9013b027403480d7019605b497c913311fa4ce472f416d967e032e04e8069084a01a409f896b02da07dc5a080cb036a2b5a0fbc421000105b63158b3102da2d040b98b2282db04fca068ad71ede2c8a04ec2d503ee02746c4815d0c561814321890110ba05b44f4800d16e205541fa958f0a9e35e20b6c15d0c56181432188ff10c63afc5f8913102ba00340b68b7085ab10940fbcb01013a2c340fb8b4105aa27a40068ac707022cda16ac225166d07de0fb8b3913d218d4285800d158e187c59b87ed0c56202c03588ff15ae23ac0fd86010ae6245a0fbc47703ee2b1c9f98605166d07de00692cb03ed027604e82d50c56360ca488909117a0b5e0ae81311ae10b5649e8c7683ef2b5c0358b36813b2c8c59886071602005459c90b5121226f4586404788be100c023809d06a24b8cadf83de810b11dc042414f8596218c0a7882103ee) (ReplayFast.packedGroup 6 0xc04e8067008e02041f795c91dda02ae0008e5c813b02043cf80010026011c040809d01560fbca8240ab8002355a04ec0010006011c0408457022257241f79513277502060008003013a04440408e70813b00040018013013a386c7828d5707de5724a5b88b9111a0cc468182330ab238ca04ec0010026000c00bc32d1e09000e00180ab281e357c055940f0006005c9c5809d017a03466e0848d1b35027600180ab002e503c0688dcd0156503c04e834081a302ac4628016817b02ac00180d0802f02ac00180bd01a20374055940f000631d4175801681bb02ac001912f0162503c63a846f0c5a3e1a068d40f1b5102f6055940f00062c32055c001000602ac11880d715fd02ae05e8001015502f600180d10002000c05e802b0025034600080d101b700046e340d181a2035e000802a81a3503459d40cb80022cca062c0011c1102f60008da300021144584801718dd02e60008dbc80db01b4000802b15ca09b4589406d800236641368c6e800701b4001855d0681000e00080030157163c488837e813b187431981fb230a511c40780d9283e227c9ea407190261ec40a1912480db003c001406b80023c1200dd18508d2188c0fd8518800701ac00d800313ae0fbc7768ca680d718b400d89d70006115c1f7806b280a579c6c4406b8006006c4eb83ef1dda2cda034c60f1d45006e023855d0035014600083e4808f000470d401b8036000c1a084572262011c7058dfd125a1b542ab8df2808f18742328217029a3a4200dc00100061fcc762800d80022c72001c003001a00660008d90801b0034001c55d0005004e0008b3c8007004c6c980030896004c00c801b19660fbc18f88b7105e32943d187e50daa155c648401b8036000c2258013049e536489988b322d5006e0098b408033000459d8caf002f18b4a0240138026005c6c485570aa213c46bc8d83093e1ebcac3401780023c1457f4013800600340099409029a0d74653831f116a23ac11c860d0aa23272009c44b0c5a501459b9409029a0c7c45a88eb1e8618342a88b30801b00040018cb10002112c31694051679002e9b2964c8007000c00085511c35000e00180010aba386a001c3411c1e2c8c000846506ba000c70c8e031f4a155c6fc935702861ec424f8782800700048c280b10016321c3168002801712d42ab8dfb1c0a127c3da400380020e346b6400180264674006801300020cb4001800b0fe60034000813f002618ec00b8629102e3c5478c9155003232344d581cc8033003400080130c76002c3f988171e2a3c648aa80030c123dbc006813f0326005a001c00b0c12003409f80170c52000c5de87451825002e0068001002618ec0058019065a0eaa00cc047003632da005c0470c16003409f80170c5200640058c9d15d21e84646400b808e002c00dcf6f1c41002e009800d000204fc00d860b0032002c7b7819a808f003409f80170002000c0098c37177a006c2998c0480371fb40ff8046801b000c006801317fa36a47b7919d18e900562e5900c801b0584028800d00d6006c00a962900d9006e0358017003605da028c00d00d6014400b84bf0cee3982028c00d00d6004c00a82a100a201b4315886b12ae01c4ae2806880e326145d7406b800630b461b8381044a005c5a6405193d2005c001860b0c8223fc4319449078e3afc4cd942d16c50036001824100e2112c006801b002e01440368863116a0ebc0358b8480a3000c009919d00a1006e2258003048218a400d846d04bd0036038844b00060904006801713d201dca1f805100da218c47f86410c56595c5ab8c5507da491a028d2371779003603880030c7600340508015185a2d340aa818d07da068a00ac96900a1003600a800d29320a040094071ac52000c2cd406d93d2005c0018241289209cc5634051897e2e8200ac0032c2e088402880170c52190448488bd013a0ebc00a801b8006301425f8de4802b000c1108051002e02acb0b86290c8223fc431809d031e0054a978012802b03dc64e4003803600540018221037201c403640af8fda034203fc50b243901c68988c751b820bac177406d802a000c0dc8da8802b0054890800280d706e420d4015800600541c08e0e802b000c00a8013065a34dc32288ff113a01ac6ec85a51c1d01ae0018015044238841fa84691e021e443228901105e1f843dc8013065a34dc035801308f21914480885d11fe22742298003230a5024058814d074e0dcc0e78ceb068e226200ace2100060054110406b9646000c11080dd230a388200ac63b11d1000e001801516ae006e8ce8012802b000c3158015027e2dfc5d784571385005600a8621000604fc00d812100261fb40728b69171e28ac45d88e50a1601ac20e807680d7000c2eb40158c56000c09f8b7f00262e7400a8baf021a1d5c21f40158006006c090801500ee2e74303862b0c8623f4899891f170a242445e813f00260abc0ff8e46805f07ec0b3840325c60f0450440038006004c0068111005e44c464e402f8006005c3148013001a0444303864311fe2534646802f196e3de41968cb4805f004c006832d0006004c0068111002e181c3148643191a242445e810718ea112c01780b8800706d449e800300260cb4006400380d6005c314806d00060fac6f78de302e637b2001c06d00d611c4009800d08ca07ec038807f02ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1864a04806703aa078416c91852afa511c3f68469009218742ab809b0ca61ff403981fb0a4e18042bd8591016202042d7854d0e7a01f406880dd1c6a372c1f7836481bb03746d880a907de419a06ed545126620cc09440a9a7d234e203ec00f000601dc04e862f0b821864a048067230a01242ab80b1029a01b6036807c810303a41a0407d962e037458f4067800601dc0fd809d0c5e18743f6800f230a511c29386010af6170430c846900ce1b2c3d983630a5e37142ab86c880cf01f404e91850c3a11a4007800300ee02a41b1852f0c5e170430c8dc50dfa019c1ea81fb0fda511c29386010af650240a680810f9a03946f68dcb1cbe1e8c07040e581ca59b449a40e58ebe10f4848407d80fa02748c2861d08d2003c001807701520d8c297862f0b8218640fd87ed288e149c300857b0b22387c6d48e0f1c0a37ec3d1849f0daa43da054c09d2812019c0eb8469230a1874001807703f618bc3f6800f288e149c300857b0b2205342e086190ca61e443fe943b00fa02a429b853d0aa203447598ded01c30bac12e8dca81bb1b5484540d19c3e383c7028dfb1a6e127c38590f08153000c03b862f0b821864040c405068901f62ab809c80db2bf45988b3f161a093459b4067813a11a48c2861d000601dc0fd862f0fda003ca2385270c0215ec2c885c103e202040d385ab2c8a365c8314049800601dca0481e303aa01f436580490ed6019c4bb40498d960124036409d815202740008a588153205404ec00300ee003c838941f27aa1a5c9a691850c4607ec04e8f511e820b64054823e813b501c2b64081a30a511ca04815f124602a42e186230fda07ec0f8853b0a62140203ec6cb283e11a4311800300ee07eca1d934d026650944554071800238ca036c6c923021cb2034c0010f621a62033c7b30af61e1495c4049812a131200bc79f1b81003e00b817110fa004400781d1001e005c00180770c5e18742e0865300920cb44094049801e0b3c00b800300ee18742e08171034a119410b81fb0fda03642ab939309960a443e487c704f248a419486c911c24d6403386c908ca1fb416781fb2452012403490d907f20fbc66a40698daa1b6c6824067851633d2024c4650fda0b3c0fd922900ce01a486c804907e636a2034c6d519cd019e1458cde801f005c2ae8017001e00ae30e800300ee18bc2e088130ca5003e0018077002e05c40d284650c3a085c89785c103f61fb438f800f27261b1c2bd802b00160d8417a83628057000c03b85c102e2069406c912f0d8e17e49c987ed03f621bc9129417076a0ba200bc0130002005c015802f80021ec408f8815216100ae0008047002650248c280b1029a44c400795271e0a15640158d75046235fc4228d848057000478285592a4e00ac6378c9919422114647402b8002371c07e83ef109100a6225825c8007000c8ce800100ce503c0158067281e00bc001806900520ff2017c00100ce503c2308003059e0444017802b00d30d7403680ca80cf019c2a880670aba01a403e807101021cdc53885708103019c30e858f03f61fb42349409230a0b64a81815f2afa02a431886012bf615fcaf286610f0e1d841b1407180fa01a403380031b5202042c7891300e203446e640818fda019c89780810ca20bfc9ea408180ce000c167846504e2163c03887cf00421f046ee8de3270a379203ec55700cd01c631884790c3a07ec23282cf02e21fbc223801104f2046c2bf8325056d01a6033855d000601f48ce8071013a02043e08c7d00d23792040c58f013a1f3c03e87f310261e7c040407d80e2163c04e87cf00ce000c1f7807d102603746f787c121d204bc65b40dd889618b40f4407d8006222406e8c7d00fa329a06ec3b107de112c6f6944f1bca22dc3d18557105e377436a87e480e302740ef858f0f9e019c0018071111232346ec82951c1d01f603e93ab075d027604e87f3102656ea04ec0672716039465a80e501ba019c9c580f5196e50248c2803f029a038462a8c43013a329a07ac00308f24e2c30e81fb08ca0b3c89882170652053465383ef0f4603d449f889d11d6572c7a183470c1a04d464d40f58f4621c462140e581ba0fbc225800308f2019c2c781fb0c5a039472f87a31ce61fb42349409029a513c4f288b3116a22dc0bc9133113a23ac41794d72b963d0c9cd80f3068e18343dc85570c620c8c72683d312b2566a072c0dd07de019c0729169230a204c3d88e610f4644640f290e681cb0374072806701ea03dc73040f581ba039423883ef08961e8c24188b7105e4e6c3f288710f721b3436a80f510261ec4683840513c503d6033803f01c233d42b180f481cb000c23c80670c3a07ec23282cf02e2085c13c8329029a03ec3d180e5068e04d42238813134d03ee31683ef089644dc24480f319fe22e419386d71062537a072c47107de112c3d18373113a4d4a06ece0f01ba1e8c072918500ce03de01f80e1068903d6033940902be11a43f680f500050386001858f1faa101407b80e1011656fca678801036d03de0018fd508d21fb407ac4790c3a163c0fd82c92a061fbc054857f1361039640995b881bb019c30e800302e244bc23282171c42163c194827903f611e423282cf0fde0be412c943b0f961b44a6781e503c23e84675406780ce036a05ec00106fd02763d1873281031ec489240678002) (ReplayFast.packedGroup 6 0x46740b38097009a02dc0b8829d03fe290c0cc404d88aa467403f800d00c6055c0c6817303ae05440264063812e07f428584670c3e45c4397854f2316018c255823a80ff059c062809703fa027405f814b02da04fc3f6861f00fe04ec2b9858a813b059c04b800d03fa02740a5816d03f204fc3f6861f08aa054403f8205034204ea04ec167012e003404e80fb016e05ac3e8828a81f703dc07d81fd0fda187c03f8573012e036c22c8151040a2194476869f015503ee0fe87ed0c3e01fc2b98097001a03140b281930c2252d40ac886511da4c4a04ec00d013a116404b81fd01f6154c0e88dcb0fda187c0a8807f020608140d0c57310ca23b434f40fb81f6059e0b3806b0189059e04b80db00ce144c062800d016e1154a4b8867108e03043fb855900e1057613f83d881df0f8423680cb948602e2062c1090025027605b855302b9025e084824c809b184414a400daba600342e0943f286a10ac065804d01de025c04e824f005e3c040628489116a218c15040efaba600342e08012819701ac009404da86a10aca1b943f034218dc29f804d012e50ec1b085bd0bd215ec0dd877b232d025e00685c12ba60932026c553001a51aca1b853f286a10ac21a8119287e170c2e081a10c6e20543df87b12bda16f41a9826f050e15ec0e495390f5a0c140f383870d22025a006c00d034208cc1068167011e07c41ea80cb286e05340fb938b286a11ac0778551009a574c31b853f0b7214dc35d9645183a2ca414c94610c22388a0b3d437034218dc0b340cb841a50d421a9437034207ac9fe80ca8467155c006420d801a574caa9855d068507deaa981a1001a4e2ca1b811906b6044ca1a843501de154402695d303ee07ac9fe80a503920a9c047823904664144106938519c6099c6b5423399be2c5c6b3949d04ce3f82106c6851ad107de0d0800d271650dc0778551009a574c31b826f03ee155c0f883d50466072401e8239041a2fcc5818d9d1b3e3684060849f1fc508e66e883f717fe2c3c0608fe2841b0d242ab85510a7e16e429b86bb2c8a37cc6f88b17180e03041064233a86e068431b882283ef50dc0d08637006e059e41181c88197023c0e4400daba6003404e80cb287e0312065d55302ce032c00c4167aba6003404e8066819711bc227800d2ba6093c24288b510c607dc0b38ebf019507de237844f090a22d4431806b2ab607a62a9823f0c220662006c00d034250dc13781ea801b50dc03983532ba6554c08981c9054e023c1ae824f01ae08e4119800d03d2555c36d88b9111a0a7c13282670aca07da026c1a105e60132150c0672ade03ea062c161024e067c2f980c485230a440db423f889e55bc104816b02b20662026d43702260724026943f047e2182034c81500d10a760b8816b07ae06920f7d04f095e00ec0f7429b889e0a5214cc44f2a62082214bc3d708960ebc771904d20d222cc183937c852b3b542a04253a2ce094a148d56f03490a2e084800d0eaa01aa141c4011d690a0636b8f2f2aad09f630d872a84f30d8c4094273a01a3e4c0e1902484db1a741b14063a77a12bc925806284d7113c38a426988da0b3212fc76d1c5900b6200802c832306440094131820e07a409881e500f2035c118815107e240247c68313170509164f580bf1849060e0c1825f0e16091212fc9ff1c99042e0eb81b9120a08c204bc0970742042a12ec0d702f9090e121815e84b312fc062424f808e09341f780da849b035c009424387f6011a120d253130508fe3419288847b053403e400180024622084c001021102de00080b684730004169423380022bba0c8c001032108a600085ee823f000408f422580025722110c0010af1086e0009528841f0004a8441ff800253ea0fcc00116cd07de0008b1283d3000457f41e580022db20ebc0011b1d07460008e6c839b000459641b98002358a0dbc001180506d60008d98834b00046f041a38002376a0cfc0011ba9066e0008dea8333000471d419380022e7a0c7c0011b0906360008e5a8317000463d417d800231ba0bdc001190d05de0008b8c82e7000470c4171800238020b6c0011a2d05ae0008db482cf0004584416580022dea0b0c0011b45057e0008baa82bb00045d3415b80022d2a0abc0011751053e0008d26829700046aa41438002314209fc0011a7d04ee0008d468267000466841318002331a097c001187d04ae0008cd882530004672412780023032092c0011845046e0008bf8822f0004613411580022b4a088c001179104360008cf882170004677410780022fb2081c0011cb103fe0008e3081fb000473740fb8002392a07bc0011ce103d617984ae81d31a0c8c040e585364242070cf9f03864062052c0a50256454206ed47b2901034630e914d0055029e03284cc8103134c9838f5c80fb1874a2d406d892e0082033c00118610126000855f021100ae04e855d001600ac04e401b803631b43ce8c7280371e7c351400b800601dca238837013a154404e940900ce07840ea804908d2461430e800300ee07ec31787ed001e511c29386010af616442e086190ca60b64a8180a700fa002c04082910b5e4614a0487ed003611ac03980b1029a0374036883d0ffa034417588cd025103763c8890721b64442040c095068901f60018077013a1704a04806703c20124377800f000601dc04e862f0b82)) (q (ReplayFast.packedGroup 6 0x2660a1817b0316083c226940901ae053421b817c812f013405e403da91200f409f40878212066c12780470026035c06d844b08ea1be424280130ba6176c45a80d711d6036c2b480aa80ff013403b406f87de0c4202dc47b23ce08b40d4896c80af1e8c61540438c36042201ec039039a032408a4039818602fc092402385b6091401140078d5e4aaa002c04d0aa2016c2158087000e0204ace855f24ae01bc2ae85572bca18dc2a6847b08fa10d4006800524e61b9c34180e9007a02dc01c8057008625047ab4057837a10441448f568073027c4c780390512015c15989d10725015e809900b1fce24dc803403d895a0db2002c04d0aa2016c04380812b3a157c92b855d0aae001423d847d001a02dc10e858f0b4e194401e802100fe01ec7ff90ad21123e7c35580572b1613047ee88d10146210c0828fff215a3e7c185809f0556417203fc01f132e3ffc856908920de1aac02b89c7081a1304144835d04aa233c82591a923760922037cfa501be540a01ec0b708f64794328846b085601fc01b803d1f4a01bc04e407f88fa11ec05b91e506860a24328846b0856259c04c807f215a42248379019043220248f8840d20f60e1c467868d2095020602d847b08d610ac0268551044e155c0408097009a043c079800d0c9a085c04c86510c9a03cc05b80d5132e40bc837901903864b0c7cf40d5842e02dc06c83fb01a903666098e0f0ffe381206ac07b2a9d026604c80b6812f0204026805b0aae089c0068551016e09cc4e887b68103013402d8557044e043c043800508f611f401b80450086025c1ad804d0aba16e407489410101025e026805b0856021c01e8fa5008a00dc2ab810f01e611ec235800d0aa202dc04b8099a3ca02746fd80d51839025e32880b7012e265c1d094830ce1025e4fd80b6810f016c21a8099012e021a04cc04d0c6e15342888658812f016c21d804d0c6e072404b861d0a720bda04bc63700b6089c0e4857d0b7a11ec026964b023211f42ab8551209e003408780990876025c30d853906b102765678b2514862c5a04bc6510d0615442ae9181074201fa02dc05b0526016c31b86f30a99021e08989a1039101a612381bf17e5016ea52919d00b610bc216804d03fa15740348135068101a60fe804d00b610cc31b822d22ee14e404e855d00d2021c4098774810f01342ae8557294a50fc8ce8551001a01fa034d43f000a46740fe804d00b610cc31b822d22ee14e404e855d0aae52940068551010e263cac5803b22d201a2043c1fd009a016c2198637045a45dc29c809d0aae154404394150099021e43b9023010e3e7a034c0b700d201fe05b807f1652025c6f88e25182a35cc30b81530535025e04b80d91bf20b9460340d9acd2509c2728c1a810f0ee4883407f964a305c7118e2905ca38aa02dc04d0aba4d8c02d844303fa45dc29c809d00fe204c84a407f809a15740fe8539013a15442af8113010e03cc2ab81b1001a02dc30d80cb00fd03563a98e26819712b4a4a913c812f30646fb955b1aed016e489805a810f18742cc950280b701348bb8637045a016c0fe855d0a72027404b81fd009a18dc11691770a7202742ae80870526155cad194a5287e467402d8447001a154405b8147106a032c04f86ed037a51c437740cbac46095406587bf0731032e144928f01030d0416d907d1f2640fc839808120a1021e0fe844700b6021a04bc813012d0276326859c810f01342ae8813009a45dc14986372b4608b4a1f919d0aa200340fe858f010e008404b89c7081a0a2412a837906f6157485690892096406485886ab046a1a2c9d1877f10ea20948ec86f10982429c02e8515234a417204bd2bd0ca5021e02685570c6e08b4a1f8551001a07f40a385a70f1a1f3434186bb095a10441bb837906f60a2415c83a10f6a407c85f91f92231016e02681fd088e154402d8557010e588ca4a837b06c5021e31b822d009a45dc079855d0aae529402d91e70f4e186c0068551016e07f429c859d00ff01a46fd8c1d1c4e1d4c594406980d2265c1fd83e917fe01fc6e8406981e601a459f8e4d00f601fcaa78c0e80ff030454682a91fa101a636a908b0eb22a3202dc04d03fa111c2a88069009a186c31b943f045a15740d5805b0f121984337914480d301a402687a7001a18dc050855101b24d8c0d8814700b606cc20682510cc216cc2df82710dca0d9415a40698c6e19a4116805b8362021a00cc04708de0062026c0c500d61564026805b0c4611a4062806b0bb200342e8804d00fe016c05b8243018a048404b943b00d250fc1b0809d035e01c403d88d71f550276006807f016e013412180c5024218dc08e853704c6466c7d5903300f6068a034c097001a0dc202dc0c500d600341218097102a047c3d88069081a104c1cf81b1206e016c2e8808280b70a243aa858f099e130c371910d223e016c2d086a70482434c15290c280ff01fc0624083902a047c391406383ca042c0c7404d812e00348ce943f009a018c08d404d801a50fc8ce804d013a056c0bb861703fe020a04ec04d072201340938395022d0136026806680ff154c035404d801a50fc8ce807f02ce025c02680b1019602740b540cb801a038c06a82fb038e02844b2409d816e05c40ff826a809b0034a1f919d012e0134031c165046206d40b0846f07c2032a026c00d287e) (q (ReplayFast.packedGroup 6 0x62405182370e86016206ec0f92115035e0f3909501fa03ec09081e701ee03cc376802b0aa24bfc77989130c5e035c30d80dd211603e426496010a6a18042bd834508ce04b43a540fd805603cc0f380f70dda157c59f80d9211503ee07b881281f341f4071907281ef157401540f38aae00aa06fc0df01b2310206bc02b01a2078409b9168818b076c0158633045a11f42ae80be813b2564b00828e8057031408484030056079c0f0809d2019031606280d70815003e26d800e81df135c00740e989aa003a073c4d3001d038e268800e81bf1b6c00740d98daa003a011c9eb004503561fc828080f313d4811405589fe01e2003c055000d034e09080d0819f16b43c5404380864b4a064c61d22d200dc4a140c38d261e6205fc049068502f6073919680db01b4812407b80f6003a011c0231a8502be05780bc817307cc0de80b6815305140a4809983d602a2042c08517f9024e8e6826d0961010e021861b049901e615f92768063003c018907a80d3070403440178f3a005a038c185167101463f9805080df591400740518eaa034c000403f893e003e6fd8079007e2ca4007806f00e200340498c92807f2e5404c80511652003c037803f287e324a037c06f00e102662a880708127154401f405180a2377471680931b621e8c0aa8098812738b46ee922b1c6e37741f484891bba0fa40e080710172024c649817f116e217411e81ce81271184038861d001e1a8410b9447029a122445b885d0752073a01cd11922261f5488d400f80722e540078c1d04be37ea03cc55f00e101be2ae8e34807301245948071001e307401c938b192637ec23894270aa2389a007c0391bf638bc05f8cf5001e38dc038861d00f22e548a6840500de36c203cc0711ee6324c3c98db1072a38b2007ce2f00e211a418e8c93001e030c5ca403f80f2389a007c071017e33d430e8e2f0006003c8a6840501264614a04803f1b6238b434d835f07de1e8c13b82c120d502fe038861d1c5e02fc234831d1926030c5ca8003001e4534a0594091a7236c47168e27029a1e8c3068f4311e24fd2061d1a305a102fe71b807107f20a2405f8c9300724e2c061831d0c3a1e4c2328db10496104c8be8d38818701c41fc8e37017e324c01c938b172a2bb460e40bf88e2579c71640bd959652245fb40af819e2bca054c273016d027606d80ab02b2019a03cc755013a01e440980ae813b11c427280ff00f304842388755284e307403580d1016e0fec03c80f3058d01e63aa8471284e3074035812101a202dc1fd84891172211c03c809d017d01e605b8cf500f24f7a04ec489116e217445c8831116a22b444888b3226611c4a138c1d017a027419480a8817f0fec24488b9108e11c4a138c1d29d235e205ec17f1bba05e423c832904ea12cc69c80a905d60b0c48a40af88e2139471b812108e2509c60e80d1016e0fec24488b3226622dc42e88b5115a244c9ea86fd013a05e409080d1016e0fec24488b910624f5437e875b0e7a507c3c8869708e222cc89994a700ee22dc417861d03f602bc03987e10f7202f495d933f05b102f629a93411156437c1c48a3e815f0fec24488b9108e4f7a04ec223043e17742e985210162048c0e58a5c801f4ea4a07800e810307ec318861b0fda1da404e80af12de152c2a48080817337745ca8dfb183a13ec716405188da377201cc6131c5e1f046ee402980ce066c00980d701b617cc055400b8c3a45a410b958b00be08ba000c00102be0314090800b0072035c014800f00a2025e04b8161089e046a04bc44b08aa049a028c00b018a00e406b81210052003c0288097034a05c4092816b08da0a8c0cc4097818a002c01c80d7024200a40078051012e06d40b0811b2ade459c134409781fa031400580390052035c090800f00a20cb405c809700cd02e60cf82910372218c45a825a812f525c43188b504d2011a043c00d00ed0146114813302560434088812904a6525a014c0d7007a08a42058028807b048401540398aa603f2005c0fd0aa603f406280f700720484203800b00a203b401e884c80a30cdc07e403981ee031401c80fc807b048401e40398242093c06b800b066e00a609080ed007a3f32000c0c501ee021c07e80510002188c04b804700720fb406b8109038203f4206819b00520b647f8402988d23c043c8802902aa02aa01cc0d701a9000602880f7010e03f406b8001008e00e408d816d036a0f8423694bf0aa605aa01cc047007206dc0a780bf0fa100e607e8047021202e45f0855307da070406b80ed00723f347528ea108120cc406440b9808e11b41f682dd148604ea000c04701ae000408d80ef036900060e080d702120fb419b832d081255040ff8ee70262099487588b510c622740008767017a0a5c026818a80033cfca4c8791052200041b5409793be1e4404b817b0316083ca0480d7029a05f404cc36b22be43aa028c0f7010e03f404c80b900a2030c12e40518e4e02e44bb80f306ba1e44a048051029a05ec014818a8173070406b840d01ae042419b832d0262035405e804d03160574097409981ee021c0e0809901ae086c20680a12012000405c40d5812e05f2064c0f905ba041a05cc161023602e41108a42813303f423f879101860262056c0ad088d030e07980d700a3042412781c1081a027402887cf0d0d027631b81010455) (ReplayFast.packedGroup 6 0x1ae400340839f26422c0779072809b3ee488980ef21e9007e844801f01c603a47d8401f9f76039c87c40018156009400f9495009a000484580ef1f25000604480250a6a020c7798001027201942d480e48113525406e401f800e1af4a2f801e80ab12a48ea401f8156007c02a8042803f02ac00385150ffa1a3c8c080fc80331d6403780db0032027400f804280331de4905865d00de036c05780710eb212b404495ed00321f5c88c401fa5aa030c00f40898d76008200fc0af144202e200ec01d003e0254047806b80de12ba00ec089003e023415c80f900d6022c04781350a6a043c1ac801d040216bc07d408d8112007c04a80f901b9022615e801f803e04fc07c806100ca0234015808901b9007e07c801f013600dc0f6809101be16c407d81438d7a009400340df81224cbc00f809101f2037a04dc04900ba026a09fc143009204fc00f906082870cfc07c8049027e00ec88184f324961f6c882413f80760194271809a8277113c24540898b721aec0444137821e001c00988588237001c009872c8003046c00041238246000208cc119000104d674a80008007000c0004133900a0002068c0d10001032606480008127024c0004131a76e0002040c0810001002e0058000825f4e54000407d80fa0002069c0d3000104b6444800082571ed40004129863a0002093c363000104963fd800082431dd4000411fa722000208ad1690001043e31780008213192400040f98b820002076c5bf0001036e318800081af171400040cd8ac60002057c653000102ae3288000813b193c00040978c9a0002041c64b000101fe30e800080e3186c000406f8aa20002035c0010bea11142ff85fb0bda046c329405183b20142033d3af0001018e6408707191101762ab800080a344bc000404d8f5e0002023c7191d063a4a003c6ed000e1b92021cf9320fa039c839403dab2a0272015c04300560004066808f080a069c2ae802f12260134023864f007a427a026c001034e17042a8802b080a07bc06e40478a6a16bca3f843880870004024802b019a023c20281a7291e0f3a01ec001007a069c2e08551005610140f79072807b069c015840500861c4c13084390002033404785c129261544024802501a2244c01e8fd5141205d2021c02b000203340478049291d00f606c8b3f1c9a00fc6148e0b2ab6361a015c0010b8201240d3802b080655ac0f8855d27f64f1c05f402b8002170402481a7005607c4a4980d12ba100ae00085c10aa2012431a81a7003e07ac827855d005e01bc29e853f068a02fc1678479064e0efc1d9802b0b6e204c2fe813480030124000402f8dda1014003801304261b92014c405003d004e376800723010006009800100d5009e3e78071004100962ae85610001006686b810f21a90056225885b10ba227445b93d08003093400080da801f160c00740018032057c0558001003209340128155004e0284a1f8014804f00940268025003209342e5805101050006012824d00321d540008047233a066c3f980631d1602aa00cc24d002600f4014824d002600f401280db003203e403f4019849a004c01e8097004e093c00c8067090222d4431956f03d1009ea978025849a009404b8067049e011c1128481116a218c06d8ebf015500960178013007a5024724810908d2188c3928f3c800f02bc02182bb0d2a1a4c34886df0dc20a2402482bd055a001c7d890ff219242ec012933310ea22048ec8bdd2202009c876853f0a7a4a8406b90fc804f1974330926124be047a003c6910d2a1a4c0038129024e03b47d18fb500664ccc02e802681db04540c8402790ea22048ec834f24c2047c7e1839f0b1e53da003c6910d2a1a4c29f853d024a009c856853f0d221a5432e80ed000e4172076d005200221fc0904007800e03b482541259f0204947d4412181da035c82e40ed910646a499990b081af1abc00393171fd502be370804305761a54349868f0d2219ec14490e7217243548718033057a0ab47d690c701ce435c29f853d2006035c872404fa35a5922021c6df09c21a3c348812b025a04bc02186cb04fa0af42a881310abe02bc15680ed0d2a1b7c1a08303026619ec3eb8f7d1fbe3f847f28121009d04ce07686911fb104c615d86950d223b22097c6df102504b636f881882570aec8314115822a1ed2093c1271f8104a686580e71f51049e87f80e7221904967d68fbf1f823ec47d1800700663b2a091c22f04f104861cf8682823f0174356411da682173208dc64f0ca9046632880dc818b0f4406240cd8b82033202bc05717f5045e7cf907b022b039c84440ad815a180205ec6690cba371405e40f381e639a2089c0d9213d044601f8e0e821f039c7d6410d81b21f8a085c14d050504261038210820f02dc2a8815e820b01ec7cf4103981600fc60440ff807e3eba07ec02122e6424207dc02120c61f6484540f984b2049a07bc4ed018903ce3e08dec81bf037402287ea81af08d435780070de2220c445879725e903164ac83ce8147112c2dd40038c3a000c9ca8076813b1c2c02cc0d90ebd007e07b80c501e6318400f81e701be422a015c59f2729007e079801f0056154497f401f81e6079c02c80dd289a007a02cc0f701e61bb200fc0d701e600ac0ed81e70abe037403b908b0a7e019404d801f07a200844ac90251fea414404e8fd1030e)))) (q (q (ReplayFast.packedGroup 6 0x32e01280490e950326a138026818f012401295c2818b56cc01340c1a8c2009a05fd56f004d02d605a8026817b0b9401340bba96a009a05cc02524d102c60608026815f009470f40ad804a397a054c0250e6d01d603a8026814f012407540a3804a382a04fc025185102660128cb2812f009465a408d804a372a043c025181d020e0128c3280ef009461a4073804a01241a04061804a393202fc0251c390166012881280ab01744be802880a7036c02f80610455010e013804901a600248ea4037809200dc03b401d8092009c05b8fdd00ba0d54082400781b6009403980af1026001c29c85352606025400c808c800f036c039891303fa1804003857f032e0074054400781b6009403980af000207f4330866923a212b400380970a7e023201fc04301ce020a005c0270092034c05b804500e601ec01b8ca700163e4a01bc027009201ec10e81811f26015481240278092009c591402b80ba00fa002c00500ba01ca013c025009201bc5988b3f005602dc01b8049004d00de01b84231ef1009e3f98027166d01060128813024100de0248b35004f009c015c0490056244458a80490056021c012804900560f8c051844f12222cfc0c28041160222bc45b882f006d01068ce802a806f0174086402b804a01240688ad700de2cc459f80410b922bf401b802b0652027c5784037804a01240378b3115ae185459f84df168100ae0128049008201bc5988b3f005613945a0402b804a0124051844f00822cfc0378b3105fa121c06380bb116622d445c913310c620c44df803712d62c04165802b0bbe1fa411194d700a604f44108025009201bc5988b3f0e0a545c414402b804a012402080a3089e2cfc24388b303ea01bc59882fd006e22dc41788b91062172457e84670c2a017406c80590dfa145c0938791013201dc0158b1507c61f9204cd1330c5a53342188098814701240688ad6813f01240128b3f2aae22e441886d708ce027c093879101a9027e02480252b262cfa013c04900de009c5a084b500ba01240378b31005300fc0954027804e01bc01480b6804f009c03780b7233a01244e28e1115ad009e024809f15fa04cc0538057004d027e04f80a3014f01245a040a3804a01240378b31167e1c2c05b83fb230a04b4058839b1601027e0128049167e01bc59885c915ad001602480250009026e0088106813303643ee4031823200c204bc0250245025603880ca812301e4080408f80f2391a040c025179501fe008812480f30124068406b8092009495f40578e620202026c3ed01450106024803708e22c8a014c04915d22b5c0148b368077144c2288f79125a255c36b88bd1d5a02dc48886fb128e2f0a01cc201015900de0248ae8800b03b4002403587f6122445c88b711ba2174417800f80f603640e9800f0fc900a62388e10803f113c03c40138072004c0e089d1038200a4024801f002600d401b8961006100d601a902e80530124009902f005200e40e0809f057e00d201cc013003a041a014c0130052038a01ad06f038a406200fc013007601aa009c013002200d4012801f01fa427a00fc013012e004448986cd0072007c74e811c807303bc095403581ca041c070902e8027004c0269113006a3ee40748099220d00d605c803880270104012804900ae01dc01a80132235015e012811a8083009402b9106806b164c81a4009801200d406440058022002c0558041122601fc0fd9341000a022400f404f8d7a013a046c07301b9022e0a6807c80f3117470e4047808e29e42b3828d1e6501ce00885cc80db3e0c8b3871c805f076c00e402983aa0072008c0ab01ae004401781c100da00bc06b81168023004406b80f912b249b4046401181ae0044012805700de408c01780ab022d004606b802f005201cc03c80f90156025c012809b00220084045811301e5022e06b80f90052025c017807300f2026c008853d0a7e2564012917b079e101405f40799cfa3bdc0778eea80e7035c07c8090805302ac01780d700523e7a017c1dd005d00462d4801127cd01b60378f9f00f2023c014d09f01d2422200ec05d0007000c25b801d12b20f44014802f00ca253c010908b004a0364079402980520f3a001c0250006004c024802f0b7201b403b4003800600bc03780f5023100be055800380ba01bc3ac8003212a022c0184003805e000c3ac8959014e01941e892030a7e0adc27490950cba19a401281e303ce025c75c80bd08ce04c420787b28007012401280bf000600be07c801d025e12dc27c4003812a01cc20280c500e6009404a802f000610140f680dd26761bba039c00300ee025414287cf00da256429e853f1329000e0f38077012a000c03980fb00de03dc1e88021004e077c13d813b035903ee04a875901f600c207ec0070d7a045a07dc06f01150066012801881cf139c0a140c3985a398472f82e51c7d010603f81fb0092030c02080671316085455293028017002c01b898f2d1e495a072cf1f0185038e02482bd013d0116024807680830104022811481bf02ac7cf40c3812e042482780450a5a14949a586550cc2030c0a280f90afd006600c8006818701140a289432c7102e60378720813301bc950904f0131026e06d85350ca9024603785d4811f02dc07c85d4811b025c08492450a6a47ec32a408b89ee4bfa02bc6bd000d005e00b80568113) (ReplayFast.packedGroup 5 0x12c06580a50042011c0354021978a02045e3803b179900660bc8005038205340a0801907f6534200cc003010e302c02e8018802f19e40bc847b2b4a00140e0801708be0d440108401077a00a401192968053117c1e0825700b5008e1ea845f0016000c0e0814d01a203841c281cf0196217406b890d116e25042448bc480430d44a4280f0802f00140058003002e42c40559090803f008c002c00b000a0102005c029006a00bc055802900de12d401a801f08c604a401b807d02c6014402987690f9e0174010807b001603fc0d64037805200d40968072806b0004653806f0052007c231805500023272018cca7004a025a017d3d5025a031c8c240298006304c0018c2d000601dc012c05d0049007e000801f18ea000401483fb003e329c017841f0d6a227445a8488805f013402e807a80530004646801f80de1fb403881c1003e11a40948067230a511c048808f1c92029c92b80d30a8e015c02287cf03661034283819d20c1007e00f80ab0382028400180852019007e014802f003e0112017c3fb038250fc1e2401f8006163c00f85e5004500a60018c12803f0fec00f8085039d008e001827b0c25007e42e88b70911000e02e8002802322d443180be800701ec00e81c10006038c009400980f6016400980e31f3d000e057876d0159000602e800100f2041c001800180ba00440048001003d004e06c8012803f036400f80138026427a00fc06f204630b400cc02500523022009c0d90156422a008c009020e017406c80112116050c00c400980020024083807900ed0026000807700ba000e03d81c1003a00240218ec301ca004c032805900de11a404980310d9a0224af280ab0005007606f8f92800700dc074908a8003000402e806f0406008c001847105fa01b471f40039c0a02bc69b803d2cbd000603780010006381400e805f018a21ac4ab801f00be4e0c051401d8006381400080bd1c410006233805d00e20074008811f0002049c0018e0501623f440b4811102550076001805d04063814058801d016e01ec0558fd100923e4a001c00308e2080c0618e11020e004402c9094800711c400183e307de0fe4064844f1f0622d44318e3f1bc636ec67d86111f6e0a0a001c03508ce11c4060806100221fb4038805d012a036401f802f00064194772804f003100d623880b707f603044ed402781b600e2012c035004d003e0078026803f009400f40c3804a030c01340e9804a04da044c0250111018e0128062809301241aa40e7804a03ca011c04900450396024968e80f701ec013405b81b6016a070c04925150376012818281af009428a40d381b60bda068c04902dd)) (q (ReplayFast.packedGroup 4 0x2ef430880bb0412042c62a40098006026a002c0e704f602cc05e81ac80070004002803100020014005806f194e00240018bb501160004645879d00c63dfc4a888ed190200ac1dd4009800201bc0028ca70016006c0048c8b18d232040aa802b0415002600083fb001e1834009809918e612240aa80090b2e22d400a81cf0f7223ac0bc8f430b1201142b980ed2571004e1fd8016801f00040078099072a0232007c00107f6122406a8009116a22dc448889d11d6253442e882f29421f944e48c730d9e1b4c0aa865f0d6a112c1ba81d306960d34ab6803300ea2304465881d104a20b48eb870101690016002806f001602a406e800b00b2429a004c07b0382004c071801c800b00241fd800b0006001424488b5185a30dc253948a80130014001800b010e003c0e080cd0011003e0058003000a003c1fd8019010600946154019802e307c04f95ef1ef1005eaf794a0801f005c0058003000a021c6058c0918221c1c3ce8f7f12a2254c42e88db105e20c42508bc50032007c034828317fe0fa402e800e803f302c608879d010e30243838f7f12a223b41dd810301da407405c901a8033021c6048c0b0f3a1c1c7bf895111da05341dd805d0205005e00281fd0016000c00f847b0cf244a400b87b12bda02e422f8351005200649718283077a) (q (ReplayFast.packedGroup 2 0x3e00189110001002e03c8002800301bc000800300f232345de8c9d0022002a001c003020d002e00180010016041c03c81951779002e00180012aae11ac20a89ab13ae041c6218489080a3f541f78c7506a2279c01695bf194e033c005886b12ae528465b80710fda118c01385048017000c000810700f2) (ReplayFast.packedGroup 1 0xa00040068002800b0004001806f000a027402e8006800b0004001800b001e01bc3e7804500fe01c400280092235)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33027 : (runProg 6 (evenMask 217) (s33027,get4 s33027 0) p33027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h63 h64 h80 h88 h96 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33027 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3199,(R Z7094 u64 64),(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4354,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,(R Z5131 u106 106),Z1441,Z1441⟩,⟨(R u109 Z2328 109),(R Z5720 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z163,Z3498,(R (R Z7456 u16 16) u80 80),Z163⟩,⟨Z984,Z4606,Z984,Z984⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5259 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2525 49),Z5976,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3760,(R Z7768 u64 64),(R Z322 u39 39)⟩,⟨Z1146,(R (R Z4825 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1868,(R (R Z5407 u63 63) u127 127),Z1868,Z1868⟩,⟨Z2738,(R (R Z6334 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨Z519,(R Z4094 u106 106),Z519,Z519⟩,⟨Z1344,(R Z4991 u96 96),Z1344,Z1344⟩,⟨Z2145,Z5557,Z2145,Z2145⟩,⟨(R u49 Z2908 49),(R Z6747 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R (R Z7296 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),(R (R Z4420 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),Z5159,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z5752 u63 63) u96 96) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z193,Z3570,(R (R Z7479 u16 16) u80 80),Z193⟩,⟨(R Z1015 u24 24),(R (R Z4706 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1729,(R Z5293 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R (R Z6041 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3813,(R Z7842 u64 64),Z353⟩,⟨Z1186,(R Z4857 u96 96),Z1186,Z1186⟩,⟨(R Z1948 u40 40),Z5445,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2771,Z6360,Z2771,Z2771⟩⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,⟨Z1362,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1362,Z1362⟩,⟨Z2222,(R (R Z5601 u96 96) u106 106),Z2222,Z2222⟩,⟨(R u60 Z2961 60),(R Z6799 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R (R Z7405 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),Z5204,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5803,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z262,Z3632,(R Z7556 u64 64),Z262⟩,⟨Z1039,Z4739,Z1039,Z1039⟩,⟨(R Z1791 u39 39),Z5325,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z6180,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R Z4903 u63 63) u127 127),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5479,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2794,(R Z6508 u44 44),Z2794,Z2794⟩⟩,⟨⟨Z565,Z4206,Z565,Z565⟩,⟨Z1396,Z5074,Z1396,Z1396⟩,⟨Z2275,(R (R (R Z5637 u63 63) u106 106) u127 127),Z2275,Z2275⟩,⟨(R u60 Z3009 60),(R Z6882 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R (R Z7435 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z933,(R (R (R Z4550 u63 63) u96 96) u127 127),Z933,Z933⟩,⟨(R u93 Z1532 93),Z5230,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3672,(R Z7722 u64 64),Z291⟩,⟨Z1113,(R Z4773 u96 96),Z1113,Z1113⟩,⟨Z1847,(R Z5364 u96 96),Z1847,Z1847⟩,⟨Z2670,(R (R Z6300 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z488,Z4016,Z488,Z488⟩,⟨Z1315,Z4953,Z1315,Z1315⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5526,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u104 Z2869 104),(R Z6642 u44 44),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z605,Z4275,Z605,Z605⟩,⟨Z1419,(R (R Z5101 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u45 Z2305 45),Z5675,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6964 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3207,(R (R Z7191 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),(R (R Z4366 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1460 u96 96),(R Z5139 u96 96),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z5733 u96 96) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z172,Z3505,(R (R (R Z7460 u16 16) u64 64) u80 80),Z172⟩,⟨Z989,(R (R Z4620 u63 63) u127 127),Z989,Z989⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5264 u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3764,(R Z7786 u64 64),(R u103 Z330 103)⟩,⟨Z1165,Z4833,Z1165,Z1165⟩,⟨(R Z1894 u39 39),(R Z5420 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,(R (R Z6340 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z530,(R (R Z4117 u63 63) u127 127),Z530,Z530⟩,⟨Z1349,(R (R Z5005 u96 96) u106 106),Z1349,Z1349⟩,⟨(R Z2159 u44 44),(R (R (R Z5571 u63 63) u106 106) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R (R Z7303 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R Z4442 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5174 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z5770 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R (R Z7483 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u88 Z1020 88),(R (R Z4718 u63 63) u127 127),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1737,Z5299,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z6052,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3825,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1228 88),(R (R Z4867 u63 63) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z1961 104),Z5452,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2777,Z6406,Z2777,Z2777⟩⟩,⟨⟨Z550,Z4169,Z550,Z550⟩,⟨Z1375,Z5049,Z1375,Z1375⟩,⟨Z2229,(R (R (R Z5607 u63 63) u96 96) u127 127),Z2229,Z2229⟩,⟨Z2979,(R Z6817 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨Z88,Z3397,(R (R Z7409 u16 16) u80 80),Z88⟩,⟨Z904,(R (R Z4512 u63 63) u127 127),Z904,Z904⟩,⟨Z1500,(R Z5211 u96 96),Z1500,Z1500⟩,⟨(R u104 Z2466 104),Z5809,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z267,Z3639,(R Z7596 u64 64),Z267⟩,⟨(R u29 Z1051 29),Z4753,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1808 103),Z5338,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),(R Z6208 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),(R Z4914 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),(R Z5492 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),Z6536,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z579,Z4245,Z579,Z579⟩,⟨Z1407,Z5083,Z1407,Z1407⟩,⟨(R Z2290 u106 106),Z5648,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3045,(R (R Z6932 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R (R Z7440 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z954,Z4556,Z954,Z954⟩,⟨(R u93 Z1536 93),(R Z5236 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R (R Z5859 u63 63) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z295,Z3679,(R Z7732 u64 64),Z295⟩,⟨(R Z1118 u24 24),(R (R Z4783 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1851 104),(R Z5371 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2677,(R (R Z6308 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,⟨Z1322,(R (R Z4965 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u104 Z2071 104),(R Z5533 u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 (R u88 Z2876 88) 104),Z6656,(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩,⟨⟨(R Z612 u80 80),Z4298,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5108 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z5700,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7053 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3311 u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z715,Z4374,Z715,Z715⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5146 u96 96),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2336 45),(R Z5738 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3528,(R (R (R Z7471 u16 16) u44 44) u80 80),Z182⟩,⟨Z997,(R Z4667 u106 106),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5275,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6004 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3774,(R Z7821 u44 44),Z340⟩,⟨(R u88 Z1177 88),(R Z4842 u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5430 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2756,(R (R Z6344 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,⟨Z1353,(R Z5014 u106 106),Z1353,Z1353⟩,⟨Z2205,(R (R Z5580 u63 63) u127 127),Z2205,Z2205⟩,⟨Z2946,(R (R Z6784 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,Z7323,(R u1 Z44 1)⟩,⟨Z776,Z4462,Z776,Z776⟩,⟨(R u93 Z1487 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5781,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z247,Z3613,(R (R (R Z7487 u16 16) u64 64) u80 80),Z247⟩,⟨Z1024,(R (R Z4730 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1761,(R (R Z5306 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z6100 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3830,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u88 Z1234 88),(R (R Z4875 u63 63) u127 127),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1969,(R Z5458 u96 96),Z1969,Z1969⟩,⟨Z2781,(R Z6424 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z557,Z4184,Z557,Z557⟩,⟨Z1383,Z5058,Z1383,Z1383⟩,⟨Z2235,(R (R Z5616 u63 63) u127 127),Z2235,Z2235⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6847 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u1 Z92 1)⟩,⟨Z908,(R Z4529 u96 96),Z908,Z908⟩,⟨(R u29 Z1504 29),Z5217,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2478 104),(R Z5838 u106 106),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z281,Z3645,(R Z7626 u64 64),Z281⟩,⟨(R u93 Z1076 93),(R Z4761 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5347,Z1821,Z1821⟩,⟨(R u60 Z2637 60),Z6244,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨(R u93 Z1281 93),(R Z4926 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5498 u63 63) u127 127),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u103 Z2832 103),Z6560,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4252 u63 63) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1411,Z5088,Z1411,Z1411⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5654 u96 96),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3049 u124 124),(R (R (R Z6939 u16 16) u44 44) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3464,(R (R Z7444 u16 16) u80 80),Z139⟩,⟨Z960,Z4582,Z960,Z960⟩,⟨(R u29 Z1556 29),Z5243,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z299,Z3715,(R Z7749 u44 44),Z299⟩,⟨(R u88 Z1124 88),(R (R Z4798 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u104 Z1856 104),Z5378,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2682 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4048 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1329,(R (R Z4978 u63 63) u127 127),Z1329,Z1329⟩,⟨(R u104 Z2082 104),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u88 Z2881 88),(R Z6688 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z616 u80 80),Z4318,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1427,(R (R Z5114 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2318 109),(R Z5708 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4402,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),Z5153,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R Z5745 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3534,(R (R Z7475 u16 16) u80 80),Z189⟩,⟨Z1004,(R (R (R Z4672 u63 63) u106 106) u127 127),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6020,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3799,(R (R Z7831 u44 44) u64 64),(R u103 Z344 103)⟩,⟨(R u88 Z1181 88),(R Z4850 u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z5439,Z1943,Z1943⟩,⟨Z2760,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2760,Z2760⟩⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,⟨Z1357,Z5023,Z1357,Z1357⟩,⟨Z2217,Z5593,Z2217,Z2217⟩,⟨Z2952,(R (R Z6789 u16 16) u80 80),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R (R Z7398 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4468 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),Z5194,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5796 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z255,Z3617,(R Z7521 u64 64),Z255⟩,⟨(R u88 Z1032 88),Z4734,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1786 u39 39),Z5315,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z6136,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3847,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u88 Z1246 88),(R (R Z4893 u63 63) u127 127),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5472 u63 63) u127 127),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2785,(R Z6448 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z561,Z4190,Z561,Z561⟩,⟨Z1392,Z5069,Z1392,Z1392⟩,⟨Z2239,Z5623,Z2239,Z2239⟩,⟨Z2999,(R (R Z6868 u44 44) u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R (R Z7420 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z927,(R Z4536 u96 96),Z927,Z927⟩,⟨(R u29 Z1508 29),(R Z5224 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R Z5843 u106 106),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z285,Z3653,(R Z7712 u44 44),Z285⟩,⟨Z1091,Z4768,Z1091,Z1091⟩,⟨(R (R Z1839 u40 40) u44 44),Z5358,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2647,(R Z6268 u44 44),Z2647,Z2647⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨(R u93 Z1293 93),Z4942,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5505 u63 63) u127 127),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6580,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z595,Z4262,Z595,Z595⟩,⟨Z1415,(R Z5095 u106 106),Z1415,Z1415⟩,⟨(R u45 Z2300 45),(R (R (R Z5662 u63 63) u96 96) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3061 60),(R (R Z6943 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z158,Z3491,(R (R Z7451 u16 16) u80 80),Z158⟩,⟨Z979,(R (R Z4588 u63 63) u127 127),Z979,Z979⟩,⟨(R u93 Z1590 93),Z5249,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z5964,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3735,(R Z7758 u64 64),Z305⟩,⟨(R u88 Z1133 88),(R Z4806 u106 106),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1860,Z5385,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨Z1336,Z4982,Z1336,Z1336⟩,⟨(R u45 Z2090 45),(R (R Z5550 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u104 (R u88 Z2885 88) 104),(R Z6712 u64 64),(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4342 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1431 60),Z5122,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2322 109),(R Z5715 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u64 64),(R (R Z7078 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3202,(R Z7127 u64 64),(R u1 Z18 1)⟩,⟨Z671,Z4362,Z671,Z671⟩,⟨Z1442,Z5133,Z1442,Z1442⟩,⟨Z2329,(R Z5723 u96 96),Z2329,Z2329⟩⟩,⟨⟨Z164,Z3500,(R (R Z7457 u16 16) u80 80),Z164⟩,⟨Z985,Z4614,Z985,Z985⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5261 u96 96) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z5980,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3761,(R Z7776 u44 44),(R Z323 u39 39)⟩,⟨Z1148,(R Z4827 u96 96),Z1148,Z1148⟩,⟨Z1871,(R (R Z5411 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2744,(R (R Z6335 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z520,Z4104,Z520,Z520⟩,⟨Z1345,Z4997,Z1345,Z1345⟩,⟨Z2156,(R (R Z5558 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2916,(R (R Z6749 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R Z7298 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4422,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),Z5160,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2365 109),(R Z5754 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R (R Z7480 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1016 88),(R (R Z4707 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1730,(R Z5294 u106 106),Z1730,Z1730⟩,⟨Z2575,(R (R Z6042 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z354,Z3818,(R Z7847 u64 64),Z354⟩,⟨Z1187,(R (R (R Z4858 u63 63) u96 96) u127 127),Z1187,Z1187⟩,⟨(R Z1950 u40 40),(R Z5447 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2773,Z6380,Z2773,Z2773⟩⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,⟨Z1368,Z5043,Z1368,Z1368⟩,⟨Z2223,(R Z5603 u96 96),Z2223,Z2223⟩,⟨(R u60 Z2962 60),(R Z6805 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,(R (R Z7406 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4506,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1497 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5805,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z263,Z3633,(R Z7565 u64 64),Z263⟩,⟨Z1042,Z4741,Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R (R Z5326 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),Z6184,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u88 Z1252 88) u96 96),Z4907,(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5480 u63 63) u127 127),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R (R Z2808 u39 39) u63 63),Z6524,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z567,(R Z4210 u96 96),Z567,Z567⟩,⟨Z1401,Z5076,Z1401,Z1401⟩,⟨Z2277,(R (R Z5642 u63 63) u127 127),Z2277,Z2277⟩,⟨Z3019,(R Z6883 u64 64),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u65 Z117 65)⟩,⟨Z934,(R (R (R Z4551 u63 63) u96 96) u127 127),Z934,Z934⟩,⟨(R u93 Z1533 93),Z5231,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z5855,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3674,(R Z7726 u64 64),Z292⟩,⟨Z1114,(R Z4777 u106 106),Z1114,Z1114⟩,⟨Z1848,(R (R Z5366 u96 96) u106 106),Z1848,Z1848⟩,⟨Z2673,(R (R Z6305 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z491,(R Z4022 u106 106),Z491,Z491⟩,⟨Z1316,(R Z4959 u106 106),Z1316,Z1316⟩,⟨(R u104 Z2067 104),Z5527,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u88 Z2873 88),(R Z6644 u44 44),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z606,Z4276,Z606,Z606⟩,⟨(R u60 Z1420 60),Z5103,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),(R (R Z5679 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6994 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3208,(R (R Z7193 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),(R (R Z4367 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5141 u96 96) u106 106),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z5734 u96 96) u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z175,Z3506,(R (R (R Z7468 u16 16) u44 44) u80 80),Z175⟩,⟨Z991,(R Z4654 u106 106),Z991,Z991⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5266 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z5994,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3765,(R Z7790 u64 64),Z331⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5425,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R (R Z6341 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z531,(R (R Z4118 u63 63) u127 127),Z531,Z531⟩,⟨Z1350,(R Z5006 u96 96),Z1350,Z1350⟩,⟨(R Z2160 u44 44),Z5573,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2933 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7304 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R Z4444 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5176 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R Z5772 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R (R Z7484 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1021 88),(R (R Z4719 u63 63) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨(R u49 Z2586 49),(R Z6074 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3826,Z380,Z380⟩,⟨(R u88 Z1230 88),(R Z4869 u106 106),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u104 Z1962 104),(R (R Z5453 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2778,Z6408,Z2778,Z2778⟩⟩,⟨⟨Z551,Z4170,Z551,Z551⟩,⟨Z1376,(R (R Z5050 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2230,(R Z5610 u106 106),Z2230,Z2230⟩,⟨Z2990,(R Z6832 u44 44),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z905,(R Z4514 u96 96),Z905,Z905⟩,⟨(R u29 Z1501 29),Z5213,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u104 Z2469 104),(R (R Z5810 u63 63) u127 127),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z270,Z3641,(R Z7604 u64 64),Z270⟩,⟨(R u29 Z1057 29),Z4755,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),(R (R Z5339 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R u29 Z1260 29),Z4916,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2021 103),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),(R Z6542 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4249 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1408,Z5084,Z1408,Z1408⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5649 u63 63) u127 127),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6933 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R (R Z7441 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z957,Z4573,Z957,Z957⟩,⟨Z1553,Z5238,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z296,Z3708,(R Z7734 u44 44),Z296⟩,⟨(R Z1119 u24 24),Z4787,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R (R (R Z5372 u63 63) u96 96) u127 127),Z1852,Z1852⟩,⟨(R Z2678 u124 124),(R (R Z6310 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z502,(R (R Z4045 u63 63) u127 127),Z502,Z502⟩,⟨Z1323,Z4969,Z1323,Z1323⟩,⟨(R u104 Z2072 104),(R (R Z5535 u96 96) u106 106),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2877,Z6664,Z2877,Z2877⟩⟩,⟨⟨(R Z613 u80 80),Z4306,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,Z5109,Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7067 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z7198 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R Z4378 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R (R Z5147 u63 63) u96 96) u127 127),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2337 45),(R Z5741 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z184,Z3530,(R (R (R Z7472 u16 16) u44 44) u80 80),Z184⟩,⟨Z998,(R Z4668 u106 106),Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5276 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6008,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3787,(R (R Z7822 u44 44) u64 64),(R u103 Z341 103)⟩,⟨(R u88 Z1178 88),Z4844,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1924,(R Z5432 u96 96),Z1924,Z1924⟩,⟨Z2757,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z536,Z4126,Z536,Z536⟩,⟨Z1354,Z5016,Z1354,Z1354⟩,⟨Z2209,(R (R Z5586 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u60 Z2947 60),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R Z7346 u44 44),(R u1 Z45 1)⟩,⟨Z830,Z4464,Z830,Z830⟩,⟨(R u93 Z1488 93),Z5188,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z249,Z3614,(R (R (R Z7488 u16 16) u64 64) u80 80),Z249⟩,⟨(R u88 Z1026 88),(R (R Z4731 u63 63) u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1762 u106 106),Z5308,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3831,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1237 88),(R Z4884 u106 106),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1975,(R Z5459 u96 96),Z1975,Z1975⟩,⟨Z2782,Z6428,Z2782,Z2782⟩⟩,⟨⟨Z558,(R (R Z4186 u63 63) u127 127),Z558,Z558⟩,⟨Z1388,Z5059,Z1388,Z1388⟩,⟨Z2236,Z5619,Z2236,Z2236⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6849 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3417,(R (R Z7417 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z920,(R Z4533 u96 96),Z920,Z920⟩,⟨(R u29 Z1505 29),Z5220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2484 u80 80),(R Z5839 u106 106),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z282,Z3647,(R Z7631 u64 64),Z282⟩,⟨(R u93 Z1077 93),Z4763,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5350,Z1822,Z1822⟩,⟨(R u60 Z2639 60),Z6256,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨(R u93 Z1286 93),Z4931,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5499,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R Z2835 u127 127),Z6564,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4254,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R (R Z5656 u96 96) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6940 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R (R (R Z7446 u16 16) u44 44) u80 80),Z141⟩,⟨Z962,Z4584,Z962,Z962⟩,⟨(R u29 Z1564 29),Z5245,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z5871 u63 63) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3716,(R Z7751 u44 44),Z300⟩,⟨(R u88 Z1125 88),Z4800,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u104 Z1857 104),Z5380,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2705,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R Z509 u106 106),Z4050,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1330,Z4979,Z1330,Z1330⟩,⟨Z2083,Z5542,Z2083,Z2083⟩,⟨(R u104 (R u88 Z2882 88) 104),Z6692,(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩,⟨⟨(R Z617 u80 80),Z4322,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5116 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2319 109),(R (R Z5710 u96 96) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R (R Z7073 u16 16) u80 80),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3316 u96 96) u124 124),(R Z7273 u44 44),(R u65 Z31 65)⟩,⟨Z722,Z4406,Z722,Z722⟩,⟨(R u29 Z1471 29),Z5155,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z5746 u63 63) u96 96) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z190,Z3536,(R (R Z7476 u16 16) u80 80),Z190⟩,⟨Z1005,(R (R Z4690 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5283,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6024,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3801,(R (R Z7832 u44 44) u64 64),(R u103 Z345 103)⟩,⟨(R u88 Z1182 88),(R (R Z4852 u96 96) u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1945 u40 40),Z5441,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2762,Z6350,Z2762,Z2762⟩⟩,⟨⟨Z542,Z4142,Z542,Z542⟩,⟨Z1358,Z5024,Z1358,Z1358⟩,⟨Z2218,(R (R Z5597 u63 63) u127 127),Z2218,Z2218⟩,⟨Z2956,(R (R Z6790 u16 16) u80 80),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R (R Z7400 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z5196,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z5797 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z256,Z3618,(R Z7530 u64 64),Z256⟩,⟨(R u88 Z1033 88),Z4735,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1787 u39 39),(R Z5316 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6142 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3854,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R u88 Z1248 88) u96 96),Z4896,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5474 u106 106),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2786,Z6496,Z2786,Z2786⟩⟩,⟨⟨Z562,Z4194,Z562,Z562⟩,⟨Z1393,Z5071,Z1393,Z1393⟩,⟨Z2240,(R (R Z5624 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u60 Z3002 60),(R Z6873 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,(R (R Z7421 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z930,(R Z4538 u96 96),Z930,Z930⟩,⟨(R u29 Z1509 29),Z5226,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z5845 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3654,(R Z7715 u44 44),Z287⟩,⟨Z1095,Z4770,Z1095,Z1095⟩,⟨(R (R Z1844 u40 40) u44 44),Z5359,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u60 Z2648 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z480,Z3959,Z480,Z480⟩,⟨Z1304,Z4946,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5508 u63 63) u127 127),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6600 u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z599,Z4266,Z599,Z599⟩,⟨Z1416,Z5096,Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z5667,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3067 60),(R (R Z6944 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z159,Z3493,(R (R (R Z7452 u16 16) u64 64) u80 80),Z159⟩,⟨Z980,(R Z4594 u106 106),Z980,Z980⟩,⟨(R u93 Z1591 93),Z5253,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z5968,Z2522,Z2522⟩⟩,⟨⟨Z306,Z3756,(R Z7762 u64 64),Z306⟩,⟨(R u88 Z1134 88),Z4811,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u104 Z1861 104),(R (R Z5389 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2731,(R (R Z6330 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z515,Z4074,Z515,Z515⟩,⟨Z1337,Z4986,Z1337,Z1337⟩,⟨(R u109 Z2121 109),(R Z5552 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 (R u88 Z2886 88) 104),(R (R Z6716 u16 16) u80 80),(R u104 (R u88 Z2886 88) 104),(R u104 (R u88 Z2886 88) 104)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4346,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1432 60),Z5125,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z5716 u63 63) u96 96) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u64 64),(R (R Z7079 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3205,(R (R Z7157 u44 44) u64 64),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z4363,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1447,(R (R Z5137 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R (R (R Z5724 u63 63) u96 96) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z165,Z3501,(R (R Z7458 u16 16) u80 80),Z165⟩,⟨Z986,(R (R Z4618 u63 63) u127 127),Z986,Z986⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5262 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z5988,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3762,(R Z7779 u44 44),(R Z326 u39 39)⟩,⟨Z1160,Z4829,Z1160,Z1160⟩,⟨(R u45 Z1879 45),(R (R Z5414 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2746,(R (R Z6336 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,⟨Z1347,(R (R Z5001 u63 63) u127 127),Z1347,Z1347⟩,⟨(R Z2157 u44 44),(R Z5567 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2921 113),Z6766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),(R Z4426 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2381 u106 106),Z5759,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R (R Z7481 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1017,(R (R Z4708 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1735,(R Z5296 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z6043 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3820,(R Z7852 u64 64),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1193,(R Z4861 u106 106),Z1193,Z1193⟩,⟨(R u104 Z1951 104),Z5448,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2774,Z6392,Z2774,Z2774⟩⟩,⟨⟨Z547,(R Z4162 u106 106),Z547,Z547⟩,⟨Z1369,(R (R Z5046 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2224,(R Z5604 u96 96),Z2224,Z2224⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,(R (R Z7407 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z883,(R (R Z4510 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z5806 u63 63) u127 127),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z264,Z3635,(R Z7581 u44 44),Z264⟩,⟨(R u29 Z1044 29),(R Z4744 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5328,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6192,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u88 Z1253 88) u96 96),(R Z4910 u96 96),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5488 u106 106),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2810 u39 39),(R Z6532 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z568,Z4218,Z568,Z568⟩,⟨Z1402,(R Z5077 u96 96),Z1402,Z1402⟩,⟨Z2286,Z5645,Z2286,Z2286⟩,⟨(R Z3025 u63 63),(R (R Z6886 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R (R Z7438 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z936,(R (R (R Z4552 u63 63) u96 96) u127 127),Z936,Z936⟩,⟨(R u93 Z1534 93),Z5233,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3675,(R Z7729 u64 64),Z293⟩,⟨(R Z1116 u24 24),Z4779,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 Z1849 104),(R Z5368 u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2675 u124 124),(R (R Z6306 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,⟨Z1318,Z4960,Z1318,Z1318⟩,⟨(R u104 Z2068 104),(R (R Z5531 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2874 104),(R Z6648 u44 44),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z607,Z4278,Z607,Z607⟩,⟨Z1421,(R Z5104 u96 96),Z1421,Z1421⟩,⟨(R u45 Z2312 45),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7020 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u65 Z23 65)⟩,⟨Z696,(R (R Z4368 u63 63) u127 127),Z696,Z696⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5143 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z5736 u96 96) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z176,Z3512,(R (R (R Z7469 u16 16) u44 44) u80 80),Z176⟩,⟨Z992,(R Z4656 u106 106),Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5267 u63 63) u96 96) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z5996,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z334,Z3767,(R Z7795 u64 64),Z334⟩,⟨(R Z1172 u24 24),(R (R Z4837 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z5426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z6342 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z533,(R (R Z4119 u63 63) u127 127),Z533,Z533⟩,⟨Z1351,(R Z5007 u96 96),Z1351,Z1351⟩,⟨(R Z2162 u44 44),(R (R Z5576 u63 63) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R (R Z7305 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z4450,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨(R u88 Z1022 88),(R (R Z4720 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1759 u106 106),(R (R Z5302 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2587 49),(R Z6076 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3827,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1231 88),Z4871,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u104 Z1963 104),(R Z5455 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2779,Z6412,Z2779,Z2779⟩⟩,⟨⟨Z555,Z4171,Z555,Z555⟩,⟨Z1380,(R (R Z5053 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2231,Z5612,Z2231,Z2231⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6838 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3403,(R (R Z7412 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z906,(R Z4518 u96 96),Z906,Z906⟩,⟨(R u29 Z1502 29),(R Z5215 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u104 Z2472 104),(R (R Z5813 u63 63) u127 127),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z275,Z3642,(R Z7612 u44 44),Z275⟩,⟨Z1065,(R Z4757 u96 96),Z1065,Z1065⟩,⟨Z1815,(R Z5341 u96 96),Z1815,Z1815⟩,⟨Z2628,Z6224,Z2628,Z2628⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R u29 Z1261 29),(R (R Z4920 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2029 103),Z5495,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),(R Z6544 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4250 u63 63) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1409,Z5086,Z1409,Z1409⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5652 u63 63) u127 127),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6935 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R (R Z7442 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z958,Z4574,Z958,Z958⟩,⟨(R u29 Z1554 29),(R Z5240 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z5864,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z297,Z3710,(R Z7740 u64 64),Z297⟩,⟨(R Z1121 u24 24),(R Z4788 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1853,(R Z5375 u106 106),Z1853,Z1853⟩,⟨(R Z2679 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z506,(R (R Z4046 u63 63) u127 127),Z506,Z506⟩,⟨Z1327,Z4974,Z1327,Z1327⟩,⟨(R u104 Z2074 104),(R Z5537 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u88 Z2879 88),(R Z6670 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4310 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5110,Z1425,Z1425⟩,⟨(R u109 Z2316 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7068 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z7199 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),Z4386,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5148,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z5742 u63 63) u96 96) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3531,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z187⟩,⟨Z999,(R (R (R Z4670 u63 63) u106 106) u127 127),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5278 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6012,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R (R Z7826 u44 44) u64 64),(R u103 Z342 103)⟩,⟨(R u88 Z1179 88),(R (R Z4848 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1930,Z5434,Z1930,Z1930⟩,⟨Z2758,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2758,Z2758⟩⟩,⟨⟨Z537,Z4130,Z537,Z537⟩,⟨Z1355,(R (R Z5020 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2210 u44 44),(R Z5587 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2949 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R (R Z7382 u44 44) u64 64),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4466 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5785 u63 63) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z250,Z3615,(R Z7494 u44 44),Z250⟩,⟨(R u88 Z1027 88),(R (R Z4732 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1763 u106 106),(R (R Z5309 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),Z6120,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3832,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1239 88),(R Z4887 u106 106),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5462 u96 96),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2783,Z6440,Z2783,Z2783⟩⟩,⟨⟨Z559,(R (R Z4187 u63 63) u127 127),Z559,Z559⟩,⟨Z1390,(R Z5062 u96 96),Z1390,Z1390⟩,⟨Z2237,Z5620,Z2237,Z2237⟩,⟨(R Z2997 u106 106),(R Z6855 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3422,(R (R Z7418 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z923,(R Z4534 u96 96),Z923,Z923⟩,⟨(R u29 Z1506 29),(R (R Z5221 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z5841 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3649,(R Z7696 u64 64),Z283⟩,⟨(R u93 Z1082 93),Z4766,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,(R (R Z5351 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u60 Z2645 60),Z6260,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨(R u93 Z1287 93),Z4932,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5501,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2840,(R Z6568 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z593,Z4257,Z593,Z593⟩,⟨Z1413,(R Z5091 u96 96),Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R Z5658 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),(R (R Z6941 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z146,Z3488,(R (R Z7447 u16 16) u80 80),Z146⟩,⟨Z967,(R (R Z4586 u63 63) u127 127),Z967,Z967⟩,⟨(R u29 Z1565 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z5956,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z302,Z3719,(R (R Z7753 u44 44) u64 64),Z302⟩,⟨Z1131,Z4801,Z1131,Z1131⟩,⟨Z1858,(R (R Z5381 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u113 Z2708 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4058,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1333,(R Z4980 u96 96),Z1333,Z1333⟩,⟨(R u45 Z2084 45),Z5546,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u104 Z2883 104),Z6704,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4326 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1429 60),Z5117,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),(R Z5711 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7075 u16 16) u44 44) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7275 u44 44),(R u65 Z34 65)⟩,⟨Z724,(R (R Z4418 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1472 29),(R (R Z5156 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),(R Z5748 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z191,Z3564,(R (R Z7477 u16 16) u80 80),Z191⟩,⟨Z1009,(R (R Z4691 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1712,(R (R Z5284 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R Z6026 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3810,(R Z7836 u64 64),(R u103 Z346 103)⟩,⟨(R u88 Z1183 88),(R Z4854 u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1946 u40 40),(R (R Z5442 u63 63) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2764,Z6352,Z2764,Z2764⟩⟩,⟨⟨Z543,(R Z4146 u96 96),Z543,Z543⟩,⟨Z1359,(R (R Z5028 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2219,(R Z5598 u96 96),Z2219,Z2219⟩,⟨(R u60 Z2958 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R (R Z7402 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4478,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5197 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z5800 u106 106),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z259,Z3619,(R Z7546 u44 44),Z259⟩,⟨(R u88 Z1034 88),Z4736,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1788 u39 39),Z5317,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6160,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3855,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z4897 u63 63) u127 127),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5475,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨Z563,Z4198,Z563,Z563⟩,⟨Z1394,(R (R Z5072 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2241,(R Z5633 u106 106),Z2241,Z2241⟩,⟨(R u60 Z3003 60),(R Z6877 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z931,(R Z4546 u96 96),Z931,Z931⟩,⟨(R u29 Z1510 29),(R Z5228 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3656,(R Z7716 u44 44),Z288⟩,⟨Z1101,Z4771,Z1101,Z1101⟩,⟨(R u104 Z1845 104),(R (R Z5362 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2651,(R (R Z6296 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z483,Z3989,Z483,Z483⟩,⟨Z1307,Z4947,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5516,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z6630 u44 44),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z600,(R Z4270 u96 96),Z600,Z600⟩,⟨(R u60 Z1417 60),Z5097,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R (R Z5671 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3495,(R (R (R Z7454 u16 16) u44 44) u80 80),Z160⟩,⟨Z982,(R Z4596 u106 106),Z982,Z982⟩,⟨(R u93 Z1593 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z308,Z3758,(R Z7765 u64 64),Z308⟩,⟨(R u88 Z1135 88),(R (R Z4812 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u104 Z1862 104),(R Z5401 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2734,(R (R Z6332 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z516,(R Z4078 u96 96),Z516,Z516⟩,⟨Z1342,Z4989,Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z5553,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R Z6724 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4350,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1433 60),(R (R Z5126 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2324 109),(R (R Z5718 u96 96) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R (R Z7080 u16 16) u80 80),Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3206,(R (R Z7189 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),(R (R Z4365 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1453,(R Z5138 u96 96),Z1453,Z1453⟩,⟨(R u45 Z2331 45),(R (R Z5732 u96 96) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z166,Z3503,(R (R Z7459 u16 16) u80 80),Z166⟩,⟨Z988,(R (R Z4619 u63 63) u127 127),Z988,Z988⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5263 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z5990,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3763,(R (R Z7781 u44 44) u64 64),Z328⟩,⟨Z1161,(R Z4831 u106 106),Z1161,Z1161⟩,⟨(R u45 Z1880 45),(R (R Z5417 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2748,(R (R Z6338 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,⟨Z1348,(R Z5002 u96 96),Z1348,Z1348⟩,⟨(R Z2158 u44 44),(R Z5568 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2927 113),Z6770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,(R (R Z7301 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z767,Z4434,Z767,Z767⟩,⟨(R u29 Z1477 29),(R Z5173 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,(R (R Z5760 u63 63) u127 127),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨Z1018,Z4714,Z1018,Z1018⟩,⟨Z1736,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3823,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1200,Z4863,Z1200,Z1200⟩,⟨(R u104 Z1954 104),Z5449,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2775,(R Z6398 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z548,(R Z4164 u106 106),Z548,Z548⟩,⟨Z1374,Z5047,Z1374,Z1374⟩,⟨Z2225,(R Z5606 u96 96),Z2225,Z2225⟩,⟨Z2971,(R Z6811 u44 44),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,(R (R Z7408 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z894,(R (R Z4511 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5807,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z265,Z3637,(R Z7587 u64 64),Z265⟩,⟨(R u29 Z1050 29),(R (R Z4750 u63 63) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1800,Z5335,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R Z6206 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z4911,Z1254,Z1254⟩,⟨(R u103 Z2016 103),(R Z5489 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6534,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z573,(R Z4226 u106 106),Z573,Z573⟩,⟨Z1406,Z5079,Z1406,Z1406⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5646 u63 63) u127 127),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3041,(R (R Z6902 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R (R Z7439 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z941,Z4554,Z941,Z941⟩,⟨(R u93 Z1535 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z5858,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z294,Z3677,(R Z7731 u64 64),Z294⟩,⟨(R Z1117 u24 24),Z4782,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1850 104),(R Z5369 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2676 u124 124),(R (R Z6307 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,⟨Z1321,Z4961,Z1321,Z1321⟩,⟨(R u104 Z2069 104),(R Z5532 u96 96),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u88 Z2875 88),(R (R Z6652 u44 44) u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z611,Z4294,Z611,Z611⟩,⟨(R u60 Z1422 60),Z5106,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2313 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7038 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3304,(R (R Z7196 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z714,Z4370,Z714,Z714⟩,⟨(R Z1463 u124 124),(R Z5144 u96 96),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2335 45),(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z181,Z3525,(R (R (R Z7470 u16 16) u44 44) u80 80),Z181⟩,⟨Z993,(R Z4666 u106 106),Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6002 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3773,(R Z7820 u44 44),(R u103 Z335 103)⟩,⟨(R u88 Z1175 88),(R Z4838 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5429,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2755,(R (R Z6343 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z534,(R (R Z4120 u63 63) u127 127),Z534,Z534⟩,⟨Z1352,(R (R (R Z5011 u63 63) u96 96) u127 127),Z1352,Z1352⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z4452,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z244,Z3596,(R (R Z7486 u16 16) u80 80),Z244⟩,⟨Z1023,(R (R Z4729 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z1760 u106 106),Z5305,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2588 49),Z6080,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3829,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1233 88),Z4874,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u104 Z1966 104),(R (R Z5457 u96 96) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2780,Z6416,Z2780,Z2780⟩⟩,⟨⟨Z556,Z4174,Z556,Z556⟩,⟨Z1382,(R (R Z5056 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2232,Z5615,Z2232,Z2232⟩,⟨(R Z2994 u124 124),(R Z6841 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,(R (R Z7414 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z907,(R (R Z4526 u96 96) u106 106),Z907,Z907⟩,⟨(R u29 Z1503 29),Z5216,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u104 Z2475 104),(R (R Z5816 u63 63) u127 127),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z276,Z3644,(R Z7622 u64 64),Z276⟩,⟨(R u93 Z1070 93),Z4758,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R u60 Z2633 60),(R Z6232 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨(R u29 Z1273 29),Z4922,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5497,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2829 103),Z6548,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4251 u63 63) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1410,(R (R Z5087 u63 63) u127 127),Z1410,Z1410⟩,⟨(R Z2293 u124 124),(R Z5653 u96 96),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6937 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z959,Z4576,Z959,Z959⟩,⟨(R u29 Z1555 29),Z5242,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R Z5865 u63 63) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3713,(R Z7748 u44 44),Z298⟩,⟨(R u88 Z1122 88),Z4794,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u104 Z1855 104),Z5377,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2680 u124 124),(R (R Z6314 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4047 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1328,Z4977,Z1328,Z1328⟩,⟨(R u104 Z2075 104),(R Z5540 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2880 104),(R Z6672 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z615,Z4314,Z615,Z615⟩,⟨(R u60 Z1426 60),Z5113,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3314 u96 96) u127 127),(R (R Z7200 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4394 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5150 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),(R Z5743 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z188,Z3533,(R (R Z7474 u16 16) u80 80),Z188⟩,⟨Z1003,(R (R (R Z4671 u63 63) u106 106) u127 127),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5279,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6016,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z3794,(R Z7830 u44 44),Z343⟩,⟨(R u88 Z1180 88),(R Z4849 u96 96),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1934,Z5438,Z1934,Z1934⟩,⟨Z2759,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z539,Z4134,Z539,Z539⟩,⟨Z1356,(R Z5022 u106 106),Z1356,Z1356⟩,⟨(R Z2212 u44 44),Z5588,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2950 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R Z7396 u64 64),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4467 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z251,Z3616,(R Z7500 u64 64),Z251⟩,⟨(R u88 Z1028 88),Z4733,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1765,(R (R Z5312 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2600,Z6132,Z2600,Z2600⟩⟩,⟨⟨(R u104 Z392 104),Z3841,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u88 Z1240 88),(R (R (R Z4888 u63 63) u106 106) u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R (R Z5463 u63 63) u96 96) u127 127),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2784,(R Z6446 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z560,(R (R Z4188 u63 63) u127 127),Z560,Z560⟩,⟨Z1391,(R Z5066 u106 106),Z1391,Z1391⟩,⟨Z2238,Z5621,Z2238,Z2238⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6863 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3424,(R (R Z7419 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z926,(R Z4535 u96 96),Z926,Z926⟩,⟨(R u29 Z1507 29),Z5223,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z284,Z3651,(R Z7704 u64 64),Z284⟩,⟨(R u93 Z1083 93),(R (R Z4767 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z5352 u96 96),Z1834,Z1834⟩,⟨(R u60 Z2646 60),(R Z6266 u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z477,Z3879,Z477,Z477⟩,⟨(R u93 Z1292 93),(R (R Z4936 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5502 u63 63) u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2841,(R Z6576 u44 44),Z2841,Z2841⟩⟩,⟨⟨Z594,Z4258,Z594,Z594⟩,⟨Z1414,Z5093,Z1414,Z1414⟩,⟨(R u45 Z2299 45),(R Z5661 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),(R (R Z6942 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z152,Z3489,(R (R Z7450 u16 16) u80 80),Z152⟩,⟨Z970,(R (R Z4587 u63 63) u127 127),Z970,Z970⟩,⟨(R u29 Z1567 29),(R Z5247 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z5960,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z303,Z3733,Z7756,Z303⟩,⟨(R u88 Z1132 88),(R Z4802 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1859,Z5384,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4062,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1335,Z4981,Z1335,Z1335⟩,⟨(R u45 Z2089 45),Z5547,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2884 88),(R Z6708 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4334,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1430,Z5118,Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R Z5713 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u64 64),(R (R Z7077 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3318,(R (R Z7277 u44 44) u64 64),Z35⟩,⟨(R Z745 u16 16),(R (R Z4419 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5158 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z5749 u63 63) u96 96) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z192,Z3566,(R (R (R Z7478 u16 16) u64 64) u80 80),Z192⟩,⟨(R Z1014 u24 24),(R (R Z4692 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1723,(R Z5292 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R Z6028 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,Z3811,(R Z7841 u64 64),Z347⟩,⟨(R u88 Z1184 88),(R Z4855 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1947 u40 40),(R Z5443 u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2769,Z6358,Z2769,Z2769⟩⟩,⟨⟨Z544,Z4150,Z544,Z544⟩,⟨Z1360,(R Z5037 u106 106),Z1360,Z1360⟩,⟨Z2220,(R Z5599 u96 96),Z2220,Z2220⟩,⟨(R u60 Z2959 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4486 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5203,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z5801 u63 63) u106 106) u127 127),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨Z261,Z3620,(R (R Z7551 u44 44) u64 64),Z261⟩,⟨Z1035,Z4738,Z1035,Z1035⟩,⟨Z1789,Z5322,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z3859,Z429,Z429⟩,⟨(R u88 Z1250 88),(R (R Z4900 u63 63) u127 127),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5476,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2791,(R Z6506 u44 44),Z2791,Z2791⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨Z1395,Z5073,Z1395,Z1395⟩,⟨Z2273,(R Z5636 u106 106),Z2273,Z2273⟩,⟨(R u60 Z3008 60),(R Z6880 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R (R Z7434 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z932,(R (R (R Z4549 u63 63) u96 96) u127 127),Z932,Z932⟩,⟨(R u93 Z1531 93),Z5229,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3668,(R (R Z7717 u44 44) u64 64),Z290⟩,⟨Z1102,Z4772,Z1102,Z1102⟩,⟨Z1846,(R Z5363 u96 96),Z1846,Z1846⟩,⟨Z2667,(R (R Z6298 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,⟨Z1309,(R (R Z4951 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5520 u63 63) u127 127),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z6636 u44 44),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z601,Z4274,Z601,Z601⟩,⟨Z1418,Z5100,Z1418,Z1418⟩,⟨(R u45 Z2304 45),(R Z5673 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6952 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3496,(R (R Z7455 u16 16) u80 80),Z162⟩,⟨Z983,Z4602,Z983,Z983⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5258 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2524 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z314,Z3759,(R Z7767 u64 64),Z314⟩,⟨(R u88 Z1137 88),Z4821,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u104 Z1863 104),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2737,(R (R Z6333 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z518,Z4086,Z518,Z518⟩,⟨Z1343,(R (R Z4990 u63 63) u127 127),Z1343,Z1343⟩,⟨(R Z2133 u106 106),Z5554,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2895 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4352,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1434,(R Z5127 u96 96),Z1434,Z1434⟩,⟨(R u109 Z2325 109),(R Z5719 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3198,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3198,Z3198⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33027 ok33027)
