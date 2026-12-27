import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s10530 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1876131) (lf 786462) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 136905641320629) (lf 140753058463752) (lf 100617059377319)) (node (lf 1007677) (lf 17249059064) (lf 1007677) (lf 1007677)) (node (lf 129756131049668) (lf 3383707) (lf 129756131049668) (lf 129756131049668))) (node (node (lf 5167751181) (lf 7986864231) (lf 9297978762848117375020) (lf 5167751181)) (node (lf 59926403964941) (lf 69827109511223) (lf 59926403964941) (lf 59926403964941)) (node (lf 8389107765) (lf 3490077) (lf 8389107765) (lf 8389107765)) (node (lf 1098999269653364884) (lf 139646432968739) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 30238650327059) (lf 9224444023324234301610) (lf 12080119860) (lf 30238650327059)) (node (lf 1482805) (lf 9372063017957968363734) (lf 1482805) (lf 1482805)) (node (lf 12819292335) (lf 3473729) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 1134999473395925022) (lf 1810635) (lf 1810635))) (node (node (lf 352291) (lf 7986913395) (lf 16912449600) (lf 352291)) (node (lf 1107989974220161190) (lf 9445872513900345131228) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 125908377247941) (lf 3514795) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 1116992771199516702) (lf 6510338135) (lf 6510338135)))) (node (node (node (lf 11074183301) (lf 1990819) (lf 16912449566) (lf 11074183301)) (node (lf 22542605918217) (lf 139104933028069) (lf 135250937036836) (lf 22542605918217)) (node (lf 1564861) (lf 3293443) (lf 1564861) (lf 1564861)) (node (lf 6510223437) (lf 3539327) (lf 6510223437) (lf 6510223437))) (node (node (lf 1220629) (lf 16577847527) (lf 11543511084) (lf 1220629)) (node (lf 61026049777679) (lf 140204444672243) (lf 61026049777679) (lf 61026049777679)) (node (lf 12685058221) (lf 3440927) (lf 12685058221) (lf 12685058221)) (node (lf 65426781003799) (lf 786467) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 10256777044238822162438) (lf 139104127639757) (lf 12214337590) (lf 10256777044238822162438)) (node (lf 846776247694688404) (lf 1153058410315284712) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1441187619047702584) (lf 3342661) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 954857684640038942) (lf 6510321749) (lf 6510321749))) (node (node (lf 1400995) (lf 16577880243) (lf 14227865684) (lf 1400995)) (node (lf 9076653868811560468630) (lf 9335178535360133824700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912925767) (lf 3342691) (lf 6912925767) (lf 6912925767)) (node (lf 8523604055) (lf 136347495432222) (lf 8523604055) (lf 8523604055)))) (node (node (node (lf 13356032135) (lf 15906709733) (lf 9297933724652820332584) (lf 13356032135)) (node (lf 57728185999369) (lf 136905641205941) (lf 1153049059096592422) (lf 57728185999369)) (node (lf 1466539) (lf 3514795) (lf 1466539) (lf 1466539)) (node (lf 14430150867) (lf 1597470) (lf 14430150867) (lf 14430150867))) (node (node (lf 5704687637) (lf 1908841) (lf 95663954591790) (lf 5704687637)) (node (lf 1433769) (lf 140204444672215) (lf 1433769) (lf 1433769)) (node (lf 4362592303) (lf 3391797) (lf 4362592303) (lf 4362592303)) (node (lf 1108007568553951430) (lf 16912769148) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 14429905047) (lf 139104127393965) (lf 13422362688) (lf 14429905047)) (node (lf 9002857884217955877012) (lf 1024123) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 175926223011896) (lf 3424599) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369941) (lf 1135001672419213342) (lf 8389369941) (lf 8389369941))) (node (node (lf 29140078338053) (lf 68727329415221) (lf 16643981408) (lf 29140078338053)) (node (lf 35737953558569) (lf 141304358953199) (lf 35737953558569) (lf 35737953558569)) (node (lf 12101532530700077023300) (lf 3449251) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8523603999) (lf 963882476215304222) (lf 8523603999) (lf 8523603999)))) (node (node (node (lf 3020005387) (lf 15906676933) (lf 92365419708456) (lf 3020005387)) (node (lf 3020251147) (lf 139104664330421) (lf 3020251147) (lf 3020251147)) (node (lf 532541) (lf 3277079) (lf 532541) (lf 532541)) (node (lf 64327135158293) (lf 12080930868) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 14295408773) (lf 136904835899593) (lf 1116988373153349678) (lf 14295408773)) (node (lf 12282405043) (lf 140204310421687) (lf 12282405043) (lf 12282405043)) (node (lf 8523341879) (lf 3391803) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 918826688060915742) (lf 778333) (lf 778333))) (node (node (lf 156136825651212) (lf 69826438291503) (lf 14362001472) (lf 156136825651212)) (node (lf 93696104730989123407855638) (lf 2056435) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1614019) (lf 3408225) (lf 1614019) (lf 1614019)) (node (lf 1024093) (lf 12080021534) (lf 1024093) (lf 1024093))) (node (node (lf 8412526040113757855906) (lf 68727329300533) (lf 2097307) (lf 8412526040113757855906)) (node (lf 66524816023605) (lf 9445881521099733975230) (lf 66524816023605) (lf 66524816023605)) (node (lf 13758980235) (lf 3416479) (lf 13758980235) (lf 13758980235)) (node (lf 1585320401457348688) (lf 14227767326) (lf 1585320401457348688) (lf 1585320401457348688))))) (node (node (node (node (lf 7158066364012550996100) (lf 1925351) (lf 136347495694366) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 139104664576213) (lf 90170020102166) (lf 100617059360903)) (node (lf 516139) (lf 17249042680) (lf 516139) (lf 516139)) (node (lf 1062970472097464516) (lf 3408255) (lf 1062970472097464516) (lf 1062970472097464516))) (node (node (lf 2080497671) (lf 16040927463) (lf 11543248940) (lf 2080497671)) (node (lf 1062952877763674276) (lf 66528440148023) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 499757) (lf 3522845) (lf 499757) (lf 499757)) (node (lf 1098995421161226388) (lf 13423108168) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 30238650327047) (lf 1941613) (lf 12080382004) (lf 30238650327047)) (node (lf 64325255864341) (lf 9150697582724241866934) (lf 64325255864341) (lf 64325255864341)) (node (lf 17114325175) (lf 3506497) (lf 17114325175) (lf 17114325175)) (node (lf 1827027) (lf 1144006672784883742) (lf 1827027) (lf 1827027))) (node (node (lf 417827) (lf 7986896979) (lf 17046683712) (lf 417827)) (node (lf 1107989974220161174) (lf 9445872513900345131196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 117111747289221) (lf 3539297) (lf 117111747289221) (lf 117111747289221)) (node (lf 794719) (lf 1144014369366392862) (lf 794719) (lf 794719)))) (node (node (node (lf 13221798021) (lf 8929278100447367282850) (lf 17046683678) (lf 13221798021)) (node (lf 31338833174537) (lf 139104933028053) (lf 17181212708) (lf 31338833174537)) (node (lf 1548467) (lf 3326211) (lf 1548467) (lf 1548467)) (node (lf 6510223433) (lf 286750) (lf 6510223433) (lf 6510223433))) (node (node (lf 3556941843) (lf 16040911047) (lf 138550008840236) (lf 3556941843)) (node (lf 16040452263) (lf 136905775538391) (lf 16040452263) (lf 16040452263)) (node (lf 16980091061) (lf 3490079) (lf 16980091061) (lf 16980091061)) (node (lf 65426780905495) (lf 1335392) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 12282159251) (lf 139104127639725) (lf 1116992771199598646) (lf 12282159251)) (node (lf 1098981675319574692) (lf 140754200477940) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1441187619047702584) (lf 3457353) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 963864884028997662) (lf 6510321741) (lf 6510321741))) (node (node (lf 1466531) (lf 9224480056519836713138) (lf 1144030862041153620) (lf 1466531)) (node (lf 35737953558581) (lf 2089087) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839052807) (lf 3285391) (lf 5839052807) (lf 5839052807)) (node (lf 6376054815) (lf 13422362654) (lf 6376054815) (lf 6376054815)))) (node (node (node (lf 1188989884648439812) (lf 16443580645) (lf 783718700582027304) (lf 1188989884648439812)) (node (lf 10920724715757726105608) (lf 136905641074869) (lf 140753058463800) (lf 10920724715757726105608)) (node (lf 9224227824150015983770) (lf 3547567) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16309199059) (lf 810742494416699427) (lf 16309199059) (lf 16309199059))) (node (node (lf 10182981059645083369476) (lf 57731139051561) (lf 11677466670) (lf 10182981059645083369476)) (node (lf 1417385) (lf 140204444672183) (lf 1417385) (lf 1417385)) (node (lf 4362592287) (lf 3424565) (lf 4362592287) (lf 4362592287)) (node (lf 1108007568553951382) (lf 774711497837576222) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 1228948) (lf 1067481769849749676) (lf 13690830912) (lf 1228948)) (node (lf 1098981675319459988) (lf 1040507) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 565315) (lf 3391835) (lf 565315) (lf 565315)) (node (lf 761941) (lf 95663954444318) (lf 761941) (lf 761941))) (node (node (lf 55528894341157) (lf 68727597867093) (lf 16912449632) (lf 55528894341157)) (node (lf 66524816023607) (lf 141304358953183) (lf 66524816023607) (lf 66524816023607)) (node (lf 13490503876) (lf 3187075) (lf 13490503876) (lf 13490503876)) (node (lf 17114587351) (lf 13690830878) (lf 17114587351) (lf 17114587351)))) (node (node (node (lf 5167489035) (lf 15906676901) (lf 11274813480) (lf 5167489035)) (node (lf 7181017131) (lf 134705544077493) (lf 7181017131) (lf 7181017131)) (node (lf 8389140541) (lf 3375389) (lf 8389140541) (lf 8389140541)) (node (lf 64327135043605) (lf 524323) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 14295670933) (lf 1117020816129425576) (lf 1144009971320225838) (lf 14295670933)) (node (lf 16308936883) (lf 140204310323415) (lf 16308936883) (lf 16308936883)) (node (lf 4228243487) (lf 3350935) (lf 4228243487) (lf 4228243487)) (node (lf 12765696389844770111562) (lf 92365419511838) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1288081172555022350) (lf 8523735087) (lf 1117010363385823296) (lf 1288081172555022350)) (node (lf 135801968418983) (lf 2056427) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630403) (lf 3440993) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 100059853537310) (lf 14832804045) (lf 14832804045))) (node (node (lf 8412490009117514285188) (lf 68727329169461) (lf 140748628738056) (lf 8412490009117514285188)) (node (lf 66524279119913) (lf 9445881521099197104318) (lf 66524279119913) (lf 66524279119913)) (node (lf 1679437) (lf 3506557) (lf 1679437) (lf 1679437)) (node (lf 193520556818512) (lf 14362001438) (lf 193520556818512) (lf 193520556818512))))) (node (node (node (node (lf 1409392645) (lf 1892515) (lf 139646433230878) (lf 1409392645)) (node (lf 127005875364007) (lf 139104664576181) (lf 140748494667812) (lf 127005875364007)) (node (lf 1007679) (lf 3162371) (lf 1007679) (lf 1007679)) (node (lf 129757137707204) (lf 3441023) (lf 129757137707204) (lf 129757137707204))) (node (node (lf 3154370575) (lf 16577798375) (lf 1116987273641459756) (lf 3154370575)) (node (lf 1433647) (lf 69826975260727) (lf 1433647) (lf 1433647)) (node (lf 8389107757) (lf 3359007) (lf 8389107757) (lf 8389107757)) (node (lf 9003002017000365523092) (lf 13691543628) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 47830836371463) (lf 68726792478765) (lf 1144013269855109172) (lf 47830836371463)) (node (lf 93089501971846011145191444) (lf 1693419988130267192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 17114325167) (lf 3522881) (lf 17114325167) (lf 17114325167)) (node (lf 1728715) (lf 819749693805658142) (lf 1728715) (lf 1728715))) (node (node (lf 1351843) (lf 7986896947) (lf 13422559304) (lf 1351843)) (node (lf 1107986125593821334) (lf 9445872513900345000124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8412670170696942895236) (lf 3260771) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523620447) (lf 6442975262) (lf 8523620447) (lf 8523620447)))) (node (node (node (lf 107763146588293) (lf 7852630117) (lf 1135043453861691422) (lf 107763146588293)) (node (lf 57728185999399) (lf 139104933028021) (lf 140748628885542) (lf 57728185999399)) (node (lf 1548459) (lf 3416479) (lf 1548459) (lf 1548459)) (node (lf 5839167571) (lf 1335326) (lf 5839167571) (lf 5839167571))) (node (node (lf 5704425491) (lf 16577781927) (lf 9298276000423524368428) (lf 5704425491)) (node (lf 1071961176664260774) (lf 136905775538359) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980091053) (lf 3457321) (lf 16980091053) (lf 16980091053)) (node (lf 12617996332616565440534) (lf 786499) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 12282159239) (lf 139104127590605) (lf 12214599734) (lf 12282159239)) (node (lf 1098981675319574676) (lf 136905708437736) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 175926223028284) (lf 3277139) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389402717) (lf 11543085086) (lf 8389402717) (lf 8389402717))) (node (node (lf 29140078370853) (lf 2007157) (lf 14362083414) (lf 29140078370853)) (node (lf 31339772813353) (lf 14093884496544902398014) (lf 31339772813353) (lf 31339772813353)) (node (lf 1035937878814244998) (lf 3482023) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1040479) (lf 1117002666804314142) (lf 1040479) (lf 1040479)))) (node (node (node (lf 1006739467) (lf 15638241445) (lf 810740298346299432) (lf 1006739467)) (node (lf 10920940896786378440740) (lf 139104664461525) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 4362575925) (lf 3178761) (lf 4362575925) (lf 4362575925)) (node (lf 16309215443) (lf 11544059948) (lf 16309215443) (lf 16309215443))) (node (node (lf 12147925139) (lf 66527500509225) (lf 954858784957300782) (lf 12147925139)) (node (lf 3691421747) (lf 136905775440087) (lf 3691421747) (lf 3691421747)) (node (lf 8523358271) (lf 3424567) (lf 8523358271) (lf 8523358271)) (node (lf 1108003719927611542) (lf 819747494782369822) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1269899) (lf 1957999) (lf 1117004865827602496) (lf 1269899)) (node (lf 65424767508503) (lf 2072827) (lf 65424767508503) (lf 65424767508503)) (node (lf 614467) (lf 3318163) (lf 614467) (lf 614467)) (node (lf 8389369933) (lf 11677319198) (lf 8389369933) (lf 8389369933))) (node (node (lf 99517145063557) (lf 68727597867061) (lf 17046683744) (lf 99517145063557)) (node (lf 66524279136297) (lf 141304358887647) (lf 66524279136297) (lf 66524279136297)) (node (lf 15570903236) (lf 3375485) (lf 15570903236) (lf 15570903236)) (node (lf 1585320401457348688) (lf 1117004865827602462) (lf 1585320401457348688) (lf 1585320401457348688)))) (node (node (node (lf 3020005381) (lf 16443547813) (lf 11275075624) (lf 3020005381)) (node (lf 11745452171) (lf 2023543) (lf 11745452171) (lf 11745452171)) (node (lf 4094074925) (lf 3391773) (lf 4094074925) (lf 4094074925)) (node (lf 1098999269653364932) (lf 1335360) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 117110136283269) (lf 7449976939) (lf 819754094670823476) (lf 117110136283269)) (node (lf 12282388627) (lf 140204310323383) (lf 12282388627) (lf 12282388627)) (node (lf 8523341871) (lf 3375425) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 11274616862) (lf 1827037) (lf 1827037))) (node (node (lf 1288081174635470870) (lf 140203773485231) (lf 786496) (lf 1288081174635470870)) (node (lf 135802505322663) (lf 14020088513050675216444) (lf 135802505322663) (lf 135802505322663)) (node (lf 97926681115943859833552900) (lf 3473761) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 100062001020958) (lf 16980353237) (lf 16980353237))) (node (node (lf 8412526040113556504708) (lf 139104933028083) (lf 17180327944) (lf 8412526040113556504708)) (node (lf 66524816023593) (lf 9408965512754617893054) (lf 66524816023593) (lf 66524816023593)) (node (lf 1062970472097464516) (lf 3539325) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 193520556802128) (lf 1117010363385823262) (lf 193520556802128) (lf 193520556802128))))) (node (node (node (node (lf 4630683653) (lf 1925283) (lf 16643981342) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 134706483601589) (lf 108862657576996) (lf 8486322021408760414342)) (node (lf 11585104751533025017898) (lf 3260675) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7449698319) (lf 3506559) (lf 7449698319) (lf 7449698319))) (node (node (lf 1543675923) (lf 15638257863) (lf 9298122878036193493036) (lf 1543675923)) (node (lf 61026049810447) (lf 69826975031351) (lf 61026049810447) (lf 61026049810447)) (node (lf 1024061) (lf 3408159) (lf 1024061) (lf 1024061)) (node (lf 1098999269653250196) (lf 14228414548) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 47832447049751) (lf 68726792233005) (lf 100062001102902) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 136905775554793) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1441187619047702584) (lf 3547567) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 918828887084204062) (lf 1728667) (lf 1728667))) (node (node (lf 1368227) (lf 16577896691) (lf 13690994764) (lf 1368227)) (node (lf 1107989974220062870) (lf 9445872513899808129212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5839069255) (lf 3309923) (lf 5839069255) (lf 5839069255)) (node (lf 6510338079) (lf 524318) (lf 6510338079) (lf 6510338079)))) (node (node (node (lf 1543626759) (lf 7852564549) (lf 1144052852273938462) (lf 1543626759)) (node (lf 57727112241161) (lf 136905641205973) (lf 17181229094) (lf 57727112241161)) (node (lf 1564851) (lf 3449251) (lf 1564851) (lf 1564851)) (node (lf 102158438002440724053245970) (lf 548894) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 3556941829) (lf 15503777959) (lf 810743596881182766) (lf 3556941829)) (node (lf 1433773) (lf 140204444672231) (lf 1433773) (lf 1433773)) (node (lf 4362592311) (lf 3277107) (lf 4362592311) (lf 4362592311)) (node (lf 12618104422856248672278) (lf 1597536) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 14429642887) (lf 139104127590573) (lf 138550679928886) (lf 14429642887)) (node (lf 1098977826827436180) (lf 140754200461544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 175926223028280) (lf 3359063) (lf 175926223028280) (lf 175926223028280)) (node (lf 794717) (lf 1116987273641295902) (lf 794717) (lf 794717))) (node (node (lf 55528894308389) (lf 68727329415253) (lf 138552827412566) (lf 55528894308389)) (node (lf 66524279136309) (lf 14093884496544365527102) (lf 66524279136309) (lf 66524279136309)) (node (lf 1035945575395639430) (lf 3424633) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 778271) (lf 954875276826345502) (lf 778271) (lf 778271)))) (node (node (node (lf 111062084173963) (lf 16443613413) (lf 819747497601056808) (lf 111062084173963)) (node (lf 127554691580068) (lf 139104664461493) (lf 127554691580068) (lf 127554691580068)) (node (lf 4362575917) (lf 3277077) (lf 4362575917) (lf 4362575917)) (node (lf 1744981) (lf 11678277678) (lf 1744981) (lf 1744981))) (node (node (lf 12147925125) (lf 136904835915945) (lf 11677728814) (lf 12147925125)) (node (lf 92487031301390908245950482) (lf 140204310421719) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 4228309023) (lf 3359035) (lf 4228309023) (lf 4228309023)) (node (lf 1108007568553853078) (lf 92363272028190) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 156136825651220) (lf 69826438324271) (lf 14227767360) (lf 156136825651220)) (node (lf 65424633258007) (lf 2089211) (lf 65424633258007) (lf 65424633258007)) (node (lf 680003) (lf 3375457) (lf 680003) (lf 680003)) (node (lf 761933) (lf 98962489376798) (lf 761933) (lf 761933))) (node (node (lf 125906229436549) (lf 66528305913909) (lf 138555109113976) (lf 125906229436549)) (node (lf 35737953542185) (lf 9445881521099734106302) (lf 35737953542185) (lf 35737953542185)) (node (lf 15772262603) (lf 3391869) (lf 15772262603) (lf 15772262603)) (node (lf 193520556818524) (lf 116554675683358) (lf 193520556818524) (lf 193520556818524)))) (node (node (node (lf 5167489029) (lf 15369543845) (lf 138549740404776) (lf 5167489029)) (node (lf 15772016811) (lf 69827109511255) (lf 15772016811) (lf 15772016811)) (node (lf 499765) (lf 3440925) (lf 499765) (lf 499765)) (node (lf 990909030104334484) (lf 1597504) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1237015) (lf 16040960235) (lf 98962489475124) (lf 1237015)) (node (lf 16308953267) (lf 140204310192311) (lf 16308953267) (lf 16308953267)) (node (lf 8523341855) (lf 3408193) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 1116985074618007582) (lf 1810643) (lf 1810643))) (node (node (lf 1288081174635470862) (lf 140203773452463) (lf 16643981376) (lf 1288081174635470862)) (node (lf 855784546461073558) (lf 14020088513050138345532) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 117111747322053) (lf 3490145) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 12214255646) (lf 16980353229) (lf 16980353229))) (node (node (lf 1368103) (lf 136905641320661) (lf 2097160) (lf 1368103)) (node (lf 516157) (lf 141304359002361) (lf 516157) (lf 516157)) (node (lf 120960038027460) (lf 3359103) (lf 120960038027460) (lf 120960038027460)) (node (lf 106994141370981130044981282) (lf 1135024762163740702) (lf 106994141370981130044981282) (lf 106994141370981130044981282))))))
set_option maxRecDepth 524288 in
private def p10530 : Prog := (q (q (ReplayFast.packedGroup 6 0x84e10a8213019d12c60c882c382be12c203bc077019d08b611682c285df0e2417744c78322076c0af819c81af04e40f882ed01ae01721a9c12b051a131a10ec1170299032e0f8813f06560c441a940c98192087406640098196086c00444db86220bb20f6c135029904f609e81ec85470acc071417d83b605f20d7c23906350636151818d03d606ba1c0c04d07010dbe14e803f09b50a06093849a8477065415582810175089611d836f044a0bda1b8c1eb027e07a4023837089e7046c16e44f1807e0172167c2930076033a0d1c1a3059d136611c833c84b7046426c41ed83da096a26dc37105d90d4e176835300b906fe0df84da868b04d41ba837d01aa0d1210fc11b043d13be02381eb09db051c1bf805c895b07640938057095a099a275c4a10299087e195821e89d3033c15cc00b02c909ae098813307a508e619582da817702ec135407b84720ae2004c0cb019a002403d42478756091a270c0bb05020be2253c2df057b13841be42538562094a15cc2910599091e1d7820a83ab076c0af84db0339008609281d5048e0b7c1bd814f004106ae15e82b88227129c0d5811287bb04cc09783dc89cf097c10542b98572082a272c12f0931138e12e817689c30c4c0a644df808e13760f5805c89b707140be449f83c2127a241c1430905063e0ab818e816f018c05b44d382460082176c1f105d907a609c81e8899f04ac269427b824e133a0c2c1d104f5002e005818480fb002c03e402183ae008226cc1d70296128401042ed827e0bb21b3c12703b20c741c3805706ce099a1b0c08101bd07a60f4836081ab07c4195831100ba035417644d783ca07da26ac1e1065d06be0d7805c866f00540028336897307dc25c82ec89a70a3417044d182360d92267c1d900b10abe12882e481bb0abc06e44cd85160b8a265c1f100bd13260ec812705bd0cde19b8032898f0bfc17144c383ce125a25fc133029505760ee812b02b9008601080588377079416981cf037512ae1428297041512960f2835f097207da1afc13906bd125e02f8325864a07da241c2bf090512260a282d684eb073413a448380a2038a1c2c13f03e20bba1b3c02906cd01e610d807886bf07941af432d83aa0cb21c0c08301bd0da60f4836886f309b4133427b824209ec16e4373817203321b6c29d007e03921b5c31105dd0da614f82ec86cf09b4066425b84b60bba1b2c1d104e60b721b0c2a705d90d7e15082ec86ab087403c4353807e0a74071421f867a05320acc21f00160562120c03b019905de0bb8240869b02e4071434b8076025a1a3c21500f5061610f807a830306040e08184834f069c241433b84fa082a163c1f703760d620d5c09f0415069e0d5848882ff089416381a682f3067c0e2817e802f05e400b4339828212aa19bc31700010cbe0e781f6865b0b4425f415d85aa131a0a9c15302b90bb616982ec84eb0b4413a42dd85a20b7216fc2d105bd0bbe16982ee86470d1c191431986c20d7a173c33b05cd0ba61aa82e886170db41a5430986da0cb20ddc3790375041e1bc8106831f0dac0c740b786d602da17dc37305f507fe1b481fe860f0d9c0ff430586ca07fa0ddc3530375063e1a6818e820f0ce408340b7865e02da000c30700010bee182800085d30c2400042e78616000203ec06500f90b6616c84c885cb0b5417342db83de130a135c2d904d50b5e16b82fa80f3019403c407b80ca01ea120c2db04810b8e16a82e485c30b5417142c185aa0b82154c2d505d1099e09384968457077c252415b8456056a129c1f3096d05be2508146802300440b7421183b606820fac381066e041a0d3c2670581068e10881f4810f04ac064406780ce021a0b2c1a3037e069a0acc15902c90376154820a81b7036c06e811283eb08fc12941b786b207d20dac1b5038606da117c011045d039e0c881b281cb039408780e681a70dac18c40cf81a6042c067437186420172043c011010d0cd609981e7097501f610f807c81bf050406f40d981b20e141b883348993064c13543778172044a1b7c22304750c361bb830d06b207da187c30f06dd131e14c82e4897712ec0fb44c583b6057c0bf44c38276009402f42fd82620bf2260c2950506082a25fc125048e0b7a25ec1f909770534199c35f06c20d0a194c2d503ba0a2c17441af835e0ccc19442e783be0b9a10bc2d505ca0b9c133821704150be616b82a905f2070c13544b986220d5a25bc14502d912d60a182f6896702e407042fd823605320b6c2d705f9005e02a801682b7056c0b6422f82b608ba192c4b3064908be117816c89670e041ab44b183b6067a0b7c15b045e05ba18bc36b062d12be16a82e6810f08bc043434f87020d3a1a8c38706b10cce1878350863f0ccc1b8831e85ef0b5c17b427584ea048416e44ad829e0dea251c11f094512ae07484a9822202b2253c06900d6044a252c2d5025a0944174449785a2125a251c2d103b209d416e44a1867e0c761bc831c893312640a4433186f20cc224fc18d035d1276014826d0341126e0ec805689330e1c19f449783b20b721c4c389068b0524189c3130689025e0c881a080eb01d404b438786f20dda1bfc33d06570e041924321870e0d84195431187020dfa0a8c37f07020cf20a7c311064103fe0a880ff029d12560e7811900ad07f60f3813300b907ee0fe81b903f5) (q (ReplayFast.packedGroup 6 0xa3411540d382c21342063c12d018d031612780dc80e7043c26f407181ba1282020c11d06220e14110832b054a035406b8041018a01c4039809080930124069800081b7036c134822c80b3047c02c41bf848606fa13cc16302c9024615682ba811b02440464101820209e2163c101066d0b0608082e68003040400042bb82020c1a15ac10106090ab608082e885570d941a881c8854f13640a6419b86ae066a0ffc13f05a60cac18880d703e9055605c836e820b040408f814d067e0c740ec82bd07d209ec140823d002a0b9c0ff4101871e0eb40e78105054e04040aa4105875a073c0828154854f0eb40e781e703ee0d6418e805700520f8401f8052838b07740e282c0842f0ad41558068812f00a404b40bf81d202fc103419583ba0b8c160810b049a09240d5827f05b2081a077c15f02e902ee08c84ee816b065405d4031816a03bc01841c1838a131a0abc2f1042d05560ab815503ce0b1a0cec0b9090505e60af817904da070426240ad828a042c08680e905e202b2045c4930902022c248417983b612b4014817882fb076c14581c1033a05f40c9824900d1040e08180a1073d036608784a880cb019406c427f80ca0d2a123c0650575085e0328216841701941c8420980ca0a9a103c06509810816032827e835701940d540dd80ca0372100c0650955071603283ae80d301941054003800601961008209040a081c12382fb073a078c08c81cf038a0e5c09884bd00d2062403283a4838b0bec1ce80af00d204cc1c64069839e04640f181c5055a053425e8029074a0cfc0c5831d07460a3c03483a685f70eac1d8839d071a078c0998508857f136417e42ad85120e52044c48f0916022423f42a986220cac0f8805d06da0bb213cc027001e0bea071c2ad017e038a0a9c1f304f1011e09b8046800f001c0a9427980a20afa032c12d00c9025e0ee8096848304ac12040df83be0aa206cc1f3096e027c15d40bd85fe031a051c50703ed021e05e804b01bd01ae05a80d880d3074c24a8399005201aa032c06900ca028a035c06b00ca021a051c251014509c608c81d700ad07fe13c827103fd135e08c84fc83db0cfc0f644b58236139416e418d839a13ca023c0470319121e19e821c81ff03ac07f41a7834e121a04bc28b012d12be0f984da894f0c04257434b835612d20bbc2990695020604084b2813f027c0bb42bb85760adc105449d839e135a1f4c11b094d08fe19581fc84530c741c38281093a0b720c1c0cf0016060a10bc229095e08fc10b43b582360ed20e4c1c903ed0cde140833704f50e461c883e8854f0e4415344c18722139a13fc39104fd044e1c8811283570e440d540dd87220372255c39109550ebe1c884c0842f0e4410b420b8722082a001c39100050c360e681e506190e7e275805887230e441d781e7073e145e0998321839e128a09ec13d06420b6a28ac0fd01fd144e08c81cf026a12ea251c1f706c60c4c251449f853a127a288c13503ca14260e685088a1f0c0415744f9839e135c199811909f114360148056861b0c3416f450b82660872284c11b09750dfe075811506fe0c7a283c3330295141607980fe8a0706240fc449981720a8e146812b0199050e05c81430545048609084990309140609a83be89ff03dc07f44fd83ce0cbc1da44fb80c2018c08344f9826a052a0cdc1d903ed054e0cd815284830a64120446588e2107411a8464865f0d0c18c832e89c703cc10a41c589d61252036c06d088507060e281c1033913460ed819c85870b0c07f42418172090225cc28d082d12860a282f684ef045407c827682ef09240bb42a9849a0a54154449783c207da22ac11f00ad093e096824e884b027c271436b83ca0dac0fb42cf824a0b7215cc12300b10a4e01d829305720b3a20cc12300ad105e09582a886d70dac1ab4415823201620f6c11b03d90fa609584ab05510efe0f284b8864b046425f405b83ce0c9402d43b5826605321c4c45509a6109207ac0f507120efc07983b487c3079c192805c87b7044408680d0857b046c15e84f2876f134408d8498871303f407883e081eb0edc1f480f507b50da61e280f3079d0b860f38133092d0a2626984a1043909de09a838906d107a60ee81e8810704d40998404806309dc018404d809a020c07240ed81da105c20a80eb0831093e127828905c113de0f9848881b3011c06c406d80da107226fc11106750dbe0a08081027e07c41b0836f01c10abe09682ae86ff0dfc10a443d867e0e1c21e4031823e00c40e944db8562039a15fc2bf01cd133615084da85df04d4177443f822a10fa251c119029904e618e81388937030c19f40c783ba1332018c031018d111e05e80e285870b0c19e443f826a03e40a5433b86220cec1c242e583be0b9219dc25501590b96126828905810a9e0ef82e505c60924126833a83d30a2c1604139867e07b2061c1270185036609c82a701b207a2173c02b005e0b9a21ec4a308e101b6036842885870cac0d2428f85860714262427f851e09fc27341d3823e074c0188056863f04dc26f40c3863a0e1c24d80c304cd03b6076843d01ee111a076c0ed01e210fa063c31f018d136e26d833c89cf097427344f58256002415444cb83e204fc02e447b82560a640ee82a881ab04fc06a41a5827e132a0c1c1db030607140d2408d811a11ea10ac12f028d) (ReplayFast.packedGroup 6 0xbfc267406b81160d1c044403783c600dc1e7808f079100de09281e3080e0aac1fc4025806e01ac0e7813b004900de035803707cd01ce0e4845680df03c405d406d83ce073418681f706ae0d640ff831d014209ea02bc00f0222015a024c1230572006402b8005009101ae1ea81e70a2e10ca034c1230a1901960df84c880c70e1c18e812705020b7c01482430305012e0c581b680870a7c1df404183c60c8201bc1cf026204640f184ba803f0d6426a401b83e6094c1588205018d0046008845c8027012c223401188860044004847280230044058811504d6053419f80c30035004600880130022020c00f4013810604540a6833d06220cac19f82d109f611d420082c309960bb41c2800f04420412008c011015e09ac0088013003f045401b4013815e006a008c11500260534008843c802704cc2004011808204540a6833f070e061408a814d067a0cac159801f00da100423481ef00ba00fc257846d01ca004400981a68083010405780ed0037045400d404181da007c00480410606004c0368484808303b420083dd022a052419e832b02420f742348041021a12ba020c40108da0dfc22640378936053200dc437006e1002004c0410086007c0318009025a094419480d5001202bc032813d086210bc209801b086901961f283bb07ae0fdc00dc1350035018e05980088087010417580090a1e007a020c45d00820024096801f01aa0944157832905fe101422280af00c5010602081190012100c0578133054e10e2020c401001202bc21b8009015e0464059803701fa1072004c00908b900c60c880c503e6019406b82b70506031a009c07d00f20602004c40100de113401884750026119c0ef84290082110c056837104920934236800901e603c4238841d051a085c11d82cd046e01a2004c01308ce10a40ef803100de113423a804108860dc423680ad025607c405b8117042a082c19e803f06220bb414e82a108e20a340da80b100ce0022020c17308e203ac035846d03e2045c1d4821504160cf419f8043062207fc18e833105da026c04c81d30082025c234406f816e05040188475026a10a408b801308ce077c2008073017201bc065815508e20cf40eb841c80e710040098467016e00c423a8429088601cc07b80b1083901ce08b807308e207c40a08135064a0bbc105833d067e095401f80cb05520c7404f80e3021602140e9806901be11a2039c1f104ee10fc177820b08da0cf419f8255007e0c4418e82ed03a60a742348073036900c605b8429022e004c233807f089a10040ef80bf025e0c940388471067a0cfc195831d063e11b405a808d088600c4234407f8802004c23380b703de04cc03884710852045c049844301f2051c19e833f06820cac18e830900ba074c01f84690162107403680a7012a01fc05480dd01a60654124824d0506081c13f40dd85ea0bcc19c40bf81d603cc221835308e102de2008429086e04c42438239086d02b609584b9094d024e0ef80b9015a105c27a8093010102b60958145052e02da054c1450152042c05680e90126034a054c14501be02a405f84b681a710940ca81c5052a097c13f40bd85fe0b9405e828b03d2042c08482f90492037403482f704460b22039c09f067202140e0822e801302c40398008818f131c02740b5818e092412680d7048e0a1405a40c783be105c212811f052e097c032408d83e60644046802900ae06e402e803f018d02360c881df0342023414180d6818f039c15b80d7018b0a540694049805a012205bc2850152081c259809f010a0802054c1df02ae027c0d540a7846203bc2324071828a0bfc17280710412042c0538207013e01a2053c2ff04fa0be2038c20304be01c2049c249049a06aa037c0b9051a055427a4063887606bc235403789b2018a00fc467002711740628037002604d414480af0851004e1d48401086e004c20e401b823205ba009c11903e204d4169814d02720cf419f834102d609c419583110612006c00f84cb00be0e141768027001e040412c8257014e02a41568001062a041c0ff8265057602dc03780f7012a024c1198012806f02c40628401027a10da01ac035006e000a062c45d018a031c200822b057e11ca063c429004211ca062c45d08ea083c200822905fe031c06284690886074c18d832b05b608ae0578436845302bc23884010266046421b82db06560cf40eb80b30839031617f84cf051a092c06282ca844f081c244420f885210040998288829703cc05d4063897e052c09883d280c3018403181f483af03f40a44175824e08a20b7c1d301ee05ba0b9c4cd087d05ae0eb841482d305d411381728223009c163410d83de13c2051c12f014502460b4816b012101de04e8076819b044408680cc823702dc15a4103826a121c08d834503fe040c264415182a2138a03bc14106ed00f614d803d00ed02ee09b80ba8397072c28140c585fe031201cc03904f1056e099815a810305040404007841e001a105c13309d906ce098813307a905460a8835e804b009426140a3839e046405141898312114a0d8c03f0285067e18b800082c308ec1488068811f049c155408d83b605840cf408b8116023423e808f091906be0d781d282ef07740bb415b826a04bc1f1411f83be082a08ec2730579035e1038064809f06cc0d8804f02b50236046808a81ab))) (q (ReplayFast.packedGroup 6 0x1e0e781e703ee0d6418e845500520a3c228818b073605ec1ad830f06ba0c2c05e803108be11640b3800f05820d24058841b01f608d4162800702e1000e00b82b30162000c0b1800d0071003e011804500b5000600a8005003e065c0e781e703ee0d6418e83570656002c220839b0846118c02c8455005e00ac09f836b077e132c0d28019001e00040c381bb0352098c0c74015800a0f9a009c19100350016009801f039e001400583d9079a0fcc01b84d3063a0cfc1ac80ff09aa0f7c0a983fa8027004c0d980408027007c00e81cf000b065c0f381f706c60c4c1ac831d02660f84170850b0026003c0058393092a10540028027006600540cf401d803e00b400583d907d605e4204801d080e03e427c840b00620fec26a836306260082016c18b03f60d8c189800b07b2008627f80b10779007e00f8457003e073c00583e703ce07dc1ac831d03a6110200fc4d7003e073c0f181f706b20c740e983f8803f002c1ec4013822a0cd2001c04d0282004c001400d86aa003200ec28b03aa057c0b4824d02f9002e012801d008e007401a81cf0016013c01680b100a200ec20683fd00420fd4041801e8077007401680510162013c00581cf009200d401d802107e6020c1ac806680770ffc02983c0805b012401a802d080e0f7c0e7850506860c64033402d809e002c0e78035003a00ec0c8802d081a00841fa81db096205d40f1804b07d900b601a80b101ea0f7c0058049060600740c8804f023200d401d812f0a0a054412d833f070e00b410883f2805b09b414d828704ce00b4207404f801601240e7801d006a00ec1e883cf009e02c402883b300a60f2a027c1e30232073c1b483c5009e085425a8191068609b4108831903960f1a005c01d02ee11ec0ae82990256077416a803b0162002a027c3cb06d20f140f080a280930f9c01ac01d006a011e0588292806b007406080b1008e012401a8241009e04640cb81cf00ae019424b846e80af04641ac8363063a0c4c030832508ee03f420f40538a2a0ccc24b404f839e046409981e7018200ec0cb804f09d209b402982dd00ba017c1ba4053892e109a027c1cf02320d5c1ac836306560c7418981fd00a60c9421680fd082100d60248133008e030400e8197009e046401a821d067e0c74030844f08ee052c23740358092030400e804f023204cc0588197039e10ac01a81fd00ba014e09981e700a6066a027c0470162007401d82d503ba04ac14c815d08f6002e180814502ca068400582190386071c0c983db01a2081c0b680db01b101260f381cf03ee007405880490482108c0e78359070e1184167826d065a018c22940498092011e060801d02ee0144027804700ad019602e8061839a04cc0f3848700bf014c11f405d80760c8c1be80770319015e08c8133039e00d40fe842b03ce04cc0cb83b500ab0cf419f831d00a5014601d8050809f030400e8177039e06440f3803b032e108c2308125009e0dd41bd832b029e112409b805d00a70cac168805f00c2015a027c2cf065a09b410884528093073c0f381f700870d5c1958449063e116201ac32b067a087c2168505084100b60f98226803b00741e681e7039e00b409984a2805b108c00ec01d005a00d4024403789a60c742058359093900d6021803702b60102016c049005a073c00e812b05aa0194180804f00d202e40a0803506e60154064828500a601c40428479022501c605c838102820384043829d02fe000c280807501160f0a029c12b05aa00d4028c05100a501a603e83e280cb012401681cf003a013c1ef819d0126101c0328067892e0fea032c35706b20d8c1a7831d0626134c1f883ef00fe14541dc404f825e0102024c02d07cd010e09582d5006a1262016c04708ae00b400e8043051a073c0f381f706ae0d64195831d083200a41518499019a043c2318449027e0efc265833b063e0a7401f80b100ce06d422c4043805a117c0e78463027e129402181e7039e07dc1ac831d0246130c1f0800f009201ec1d0402d805a011e09184fc805b00b422b4037828a0bfc146835300e201e40de81a305ad00b60e7814503ce007401682ff051a0d4c038807909c206f40c482d703f2081c1ac821b063a01a4067402d83ce01cc1ac831d06ae0cac00e802d006e0e2422d8093063e112a01bc359063a134c22984590126011c224402d86b20c7426980b508a5007600e83cd09ae108c00ec04f01020f9c00e8511081500760278081006e073c0f183f902460f9c0fb832f06ae0d641a7831d070e0ae420c826705be007400c8029005a08341378199071609140a6806d025e0fec1ef809100c900de02780370103013c204407d83ca144a03dc2d309f5013e02781cf02460cd4230406d84760ac4129825f04ba081c0b082130599013e0e78125066a115c09281e703ee0d6418e838705be0cd420c80290572028400c801d048a0b3c106826d065a0d5c1a7832b01820d94137802d0332114c22f80cf009e118c09f83bf06d601b403e404f8736013c22c831f01221124032c1b10359013e1c382b104a607cc03d804f02b2019203dc23b0562094c03d820680ff02e4040807f06c1020e1c3837900c501de13684e8806b02e41c0803500ab015403b407f807e127a03ec221070e099c130838705a2049c264826709f607d4106823d0235005e04e801680f3) (q (ReplayFast.packedGroup 4 0x2c0018013003a005c058800d01e2001400d8145025e00240128019024a001c0008147001e004418183b700d6022c112803d0029007600d8025014a00640018013001604bc0108486801f000c009833d067e0cac18e831f05020074014806c800b003c004800b0036000c00981d90206009400c4003800e002c00480b9003604cc00f80050006003c26582ed007e0a741a6810906ce07b2002c00907060c44002401f803e0022001c00b001202e40ce801b003a04cc0018143007e137400fc327065600161b3848702520062001c0090036067400e81eb001603040088003032e001407e800d0162007a010c32b00410096057801b0012002c00fc2bf002d000e00d813300020054001801e8047006c00e8013001601bc006402185b6005a004c01f00030004004401f800211ca00ec00108d9006e0008400803300042144017800210da00ac00108d1004e000844c80230004238400f800211d2006c0010839002e000845c800f000400840058266076408c832500aa082a000c001015e0092001c1d102390006000801503ce00140e781f706ae0cac16d84328003073c00a81e7000a07dc1ac831d0002108c2698452800300040e7801503ce07dc1ac8387063a001400f800b0882108c02c8455003200a4003846104ea117c00980030085) (ReplayFast.packedGroup 1 0x6004c00280010012001c0128019024a002c097801d002e02c400d800d01e200440558147001e0c0c27b80228023))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10530 : (runProg 5 (evenMask 217) (s10530,get4 s10530 0) p10530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h88 h92 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s10530 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2510 113),(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),(R u1 Z18 1)⟩,⟨Z967,Z2976,(R (R Z6873 u64 64) u68 68),Z967⟩,⟨(R u29 Z1472 29),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z1973 u70 70) u104 104),Z3881,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩⟩,⟨⟨(R u14 Z267 14),(R u49 Z2586 49),Z5452,(R u14 Z267 14)⟩,⟨Z1105,Z3006,Z1105,Z1105⟩,⟨(R u29 Z1507 29),Z3456,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2185 u108 108),(R Z4549 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z524,Z2731,(R (R (R Z5604 u56 56) u96 96) u120 120),Z524⟩,⟨Z1307,Z3046,Z1307,Z1307⟩,⟨(R u93 Z1590 93),Z3617,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R Z5206 u79 79),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R u49 Z2895 49),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1408 u92 92),Z3205,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z1755,Z3763,Z1755,Z1755⟩,⟨(R u45 Z2383 45),(R Z5255 u79 79),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2519 113),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u65 Z69 65)⟩,⟨Z992,Z2983,(R (R Z7550 u44 44) u108 108),Z992⟩,⟨(R u93 Z1484 93),Z3325,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u39 Z2032 39),Z3886,(R u39 Z2032 39),(R u39 Z2032 39)⟩⟩,⟨⟨Z459,(R u113 Z2612 113),(R (R (R Z5499 u56 56) u112 112) u120 120),Z459⟩,⟨Z1167,Z3026,Z1167,Z1167⟩,⟨(R u93 Z1531 93),Z3463,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2205,(R (R (R Z4693 u56 56) u112 112) u120 120),Z2205,Z2205⟩⟩,⟨⟨(R Z536 u12 12),Z2768,(R (R (R Z5659 u56 56) u96 96) u120 120),(R Z536 u12 12)⟩,⟨(R Z1354 u92 92),(R Z3099 u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z1628 u24 24) u64 64),Z3641,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2330 45),(R Z5215 u79 79),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2934 113),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1412,Z3209,Z1412,Z1412⟩,⟨(R u39 Z1782 39),Z3774,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 Z2394 45),(R (R Z5265 u79 79) u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2549 113),Z5325,(R u65 Z130 65)⟩,⟨Z1009,Z2987,(R Z7622 u64 64),Z1009⟩,⟨(R u93 Z1493 93),Z3337,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z4240 u56 56) u79 79) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨(R u14 Z478 14),Z2628,(R (R Z5537 u96 96) u112 112),(R u14 Z478 14)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z3031,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u29 Z1555 29),Z3564,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2236 u108 108),(R (R Z4714 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u76 Z548 76),Z2780,(R (R (R Z5713 u56 56) u96 96) u120 120),(R u76 Z548 76)⟩,⟨Z1358,(R u45 (R u29 Z3115 29) 45),Z1358,Z1358⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z3719,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R Z5220 u79 79),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z900,Z2953,(R (R (R Z5863 u56 56) u112 112) u120 120),Z900⟩,⟨Z1418,Z3242,Z1418,Z1418⟩,⟨(R Z1839 u44 44),Z3861,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u45 Z2398 45),(R Z5279 u79 79),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),(R u113 Z2554 113),(R (R Z5368 u96 96) u112 112),(R u14 Z255 14)⟩,⟨(R u29 Z1050 29),Z2991,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z3427,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2146,(R (R Z4454 u56 56) u120 120),Z2146,Z2146⟩⟩,⟨⟨(R u76 Z500 76),Z2668,(R Z5578 u112 112),(R u76 Z500 76)⟩,⟨(R u93 Z1281 93),Z3038,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u29 Z1566 29),Z3591,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2297 45),(R Z5199 u79 79),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z2805,(R (R (R Z5739 u56 56) u96 96) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1383,(R u109 (R u93 Z3150 93) 109),Z1383,Z1383⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3759,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z5243 u56 56) u79 79) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z931,Z2964,(R (R (R Z6650 u44 44) u64 64) u108 108),Z931⟩,⟨Z1426,Z3260,Z1426,Z1426⟩,⟨(R u109 Z1906 109),Z3875,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z5294 u56 56) u79 79) u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u113 Z2511 113),(R (R Z5304 u79 79) u112 112),(R u65 Z34 65)⟩,⟨Z979,Z2978,(R (R Z7313 u44 44) u108 108),Z979⟩,⟨(R u29 Z1474 29),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z1975 u70 70),Z3882,(R Z1975 u70 70),(R Z1975 u70 70)⟩⟩,⟨⟨(R u39 Z318 39),(R u113 Z2602 113),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u39 Z318 39)⟩,⟨(R Z1146 u70 70),Z3009,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3458,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2186 u108 108),(R (R Z4574 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z529,Z2734,(R (R (R Z5643 u56 56) u112 112) u120 120),Z529⟩,⟨Z1323,Z3049,Z1323,Z1323⟩,⟨(R u93 Z1592 93),Z3618,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2318 109),(R Z5207 u79 79),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2907 49),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1409 u92 92),Z3206,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z1756,Z3764,Z1756,Z1756⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5257 u79 79),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2521 113),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u65 Z71 65)⟩,⟨Z997,Z2984,(R (R (R Z7551 u44 44) u64 64) u108 108),Z997⟩,⟨(R u93 Z1485 93),Z3327,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u39 Z2035 39),(R (R (R Z4237 u56 56) u79 79) u120 120),(R u39 Z2035 39),(R u39 Z2035 39)⟩⟩,⟨⟨(R u14 Z465 14),(R u113 Z2613 113),(R (R Z5504 u56 56) u120 120),(R u14 Z465 14)⟩,⟨(R u88 Z1181 88),Z3028,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u93 Z1533 93),Z3465,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2209,(R (R (R Z4694 u56 56) u112 112) u120 120),Z2209,Z2209⟩⟩,⟨⟨(R u76 Z541 76),Z2769,(R Z5660 u96 96),(R u76 Z541 76)⟩,⟨(R Z1355 u92 92),(R (R Z3101 u92 92) u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z1629 u16 16) u64 64),Z3656,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z5216 u79 79),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z2942,(R Z5846 u112 112),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1414,Z3211,Z1414,Z1414⟩,⟨(R u39 Z1783 39),Z3823,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 Z2395 45),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R u113 Z2550 113),(R Z5335 u112 112),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1010 u24 24),Z2988,(R (R Z7722 u64 64) u92 92),(R Z1010 u24 24)⟩,⟨(R u93 Z1499 93),Z3339,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2115 109),Z4317,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R Z483 u12 12),Z2644,(R (R (R Z5538 u56 56) u96 96) u120 120),(R Z483 u12 12)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z3032,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u29 Z1556 29),Z3566,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2238 u108 108),(R Z5193 u79 79),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108),(R Z2783 u120 120),(R (R (R Z5721 u56 56) u96 96) u120 120),(R (R (R u76 (R Z615 u68 68) 76) u92 92) u108 108)⟩,⟨(R Z1359 u92 92),(R u45 (R u29 Z3121 29) 45),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5230 u79 79) u112 112),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z901,Z2958,(R (R (R Z5864 u56 56) u112 112) u120 120),Z901⟩,⟨Z1420,Z3243,Z1420,Z1420⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z3866,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u109 Z2420 109),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),(R u113 Z2555 113),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u14 Z256 14)⟩,⟨(R u29 Z1051 29),Z2992,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u29 Z1504 29),Z3451,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2156,(R (R (R Z4537 u56 56) u96 96) u120 120),Z2156,Z2156⟩⟩,⟨⟨(R u76 Z501 76),(R Z2676 u120 120),(R Z5580 u112 112),(R u76 Z501 76)⟩,⟨(R u93 Z1287 93),Z3042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u29 Z1567 29),Z3613,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5203 u79 79) u112 112),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R u39 Z2807 39),(R Z5740 u96 96),(R (R Z746 u13 13) u16 16)⟩,⟨Z1401,(R u109 (R u93 Z3151 93) 109),Z1401,Z1401⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3760,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),(R (R Z5247 u79 79) u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z932,Z2965,(R (R Z6817 u64 64) u68 68),Z932⟩,⟨Z1428,Z3261,Z1428,Z1428⟩,⟨Z1924,Z3878,Z1924,Z1924⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z5299 u56 56) u79 79) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2514 113),(R (R Z5306 u79 79) u112 112),(R u1 Z40 1)⟩,⟨Z980,Z2979,(R (R Z7521 u64 64) u92 92),Z980⟩,⟨(R u29 Z1476 29),Z3317,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z1976 u70 70) u104 104),Z3883,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩⟩,⟨⟨(R u39 Z320 39),(R u113 Z2603 113),(R Z5461 u96 96),(R u39 Z320 39)⟩,⟨Z1148,Z3012,Z1148,Z1148⟩,⟨(R u29 Z1509 29),Z3460,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2187,(R (R Z4606 u56 56) u120 120),Z2187,Z2187⟩⟩,⟨⟨Z530,Z2743,(R Z5646 u112 112),Z530⟩,⟨Z1328,(R (R Z3078 u44 44) u64 64),Z1328,Z1328⟩,⟨(R u93 Z1594 93),Z3619,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2322 109),(R Z5210 u79 79),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2908 49),(R (R (R Z5779 u56 56) u112 112) u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1410 u92 92),Z3207,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z1762,Z3771,Z1762,Z1762⟩,⟨(R u45 Z2385 45),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R u49 Z2527 49),(R Z5310 u79 79),(R (R Z87 u68 68) u70 70)⟩,⟨Z998,Z2985,(R (R Z7587 u64 64) u92 92),Z998⟩,⟨(R u93 Z1486 93),Z3331,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2084 45),(R (R (R Z4238 u56 56) u79 79) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u14 Z466 14),(R u113 Z2616 113),Z5506,(R u14 Z466 14)⟩,⟨(R Z1200 u71 71),Z3029,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u93 Z1535 93),Z3512,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2211 u44 44),(R (R (R Z4695 u56 56) u112 112) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u76 Z546 76),Z2777,(R (R (R Z5698 u56 56) u112 112) u120 120),(R u76 Z546 76)⟩,⟨(R Z1356 u92 92),(R (R Z3102 u92 92) u108 108),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z3703,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z894,Z2946,(R (R (R Z5853 u56 56) u112 112) u120 120),Z894⟩,⟨Z1415,(R Z3234 u64 64),Z1415,Z1415⟩,⟨(R Z1814 u103 103),Z3830,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5274 u79 79),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u113 Z2552 113),(R Z5347 u112 112),(R u1 Z195 1)⟩,⟨(R Z1011 u24 24),Z2989,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u29 Z1501 29),Z3351,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2121 109),(R (R Z4354 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u76 Z488 76),Z2648,(R Z5567 u112 112),(R u76 Z488 76)⟩,⟨(R u29 Z1255 29),Z3033,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u29 Z1557 29),Z3575,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2239 u108 108),(R Z5196 u79 79),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z2787,(R Z5722 u96 96),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1370,(R u109 (R u93 Z3141 93) 109),Z1370,Z1370⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3756,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2337 45),(R (R (R Z5231 u56 56) u79 79) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z923,Z2959,(R (R (R Z5865 u56 56) u112 112) u120 120),Z923⟩,⟨Z1422,Z3245,Z1422,Z1422⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z3873,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5282 u79 79),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),(R u113 Z2557 113),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u14 Z264 14)⟩,⟨(R u93 Z1082 93),Z2999,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u29 Z1505 29),Z3452,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2183 u108 108),(R (R (R Z4538 u56 56) u96 96) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨Z505,(R u49 Z2682 49),(R Z5593 u112 112),Z505⟩,⟨(R u93 Z1292 93),Z3043,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u29 Z1568 29),Z3614,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z2828,(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120),(R (R Z747 u13 13) u16 16)⟩,⟨Z1404,(R Z3181 u64 64),Z1404,Z1404⟩,⟨Z1737,Z3761,Z1737,Z1737⟩,⟨(R u109 Z2361 109),(R (R Z5253 u79 79) u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z934,Z2973,(R (R (R Z6838 u64 64) u68 68) u92 92),Z934⟩,⟨Z1431,Z3263,Z1431,Z1431⟩,⟨(R Z1971 u104 104),Z3879,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5300 u79 79),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u113 Z2517 113),(R (R (R Z5307 u56 56) u79 79) u120 120),(R u1 Z44 1)⟩,⟨Z986,Z2982,(R (R Z7532 u44 44) u108 108),Z986⟩,⟨(R u29 (R Z1483 u13 13) 29),Z3323,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u39 Z1993 39),Z3885,(R u39 Z1993 39),(R u39 Z1993 39)⟩⟩,⟨⟨(R u1 Z408 1),(R u113 Z2604 113),Z5497,(R u1 Z408 1)⟩,⟨Z1164,Z3018,Z1164,Z1164⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3462,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2188 u108 108),(R (R Z4658 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z531,Z2754,(R (R Z5658 u96 96) u112 112),Z531⟩,⟨Z1330,Z3080,Z1330,Z1330⟩,⟨(R (R Z1627 u16 16) u24 24),Z3620,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2324 109),(R Z5213 u79 79),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2921 113),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1411 u92 92),Z3208,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u39 Z1770 39),Z3773,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2530 49),(R Z5312 u79 79),(R u1 Z99 1)⟩,⟨Z999,Z2986,(R (R (R Z7617 u44 44) u64 64) u108 108),Z999⟩,⟨(R u93 Z1489 93),Z3333,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2107,(R (R (R Z4239 u56 56) u79 79) u120 120),Z2107,Z2107⟩⟩,⟨⟨(R u14 Z476 14),(R u113 Z2617 113),(R Z5516 u112 112),(R u14 Z476 14)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z3030,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u29 Z1554 29),Z3559,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2212 u44 44),(R (R (R Z4696 u56 56) u112 112) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u76 Z547 76),Z2778,(R (R Z5703 u56 56) u120 120),(R u76 Z547 76)⟩,⟨(R Z1357 u92 92),(R (R Z3104 u92 92) u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z3716,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5219 u79 79),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z898,Z2952,(R (R Z5858 u56 56) u120 120),Z898⟩,⟨Z1417,(R Z3235 u64 64),Z1417,Z1417⟩,⟨(R Z1817 u103 103),Z3860,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5278 u79 79),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R u113 Z2553 113),(R Z5358 u112 112),(R (R Z244 u70 70) u71 71)⟩,⟨(R (R Z1039 u68 68) u92 92),Z2990,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u29 Z1502 29),Z3417,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2136,(R (R Z4406 u56 56) u120 120),Z2136,Z2136⟩⟩,⟨⟨(R u76 Z499 76),Z2663,(R (R (R Z5577 u56 56) u112 112) u120 120),(R u76 Z499 76)⟩,⟨Z1278,Z3037,Z1278,Z1278⟩,⟨(R u29 Z1565 29),Z3589,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2240 u108 108),(R (R Z5197 u79 79) u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z2802,(R (R (R Z5734 u56 56) u96 96) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1376,(R u109 (R u93 Z3147 93) 109),Z1376,Z1376⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3758,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5242 u79 79) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z929,Z2962,(R (R Z5869 u56 56) u120 120),Z929⟩,⟨Z1424,Z3259,Z1424,Z1424⟩,⟨(R u109 Z1905 109),Z3874,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5293 u79 79) u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),(R u113 Z2558 113),(R (R Z5413 u56 56) u120 120),(R u14 Z265 14)⟩,⟨(R u93 Z1083 93),Z3005,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z3454,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2184 u108 108),(R (R (R Z4540 u56 56) u96 96) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨Z512,(R u113 Z2708 113),(R (R Z5603 u96 96) u112 112),Z512⟩,⟨(R u93 Z1293 93),Z3044,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u29 Z1569 29),Z3615,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2314 109),(R Z5205 u79 79),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z2831,(R (R (R Z5747 u56 56) u96 96) u120 120),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1407 u92 92),(R Z3182 u64 64),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z1749,Z3762,Z1749,Z1749⟩,⟨(R u109 Z2363 109),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z936,Z2975,(R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108),Z936⟩,⟨(R u29 Z1468 29),Z3291,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z1972 u70 70) u104 104),Z3880,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2505 49),(R Z5301 u79 79),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10530 ok10530)
