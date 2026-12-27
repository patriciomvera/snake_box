import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s23436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212853706780) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 783712103512260636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 140754333827084) (lf 12819292319) (lf 12819292319)) (node (lf 8389501029) (lf 118758396592166) (lf 8389501029) (lf 8389501029))) (node (node (lf 40133852274697) (lf 12886237248) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962452104) (lf 116558836432926) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14966907023) (lf 14496235547) (lf 14966907023) (lf 14966907023)) (lf 9445881521099734106334)) (node (node (lf 12013723795) (lf 783718697226534928) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 11543511084) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 1130522267014070342) (lf 53332287332377) (lf 53332287332377)) (lf 3244337)) (node (node (lf 13745439023113) (lf 6420241640352802766872) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 963875881695756352) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990891) (lf 7969732104954111623176) (lf 1990891) (lf 1990891)) (lf 3449251))) (node (node (node (lf 1597587) (lf 1144021518340046878) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 954848888547246108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 1071941932995690510) (lf 581699) (lf 581699)) (node (lf 7449976937) (lf 17181474884) (lf 7449976937) (lf 7449976937))) (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 7084333443002902364200) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 891802896575283236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 99516339626131) (lf 864786790262095888) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 11677532206) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827027) (lf 140754334449752) (lf 1827027) (lf 1827027)) (lf 3178821)) (node (node (lf 101715094462601) (lf 810731500642664472) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 14362083414) (lf 1548467) (lf 1548467)) (node (lf 6778560549) (lf 1153049057083326472) (lf 6778560549) (lf 6778560549)) (lf 89620398407696))) (node (node (node (lf 13221568645) (lf 107213927022636) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 6715371534432717832222) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 1044920335634071572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 134706416615636) (lf 135255768875116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10537246859) (lf 702645106632753168) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971431) (lf 954855488301465640) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834291348) (lf 1071947981182058534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 7822230220957683957892) (lf 105561438289936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 954862082686779444) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 140754334695542) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 1302683) (lf 116558433779736) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 1130494775062216712) (lf 4362575925) (lf 4362575925)) (node (lf 7986864231) (lf 135249460641806) (lf 7986864231) (lf 7986864231)) (lf 116553870237712))) (node (node (node (lf 2617434119) (lf 98962489499700) (lf 2617434119) (lf 2617434119)) (node (lf 7046766601) (lf 783713204902936606) (lf 7046766601) (lf 7046766601)) (node (lf 12101460469257547055112) (lf 1071941933532561430) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1144050111280365750) (lf 9076689887159191650340) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 96217938911371) (lf 864776894657298448) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362461201) (lf 9371756731943835041836) (lf 4362461201) (lf 4362461201)) (node (lf 135804116164807) (lf 1130538758749208632) (lf 135804116164807) (lf 135804116164807)) (lf 3408159)) (node (node (lf 100615985504407) (lf 6715317487938654404632) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 12214403126) (lf 1515577) (lf 1515577)) (node (lf 193520556818520) (lf 7305586267904576503816) (lf 193520556818520) (lf 193520556818520)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 86871887822876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 140754333794312) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266164902) (lf 108861718052886) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 954846689523949592)))) (node (node (node (node (lf 1138821) (lf 878301993499017246) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 7084360458003596869660) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 738675560569667598) (lf 17114325151) (lf 17114325151)) (node (lf 130307833233580) (lf 107764488110136) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79791760605864921497911300) (lf 105561438314560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 10603986974) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 16846225512) (lf 5839167571) (lf 5839167571)) (lf 2105598)) (node (node (lf 15944596496403) (lf 11274616848) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 1144008871808827436) (lf 16308920467) (lf 16308920467)) (node (lf 119311374647448) (lf 1130533262130511942) (lf 119311374647448) (lf 119311374647448)) (lf 3211577)) (node (node (lf 48929945346057) (lf 7822194189957278826520) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973658265) (lf 1144019866925105216) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990819) (lf 7305658325498614562824) (lf 1990819) (lf 1990819)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 819747494782369827) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 954848889352650780) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 140754333843470) (lf 1630403) (lf 1630403)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 117660831416406) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 95668786282536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 1071946881670430756) (lf 117112149942421) (lf 117112149942421)) (lf 3449251)) (node (node (lf 117108525703317) (lf 819754091852234768) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 11677728814) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1099005862830047336) (lf 1728667) (lf 1728667)) (lf 3293509)) (node (node (lf 119307280490633) (lf 7822239225953552613400) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564851) (lf 17046683744) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 78074720927756) (lf 15638241445) (lf 15638241445)) (lf 92369915805712))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 92369580261406) (lf 7046766631) (lf 7046766631)) (node (lf 14430036103) (lf 140754333892628) (lf 14430036103) (lf 14430036103)) (node (lf 134705476960436) (lf 135256305746036) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 11610988677) (lf 810731499300257808) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260774) (lf 1144006672785342504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1130538757541249062) (lf 65426915254295) (lf 65426915254295)) (lf 3195157)) (node (node (lf 30238650343447) (lf 589840) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 963869282746941492) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 78074452492296) (lf 8523604055) (lf 8523604055)) (lf 3178841)) (node (node (lf 10478164998020038606868) (lf 10201333784) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 891797947497889800) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 1153029266276384782) (lf 7986798631) (lf 7986798631)) (lf 13087014928))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 98966650126366) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613965) (lf 1130538756467507222) (lf 1613965) (lf 1613965)) (node (lf 9372058511608756486326) (lf 7969885243834116915238) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671480967) (lf 1144000075715018768) (lf 10671480967) (lf 10671480967)) (node (lf 3020234769) (lf 7822284272944942678060) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571270) (lf 972885282054144068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789)) (node (node (lf 118209782161559) (lf 702645113075236888) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558569) (lf 117659958689846) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 101164197019656) (lf 942183) (lf 942183)) (lf 3260771)) (node (node (lf 303139) (lf 756690505747988508) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 10403020812) (lf 8523358271) (lf 8523358271)) (node (lf 15638249700) (lf 17181098006) (lf 15638249700) (lf 15638249700)) (lf 10201096216)))) (node (node (node (node (lf 1138823) (lf 954870333990141982) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 7084369465202851627036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728441) (lf 1130511268139532302) (lf 141300197728441) (lf 141300197728441)) (node (lf 17114718443) (lf 17181376568) (lf 17114718443) (lf 17114718443))) (node (node (lf 92919001325703) (lf 117660831105096) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016811) (lf 139648580960286) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 16846274670) (lf 14295916691) (lf 14295916691)) (lf 17249059008)) (node (node (lf 46731190542357) (lf 810742494416699408) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 7822239238048180518958) (lf 64325255864371) (lf 64325255864371)) (node (lf 778333) (lf 1107994370387132486) (lf 778333) (lf 778333)) (lf 3522875)) (node (node (lf 48932092846101) (lf 7084333434206809341976) (lf 48932092846101) (lf 48932092846101)) (node (lf 833265998702641304) (lf 786504) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7852597349) (lf 1153022668803866632) (lf 7852597349) (lf 7852597349)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 783720904101576748) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 117658213859356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 10403086356) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224480056519836713138) (lf 129756868477016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559947) (lf 786499) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 7896026211044618059816) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 1130511269750145062) (lf 134704738771093) (lf 134704738771093)) (lf 3211529)) (node (node (lf 99516339626117) (lf 98964368424976) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7084369478396991160372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402717) (lf 1130534364192292972) (lf 8389402717) (lf 8389402717)) (lf 3293511)) (node (node (lf 972861642219094152) (lf 7822284261949826400280) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 1130481580922486792) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 129751768203276) (lf 16443547813) (lf 16443547813)) (lf 95668450738192))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 7084324430306089467934) (lf 3825541157) (lf 3825541157)) (node (lf 40136939708425) (lf 1130504671606538262) (lf 40136939708425) (lf 40136939708425)) (node (lf 13798700558169410289718) (lf 7969741127546529169444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 17043571204107) (lf 10200743952) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 7822203208151649861676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 1130512370469748792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231)) (node (node (lf 47830836371475) (lf 14362001424) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 98964368785460) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587351) (lf 9002650693891923230728) (lf 17114587351) (lf 17114587351)) (lf 3490139)) (node (node (lf 990895282651873428) (lf 1143997876692549656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 1062934733338279944) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 90169885884436) (lf 15638257863) (lf 15638257863)) (lf 1597456))) (node (node (node (lf 11208351879) (lf 954863182198366262) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 819742000042917918) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611397) (lf 12349300792) (lf 15906611397) (lf 15906611397)) (node (lf 2056435) (lf 1153049060304551992) (lf 2056435) (lf 2056435))) (node (node (lf 9346855575561) (lf 810734797835190288) (lf 9346855575561) (lf 9346855575561)) (node (lf 368657) (lf 864785694777147436) (lf 368657) (lf 368657)) (node (lf 9076798002144061472918) (lf 1062957274601717828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326245)) (node (node (lf 118209782210711) (lf 7084261376612771282968) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 1144014369366736950) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 1130511268005314572) (lf 4228243487) (lf 4228243487)) (node (lf 15638249640) (lf 107763145932836) (lf 15638249640) (lf 15638249640)) (lf 756694358065217564)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9371765730346996776988) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 1130522263255973902) (lf 140750441922748) (lf 140750441922748)) (node (lf 140203773452463) (lf 129755526299716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 92368171745412) (lf 139646433034307) (lf 92368171745412) (lf 92368171745412)) (node (lf 3020201997) (lf 774711499716657192) (lf 3020201997) (lf 3020201997)) (node (lf 64327403610181) (lf 2097307) (lf 64327403610181) (lf 64327403610181)) (lf 3195139)) (node (node (lf 83418980840614172431630340) (lf 11543085072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 819750798014988334) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 1130531064315183192) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 10330573028832560988168) (lf 783709904489005080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516123) (lf 14227865684) (lf 516123) (lf 516123)) (node (lf 7315693637) (lf 9076689871766028861448) (lf 7315693637) (lf 7315693637)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 878300894926897196) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 882790749048438804) (lf 14295801989) (lf 14295801989)) (node (lf 68727329169461) (lf 17181638744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957888517) (lf 1597564) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468967) (lf 864783493874843688) (lf 7449468967) (lf 7449468967)) (node (lf 8117540287063797563540) (lf 1044926383417786406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178765)) (node (node (lf 6641530511650192507012) (lf 12214255632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772698647) (lf 864790089333997620) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 140754334629998) (lf 8389369885) (lf 8389369885)) (lf 3244363)) (node (node (lf 972878684850651272) (lf 954846689523990552) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056363) (lf 10402988040) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 7305586271203111387150) (lf 7449944167) (lf 7449944167)) (lf 10939334672))) (node (node (node (lf 4764803079) (lf 107214061666350) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 774706005648179230) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 1130512368188047382) (lf 57730333745221) (lf 57730333745221)) (node (lf 140204310323415) (lf 1153022670682914852) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 25840603750407) (lf 756690501989793808) (lf 25840603750407) (lf 25840603750407)) (node (lf 385069) (lf 7084360466799689891884) (lf 385069) (lf 385069)) (node (lf 122610110881991) (lf 1130533261190987832) (lf 122610110881991) (lf 122610110881991)) (lf 3440925)) (node (node (lf 87421443301523) (lf 139646433460240) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 7822284278442500816950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587295) (lf 7305577260705321746440) (lf 17114587295) (lf 17114587295)) (lf 3408225)) (node (node (lf 10551960982613777399830) (lf 6715326497336932417564) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 1098963530357309448) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 134150351650836) (lf 16040911015) (lf 16040911015)) (lf 13087244304))) (node (node (node (lf 13356032135) (lf 105557948653632) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 105563719991326) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1958087) (lf 16845930564) (lf 1958087) (lf 1958087)) (node (lf 2089087) (lf 9076770970644182138950) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 10603446288) (lf 1543675923) (lf 1543675923)) (node (lf 532497) (lf 954857687324721196) (lf 532497) (lf 532497)) (node (lf 48934106603545) (lf 1130537660042870852) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 7896026202252887867526) (lf 86871619387416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925351) (lf 135249057988616) (lf 1925351) (lf 1925351)) (lf 3211639)) (node (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1062934733606715404) (lf 12953575599) (lf 12953575599)) (node (lf 16040943787) (lf 17181212708) (lf 16040943787) (lf 16040943787)) (lf 10940022812))))) (node (node (node (node (node (lf 286739) (lf 878294296917508126) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 95667980976156) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 698140415144149006) (lf 17114325175) (lf 17114325175)) (node (lf 8389500973) (lf 127554489745446) (lf 8389500973) (lf 8389500973))) (node (node (lf 40134926016521) (lf 12885450816) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 954849990743326750) (lf 1400875) (lf 1400875)) (node (lf 16040648847) (lf 14496784472) (lf 16040648847) (lf 16040648847)) (lf 9445881521099733975230)) (node (node (lf 14161207443) (lf 819747494782369808) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1144008871808598060) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 1044943975603830854) (lf 53332287234073) (lf 53332287234073)) (lf 3391797)) (node (node (lf 31337759301653) (lf 6641602569237720039448) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107875993) (lf 12885688384) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 774711505823563816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 10469572636) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 1130534357884059662) (lf 614467) (lf 614467)) (node (lf 909421) (lf 118760544075846) (lf 909421) (lf 909421))) (node (node (lf 5033271307) (lf 14228676692) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 783718698971414568) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 1130512369127571492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3326211)) (node (node (lf 117108525670547) (lf 95662343831568) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 116559910174766) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 1062977065811017832) (lf 2056415) (lf 2056415)) (lf 3195205)) (node (node (lf 119307280507017) (lf 98966247473176) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548459) (lf 14362312790) (lf 1548459) (lf 1548459)) (node (lf 15906709733) (lf 9003074032256896827400) (lf 15906709733) (lf 15906709733)) (lf 107212852920336))) (node (node (node (lf 10000375941) (lf 954857684640227372) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 7084306415907579953182) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 1071941933398343700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134706416615604) (lf 17181802604) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11610988683) (lf 711652306021711888) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971407) (lf 117659019165736) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1130534359494672422) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 7822230220957885309060) (lf 1144019866924613648) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 12080185396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338135) (lf 76974940848136) (lf 6510338135) (lf 6510338135)) (lf 3359063)) (node (node (lf 1269907) (lf 954846692208443416) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 828747552714588168) (lf 4362575917) (lf 4362575917)) (node (lf 7449927751) (lf 17181032462) (lf 7449927751) (lf 7449927751)) (lf 116561319460880))) (node (node (node (lf 4764917767) (lf 107214464090164) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 7084360459103108497438) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532535098123517960) (lf 1130534358420930582) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1144050111280234678) (lf 8560262117887677497380) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10671480971) (lf 954848888546885648) (lf 10671480971) (lf 10671480971)) (node (lf 532527) (lf 7084369473998944649260) (lf 532527) (lf 532527)) (node (lf 118211661586583) (lf 140754334187576) (lf 118211661586583) (lf 118211661586583)) (lf 3440927)) (node (node (lf 118208171548823) (lf 7084252369413516525592) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 116560447045686) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556802136) (lf 8781325793804024987656) (lf 193520556802136) (lf 193520556802136)) (lf 3539297)) (node (node (lf 999903581552459926) (lf 711654511353249820) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 698136016963354636) (lf 4362592311) (lf 4362592311)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841)) (lf 963853888912908312)))) (node (node (node (node (lf 1204357) (lf 864777994370547742) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 810733699665920028) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 1144019866924638272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 86869740879902) (lf 11611234443) (lf 11611234443)) (node (lf 102158438002440724053245970) (lf 15838961772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17249059008)) (node (node (lf 29139004465171) (lf 92367298560016) (lf 29139004465171) (lf 29139004465171)) (node (lf 8929043885775664726162) (lf 7896017207143898185774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311374647448) (lf 1071965573368102982) (lf 119311374647448) (lf 119311374647448)) (lf 3359035)) (node (node (lf 48932092846103) (lf 94568200896536) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288604825) (lf 14227767368) (lf 106115288604825) (lf 106115288604825)) (node (lf 8929278100447367282850) (lf 7969741112153366380552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 878307491728326696) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 116558702215196) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 698140415546802196) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 1144031961552699459) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 9371729708147047514152) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134705007239381) (lf 140754334023716) (lf 134705007239381) (lf 134705007239381)) (lf 3514795)) (node (node (lf 99516071190661) (lf 864790088797028368) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 95665833902126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126021967398977690) (lf 1108013062084804712) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3342661)) (node (node (lf 119309428007061) (lf 100065759117336) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564843) (lf 139646433460320) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 90169349013516) (lf 16443613413) (lf 16443613413)) (lf 107213658325008))) (node (node (node (lf 13221666949) (lf 94566321848355) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 9371702681051725103134) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 10403102742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023543) (lf 17181868148) (lf 2023543) (lf 2023543))) (node (node (lf 11611119757) (lf 819738698689216528) (lf 11611119757) (lf 11611119757)) (node (lf 1071952929991475342) (lf 11275305000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003799) (lf 140754334040102) (lf 65426781003799) (lf 65426781003799)) (lf 3277077)) (node (node (lf 47830836387863) (lf 14227767312) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669479) (lf 117659824472116) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 6051171642093026263048) (lf 6376054815) (lf 6376054815)) (lf 3359067)) (node (node (lf 10478164998020038606860) (lf 1143997876692320280) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 1130512367248523272) (lf 4094074909) (lf 4094074909)) (node (lf 6912794663) (lf 7969885230639977381902) (lf 6912794663) (lf 6912794663)) (lf 286736))) (node (node (node (lf 11208302727) (lf 98966986260532) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 810734802667208734) (lf 101716168335497) (lf 101716168335497)) (node (lf 1941725) (lf 11007123492) (lf 1941725) (lf 1941725)) (node (lf 1024123) (lf 8560262118987189125158) (lf 1024123) (lf 1024123))) (node (node (lf 11745222791) (lf 756691601501437968) (lf 11745222791) (lf 11745222791)) (node (lf 368681) (lf 7896071249239915102252) (lf 368681) (lf 368681)) (node (lf 8191327264458147414166) (lf 1130522266879852612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195173)) (node (node (lf 100615985488019) (lf 9371648634557661675544) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 963870384137617462) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 107761266884616) (lf 843843) (lf 843843)) (lf 3178857)) (node (node (lf 319523) (lf 92369446043676) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 738675560435449868) (lf 4228309039) (lf 4228309039)) (node (lf 128108541542568) (lf 7305658333195195957270) (lf 128108541542568) (lf 128108541542568)) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 963857187447791646) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 7896026204447548293148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 891797947900542990) (lf 106115624304824) (lf 106115624304824)) (node (lf 140203773485231) (lf 108864805060676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 92919001325701) (lf 589891) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633859947400709554314) (lf 1144001175227432990) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 16375513115) (lf 16309215443) (lf 16309215443)) (lf 2105536)) (node (node (lf 46732801155093) (lf 819749693805658128) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 7896026214343152943150) (lf 64324987412501) (lf 64324987412501)) (node (lf 761939) (lf 1130538759688732742) (lf 761939) (lf 761939)) (lf 3350935)) (node (node (lf 48932092846089) (lf 783709902878392344) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845361676440) (lf 1015880) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 878297596391964716) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 963856090486456348) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 747682760227078164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007157) (lf 130856380121176) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888523) (lf 1597536) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154468879) (lf 819747497601056808) (lf 3154468879) (lf 3154468879)) (node (lf 121510330671253) (lf 891803996086911014) (lf 121510330671253) (lf 121510330671253)) (lf 3227913)) (node (node (lf 117108525670533) (lf 1144013269854748688) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 7896026217641687826484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321693) (lf 1130537662727225452) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 972878684850667668) (lf 105563317338136) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 698139315229851656) (lf 1466523) (lf 1466523)) (node (lf 15369543845) (lf 135249326424076) (lf 15369543845) (lf 15369543845)) (lf 98960543219728))) (node (node (node (lf 1006706695) (lf 954870335063883822) (lf 1006706695) (lf 1006706695)) (node (lf 2751766537) (lf 7822194193255813709854) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745223) (lf 882790749182656534) (lf 57730333745223) (lf 57730333745223)) (node (lf 140204310421719) (lf 8560036937906308562980) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17043571204103) (lf 83571205406736) (lf 17043571204103) (lf 17043571204103)) (node (lf 3154485289) (lf 7895990184446622285868) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215052822) (lf 1130522266074546232) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3424537)) (node (node (lf 47830836371463) (lf 786448) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 12080611380) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 9076437670186895654920) (lf 14967038111) (lf 14967038111)) (lf 3539291)) (node (node (lf 990895282651873420) (lf 6346391615862070296604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 1130533257969762312) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 107762072190996) (lf 15638257831) (lf 15638257831)) (lf 8321785872))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 100066161770526) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832672909) (lf 16845832248) (lf 14832672909) (lf 14832672909)) (node (lf 2056427) (lf 1153052359644790852) (lf 2056427) (lf 2056427))) (node (node (lf 1140973581) (lf 864777994168942608) (lf 1140973581) (lf 1140973581)) (node (lf 4362412049) (lf 9371810775139363586092) (lf 4362412049) (lf 4362412049)) (node (lf 9076798001593970114710) (lf 1130533261996294212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 6715326495144419672198) (lf 711652308840333336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 12214829110) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 1368227) (lf 7895981168451274506268) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 891797947766325260) (lf 8523341871) (lf 8523341871)) (node (lf 15638233256) (lf 127554355527716) (lf 15638233256) (lf 15638233256)) (lf 878294296783290396)))) (node (node (node (node (lf 1335435) (lf 86869740642334) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 105563585773596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922744) (lf 1044920335231418382) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911023) (lf 130855037943876) (lf 16040911023) (lf 16040911023))) (node (node (lf 756688309476966532) (lf 139651063988296) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315234853) (lf 774711501327269928) (lf 7315234853) (lf 7315234853)) (node (lf 48933972254741) (lf 2097403) (lf 48933972254741) (lf 48933972254741)) (lf 3219847)) (node (node (lf 86321931657363) (lf 94566321848336) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 7822284274044454305838) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1130533263338471512) (lf 1810643) (lf 1810643)) (lf 3506497)) (node (node (lf 84122774184073) (lf 95667712540696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007679) (lf 14228095060) (lf 1007679) (lf 1007679)) (node (lf 7315693605) (lf 1153030365385375752) (lf 7315693605) (lf 7315693605)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 864785690750451747) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 1144000075715805212) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 1130511268542185492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13724904574675183108148) (lf 135255500439656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 80999653353768227677749252) (lf 17046986878) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468943) (lf 105564391079976) (lf 7449468943) (lf 7449468943)) (node (lf 9003002018649834406036) (lf 1130531060959739942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149)) (node (node (lf 7822122132367603810436) (lf 100063880069136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810645) (lf 1130538762775740532) (lf 1810645) (lf 1810645)) (lf 3342667)) (node (node (lf 237595) (lf 10201137176) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 16845438984) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 118756785979406) (lf 7986815079) (lf 7986815079)) (lf 4832387088))) (node (node (node (lf 1543626759) (lf 864790088998453300) (lf 1543626759) (lf 1543626759)) (node (lf 57727112224777) (lf 9371720695450234617886) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 1130522263792844822) (lf 48933166948361) (lf 48933166948361)) (node (lf 140204310323383) (lf 8781532974780047196196) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 81604190059559036492267526) (lf 774704900767711248) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362461225) (lf 7822230229749414133804) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415303) (lf 1071957876786708536) (lf 135804250415303) (lf 135804250415303)) (lf 3490077)) (node (node (lf 100615582834835) (lf 5829873772398985314328) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 8707529810309797806088) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440993)) (node (node (lf 10551960982613777399822) (lf 7084261378811794538524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 1130537656016338952) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 135249863294996) (lf 16577781959) (lf 16577781959)) (lf 139651063988240))) (node (node (node (lf 7305658333200028598407) (lf 107215269199936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 864777998195752990) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630351) (lf 13288128539) (lf 1630351) (lf 1630351)) (node (lf 14093884496544902398014) (lf 1153040265150922822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10134659219) (lf 86869740339216) (lf 10134659219) (lf 10134659219)) (node (lf 11215908652483279650832) (lf 9371900847131911159852) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53332287348809) (lf 1130538759554515012) (lf 53332287348809) (lf 53332287348809)) (lf 3309863)) (node (node (lf 7896026205551489900678) (lf 711652312329994264) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974313) (lf 954868682440998976) (lf 101717107974313) (lf 101717107974313)) (node (lf 1990887) (lf 17180983304) (lf 1990887) (lf 1990887)) (lf 3252619)) (node (node (lf 29140078370853) (lf 7084333436405832597532) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 1071941932861472780) (lf 12953575583) (lf 12953575583)) (node (lf 1126030764565946538) (lf 101166210285606) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 10469531676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774706001822973982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 783712105391308828) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1130485979371716622) (lf 12819226783) (lf 12819226783)) (node (lf 15906726061) (lf 135251071254566) (lf 15906726061) (lf 15906726061))) (node (node (lf 40134926082057) (lf 13087801408) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485291) (lf 9371900839435329765406) (lf 3154485291) (lf 3154485291)) (node (lf 130856783495310) (lf 16846094424) (lf 130856783495310) (lf 130856783495310)) (lf 9445881521099197104318)) (node (node (lf 7748434236364146507923) (lf 864783491727163408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 11543740460) (lf 16308936883) (lf 16308936883)) (node (lf 12691760790363645214744) (lf 1130531063107223622) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3424567)) (node (node (lf 48929945346069) (lf 6715389545532692463640) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703145) (lf 12885917760) (lf 106115288703145) (lf 106115288703145)) (node (lf 1925283) (lf 9002749773083725561864) (lf 1925283) (lf 1925283)) (lf 3219847))) (node (node (node (lf 1089541) (lf 878296496611885096) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 85770229055516) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 1130537656418992142) (lf 680003) (lf 680003)) (node (lf 909417) (lf 127556637229126) (lf 909417) (lf 909417))) (node (node (lf 5033287691) (lf 116561319788628) (lf 5033287691) (lf 5033287691)) (node (lf 846771849111306380) (lf 7822203205952626606120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 1044925283906158628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3350935)) (node (node (lf 86321931657349) (lf 954858784151683088) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 954858786836348974) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826971) (lf 1071984265065775208) (lf 1826971) (lf 1826971)) (lf 3227973)) (node (node (lf 119309428007063) (lf 810731504132325400) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 16443580645) (lf 9003083039456151584776) (lf 16443580645) (lf 16443580645)) (lf 86865915133968))) (node (node (node (lf 11074117765) (lf 11543085091) (lf 11074117765) (lf 11074117765)) (node (lf 3825541159) (lf 756691603649003550) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504384708614) (lf 1130537656821645332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 134706416484532) (lf 135255903092846) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 95118293049477) (lf 774702701744422928) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 11275075624) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 1098969578946330662) (lf 65426915254343) (lf 65426915254343)) (lf 3244303)) (node (node (lf 1237015) (lf 116553870278672) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 5460875831733246869512) (lf 8523620447) (lf 8523620447)) (lf 3424599)) (node (node (lf 1269899) (lf 9371900836136794882072) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 882790748243132424) (lf 4362575901) (lf 4362575901)) (node (lf 7449927719) (lf 7231862345302922264590) (lf 7449927719) (lf 7449927719)) (lf 117653516083216))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 7822230222052832739358) (lf 101716168335525) (lf 101716168335525)) (node (lf 1486246156182241290) (lf 1098963531296833558) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1112522164304265398) (lf 8560118003799113007142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222795) (lf 10469212176) (lf 11745222795) (lf 11745222795)) (node (lf 385041) (lf 100067101294636) (lf 385041) (lf 385041)) (node (lf 135804653068487) (lf 891820488761327684) (lf 135804653068487) (lf 135804653068487)) (lf 3490079)) (node (node (lf 100615582834823) (lf 702645109585575960) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813353) (lf 954863184882860086) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 90169080578056) (lf 843877) (lf 843877)) (lf 3195235)) (node (node (lf 999903581552459918) (lf 9371657643955939688476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 698139315498287116) (lf 4362592303) (lf 4362592303)) (node (lf 7047028777) (lf 127553416003606) (lf 7047028777) (lf 7047028777)) (lf 107212585041944)))) (node (node (node (node (lf 1335429) (lf 86866250981406) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1130504671069667342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523735147) (lf 129754720993336) (lf 8523735147) (lf 8523735147))) (node (node (lf 79791760605869320014209030) (lf 116553870278723) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 1144001175227203614) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 16846258284) (lf 14430150867) (lf 14430150867)) (lf 17249059008)) (node (node (lf 46731190509587) (lf 1144006672784883728) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 14564376728) (lf 1130534361642156102) (lf 14564376728) (lf 14564376728)) (lf 3391803)) (node (node (lf 31337759285257) (lf 774702707113295896) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992488) (lf 14362001480) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1876069) (lf 9002758780282980319240) (lf 1876069) (lf 1876069)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 954848891231698972) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (node (lf 16443662547) (lf 17181491270) (lf 16443662547) (lf 16443662547))) (node (node (lf 765696608578928779) (lf 1144031966183538774) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8707709974640019669132) (lf 7084360464600666636328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 1130504672680280102) (lf 134704738771141) (lf 134704738771141)) (lf 3547567)) (node (node (lf 117108257235077) (lf 954862082686615568) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 11677958190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 1130538761970434152) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 119309428007049) (lf 819738703387082776) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564827) (lf 17046683772) (lf 1564827) (lf 1564827)) (node (lf 15906676901) (lf 101164465455116) (lf 15906676901) (lf 15906676901)) (lf 94560953065488))) (node (node (node (lf 13221798021) (lf 94566322036780) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 6420241643651337650206) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 738675561106538518) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826975260759) (lf 17181884534) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 774704907278172292) (lf 864774695634010128) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 139649252048936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 47832447000599) (lf 116556554731536) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 963869284625989684) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523603999) (lf 7305550239107557474312) (lf 8523603999) (lf 8523603999)) (lf 3391835)) (node (node (lf 846763051944411276) (lf 10201563160) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107765) (lf 1130522262853320712) (lf 8389107765) (lf 8389107765)) (node (lf 16040927463) (lf 8707754993589701623822) (lf 16040927463) (lf 16040927463)) (lf 1335312))) (node (node (node (lf 13355786375) (lf 864791188510081078) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 9371756724247253647390) (lf 128105521160359) (lf 128105521160359)) (node (lf 1810573) (lf 11141341222) (lf 1810573) (lf 1810573)) (node (lf 1040507) (lf 1153049059096592422) (lf 1040507) (lf 1040507))) (node (node (lf 11745353871) (lf 774706000279355408) (lf 11745353871) (lf 11745353871)) (node (lf 4362444817) (lf 864785692898099244) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571222) (lf 1044942876092203076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227941)) (node (node (lf 118208171532435) (lf 6346391613663047041048) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 9371909859828724056118) (lf 31339772715033) (lf 31339772715033)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625)) (node (node (lf 352291) (lf 6420241642551826022428) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 747682759690207244) (lf 4228309023) (lf 4228309023)) (node (lf 128108541542568) (lf 91270471270436) (lf 128108541542568) (lf 128108541542568)) (lf 1143997876692082712)))) (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 100066027552796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 1130512367651176462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943791) (lf 118760409858116) (lf 16040943791) (lf 16040943791))) (node (node (lf 756688309476966532) (lf 1597512) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1417261) (lf 6420241649148895789096) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 16510050422) (lf 14430134419) (lf 14430134419)) (lf 3162371)) (node (node (lf 29139004465157) (lf 864785690750451728) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 819750796135940142) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 140754334302278) (lf 778323) (lf 778323)) (lf 3375425)) (node (node (lf 10330573011789929414664) (lf 7822203197156533583896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499739) (lf 17046683720) (lf 499739) (lf 499739)) (node (lf 7047258149) (lf 8781541966586139164680) (lf 7047258149) (lf 7047258149)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 10469769244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 1130494775867523092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727329415221) (lf 134154915053656) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944059559941) (lf 1335420) (lf 15944059559941) (lf 15944059559941)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (node (lf 134704470204565) (lf 1130512369261789222) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 117110136348821) (lf 864791188308672528) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 819754094670823476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369941) (lf 140754334613612) (lf 8389369941) (lf 8389369941)) (lf 3457353)) (node (node (lf 7969822186296669536392) (lf 864774699660869656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056371) (lf 698140414741495816) (lf 2056371) (lf 2056371)) (node (lf 9003074085041038983332) (lf 9002749775282748817420) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 100066497314832))) (node (node (node (lf 1543577607) (lf 11678277678) (lf 1543577607) (lf 1543577607)) (node (lf 7046766629) (lf 774706003769131038) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964745) (lf 1130511268676403222) (lf 48933166964745) (lf 48933166964745)) (node (lf 140204310421687) (lf 1153012775078117412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 25840603766799) (lf 1143997876691730448) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362461229) (lf 783720899605282860) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748167) (lf 1044936279022436408) (lf 119311441748167) (lf 119311441748167)) (lf 3375389)) (node (node (lf 47832447049751) (lf 1015824) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 139650057355316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2089183) (lf 6051198663690790535176) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 6420178592157042720796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1071941932593037320) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 118757188632596) (lf 16577847527) (lf 16577847527)) (lf 10939760656))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 864777994706092062) (lf 128104447385737) (lf 128104447385737)) (node (lf 129757137633420) (lf 13153894427) (lf 129757137633420) (lf 129757137633420)) (node (lf 14020088513050675216444) (lf 8707836089169320017990) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1140973577) (lf 86866250678288) (lf 1140973577) (lf 1140973577)) (node (lf 532521) (lf 11543314476) (lf 532521) (lf 532521)) (node (lf 1777753) (lf 1071964473856475204) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 7895918115861830975622) (lf 7895918115857467949080) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953443865) (lf 139650191573046) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 130851011411976) (lf 1876163) (lf 1876163)) (lf 3195253)) (node (node (lf 1400995) (lf 94568469331996) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 1044920335097200652) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939)) (lf 878296495806578716)))) (node (node (node (node (lf 1597579) (lf 107212987924510) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 864776898684125212) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441906360) (lf 1130531059349127182) (lf 140750441906360) (lf 140750441906360)) (node (lf 17114718383) (lf 134153572876356) (lf 17114718383) (lf 17114718383))) (node (node (lf 92369178402950) (lf 116561319559252) (lf 92369178402950) (lf 92369178402950)) (node (lf 7315234829) (lf 94569274638376) (lf 7315234829) (lf 7315234829)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (lf 3227907)) (node (node (lf 99516071190675) (lf 1144008871808172048) (lf 99516071190675) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 105564793733166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056413) (lf 1071975468972752984) (lf 2056413) (lf 2056413)) (lf 3522881)) (node (node (lf 101715094462613) (lf 783709906368053272) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 139652204838996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564549) (lf 8707836055084459556872) (lf 7852564549) (lf 7852564549)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 864785690951942188) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 6346436652957855711262) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 134706483601589) (lf 17181769832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9887652990688889487364) (lf 17046683715) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 864783495753891880) (lf 61026049777679) (lf 61026049777679)) (node (lf 9002984002601856041108) (lf 1062940781927301158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 7822230220957885309074) (lf 1144014369366392848) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 864790092823658548) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803997) (lf 140753864188020) (lf 14832803997) (lf 14832803997)) (lf 3277139)) (node (node (lf 253979) (lf 83571205799960) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274567) (lf 129751902421006) (lf 7047274567) (lf 7047274567)) (lf 13086818320))) (node (node (node (lf 2617368583) (lf 954870335466537012) (lf 2617368583) (lf 2617368583)) (node (lf 3825541129) (lf 7822203200455068467230) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 1044920335768289302) (lf 57729259970569) (lf 57729259970569)) (node (lf 140204310192311) (lf 7969885242734605287460) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961376916589078724614) (lf 810733698323546128) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3154452497) (lf 98967589650476) (lf 3154452497) (lf 3154452497)) (node (lf 119311441649815) (lf 1130534360702631992) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 118207768879251) (lf 6346382606463792283672) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 864791192335286326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348696) (lf 8781316786604770230280) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473761)) (node (node (lf 122606218043535) (lf 7822131141761518780444) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058205) (lf 1107970729612066824) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 17181081620) (lf 16577781927) (lf 16577781927)) (lf 711652308504789016))) (node (node (node (lf 1122313) (lf 954868679756505152) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 9371810767442782191646) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1958111) (lf 13288824902) (lf 1958111) (lf 1958111)) (lf 14093884496544365527102)) (node (node (lf 12013707411) (lf 1144001175226662928) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 140754334285892) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 7896026205551422750854) (lf 92369177608216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 9371900858127027437632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547)) (lf 3277175)) (node (node (lf 88253503491431971867082756) (lf 7822203199355556839452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 1130534357749841932) (lf 17114341567) (lf 17114341567)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613)) (lf 13087506460))))) (node (node (node (node (node (lf 1106053) (lf 810734798842003486) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 9371729701549977747484) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 10403037198) (lf 17114325167) (lf 17114325167)) (node (lf 15906676909) (lf 17181229094) (lf 15906676909) (lf 15906676909))) (node (node (lf 79790579942186610048679940) (lf 105561438289955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 117658348077086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 15570526312) (lf 1728595) (lf 1728595)) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 954855485616750608) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 1062958374113345606) (lf 119311441764505) (lf 119311441764505)) (lf 3178809)) (node (node (lf 31337759301641) (lf 7084324427007554584600) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 139650862661696) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851)) (lf 3375485))) (node (node (node (lf 872488965) (lf 783718705078321192) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 1144000075715379228) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 1130538755930636302) (lf 1614019) (lf 1614019)) (node (lf 893033) (lf 129755660517446) (lf 893033) (lf 893033))) (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 783718700582027304) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771155) (lf 1062939682415673380) (lf 134704738771155) (lf 134704738771155)) (lf 3416479)) (node (node (lf 99516339658901) (lf 11677319184) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 117659421818926) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056403) (lf 1130534363923857512) (lf 2056403) (lf 2056403)) (lf 3260741)) (node (node (lf 101715094446217) (lf 7084369463003828371480) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056381) (lf 1015904) (lf 2056381) (lf 2056381)) (node (lf 15638241477) (lf 9076870015751124008968) (lf 15638241477) (lf 15638241477)) (lf 107212987154448))) (node (node (node (lf 13221601413) (lf 11544059948) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 756691605259616286) (lf 2751782921) (lf 2751782921)) (node (lf 15503909063) (lf 1130538756333289492) (lf 15503909063) (lf 15503909063)) (node (lf 1103514964915290292) (lf 17181818990) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10537246853) (lf 783709901133381648) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 92367299018792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 1130537658029604902) (lf 48934106488855) (lf 48934106488855)) (lf 3178773)) (node (node (lf 17044108140563) (lf 117653516124176) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107957911) (lf 954862085371232308) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338079) (lf 5534662808028219293704) (lf 6510338079) (lf 6510338079)) (lf 3490135)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 1130511267736879112) (lf 8389140541) (lf 8389140541)) (node (lf 7986798663) (lf 7305649321597894688782) (lf 7986798663) (lf 7986798663)) (lf 6442999824))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 810734800788160542) (lf 92919941079177) (lf 92919941079177)) (node (lf 1941701) (lf 1130537656955863062) (lf 1941701) (lf 1941701)) (node (lf 1144050110474928310) (lf 1153022670817132582) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 96217938911367) (lf 85770228695056) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 819749698503360556) (lf 4362444841) (lf 4362444841)) (node (lf 135804116066455) (lf 1130512371275055172) (lf 135804116066455) (lf 135804116066455)) (lf 3522847)) (node (node (lf 118207768879239) (lf 85772107743256) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 9371900852629469298742) (lf 31339772813337) (lf 31339772813337)) (node (lf 827427) (lf 91268592222216) (lf 827427) (lf 827427)) (lf 3228003)) (node (node (lf 8191210140077751713934) (lf 6420223628153316507676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 698140415009931276) (lf 4362592287) (lf 4362592287)) (node (lf 13282128667113555558440) (lf 135249997512726) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 954849988058832926) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 9371756723147742019612) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 882790748645785614) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523735087) (lf 135252279214136) (lf 8523735087) (lf 8523735087))) (node (node (lf 79791760605869320014209028) (lf 117653516124227) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 10604216350) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 15973179502) (lf 16309199059) (lf 16309199059)) (lf 17249059008)) (node (node (lf 29139004497941) (lf 783720896249823248) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 7084369475098456277038) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564360344) (lf 1130537660177088582) (lf 14564360344) (lf 14564360344)) (lf 3506491)) (node (node (lf 48929945329673) (lf 9371720692151699734552) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992472) (lf 1144031961552699464) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315726437) (lf 1153012773199069192) (lf 7315726437) (lf 7315726437)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 1144021519011135528) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427527) (lf 9371900838335818137628) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940565910847266882) (lf 9932333076) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577880275) (lf 127557845188696) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 1335392) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 98967321215016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307415701) (lf 882796796832153638) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 117110136316053) (lf 12080021520) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 140754334580840) (lf 6510321749) (lf 6510321749)) (lf 3227975)) (node (node (lf 828746454143238280) (lf 864774696171208728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056383) (lf 698134917183275016) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 127552744914956) (lf 16443547845) (lf 16443547845)) (lf 94568939094032))) (node (node (node (lf 7231862348606289805445) (lf 107213927448620) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 6641602572536254922782) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 1130494776001740822) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826975031351) (lf 6789149506826970382372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 954846689523597328) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 7084333445201925619756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 891813891691561016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3277079)) (node (node (lf 30238650327059) (lf 1144030862041055248) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418983) (lf 12080382004) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 7969633025762309292040) (lf 1827031) (lf 1827031)) (lf 3440987)) (node (node (lf 990878240020267148) (lf 139648178307096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 1130531058946473992) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 9076689875064563744782) (lf 16577798375) (lf 16577798375)) (lf 548880))) (node (node (node (lf 10134610055) (lf 107214598111286) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 7822239229252087496734) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941645) (lf 16845684774) (lf 1941645) (lf 1941645)) (node (lf 2089211) (lf 8781713119864653971494) (lf 2089211) (lf 2089211))) (node (node (lf 783713206178758790) (lf 783713199668314128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532525) (lf 105564659515436) (lf 532525) (lf 532525)) (node (lf 9076770979996205891734) (lf 1130531062973005892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861)) (node (node (lf 100615985488007) (lf 6641539518842936737816) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542185) (lf 12214599734) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 118756383326216) (lf 1892581) (lf 1892581)) (lf 3309929)) (node (node (lf 417827) (lf 6715389547731715719196) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 882790748511567884) (lf 8523341879) (lf 8523341879)) (node (lf 128108541542568) (lf 101166076067876) (lf 128108541542568) (lf 128108541542568)) (lf 711654507528044572)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 819740902410338332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114718439) (lf 127556503011396) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572078723204) (lf 13087244360) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 16846340214) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 46732801187861) (lf 954857684640038928) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 100067235512366) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608356753915930) (lf 1044953871208480856) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408193)) (node (node (lf 10330573028832560988180) (lf 7895990173451506008088) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516147) (lf 117661971955796) (lf 516147) (lf 516147)) (node (lf 7852630117) (lf 9002902895471056437256) (lf 7852630117) (lf 7852630117)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 810742495423397932) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 10469998620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15369674949) (lf 1130504671472320532) (lf 15369674949) (lf 15369674949)) (node (lf 68727329300533) (lf 135254426697816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 24740957921293) (lf 1015875) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154436111) (lf 9371765736944066543656) (lf 3154436111) (lf 3154436111)) (node (lf 9003002018649834406084) (lf 1130522264866586662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 117110136283269) (lf 100060390408208) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 1130538762373087342) (lf 6241820701) (lf 6241820701)) (lf 3162443)) (node (node (lf 972878684850667656) (lf 9371810764144247308312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 1130485978969063432) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 7231799294908138962958) (lf 1892455) (lf 1892455)) (lf 105557411520528))) (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 94568603549726) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 891797948437413910) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805995245751) (lf 8560118002699601379364) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603750411) (lf 711654505045000208) (lf 25840603750411) (lf 25840603750411)) (node (lf 3154485265) (lf 95669054717996) (lf 3154485265) (lf 3154485265)) (node (lf 135804250415315) (lf 1130531062167699512) (lf 135804250415315) (lf 135804250415315)) (lf 3391773)) (node (node (lf 84023517546404981246148614) (lf 17046683664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 864791188845625398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826975) (lf 6124985639985762959368) (lf 1826975) (lf 1826975)) (lf 3375457)) (node (node (lf 10551960965571011592206) (lf 6641539521041959993372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 1130534357481406472) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047)) (lf 8322048016))) (node (node (node (lf 13355901063) (lf 1144021519950659638) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 7822284265248361283614) (lf 128105521160329) (lf 128105521160329)) (node (lf 1827015) (lf 13154607172) (lf 1827015) (lf 1827015)) (node (lf 14020088513050138345532) (lf 8781623065464292442182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1140957193) (lf 954849988058529808) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 116559775957036) (lf 335889) (lf 335889)) (node (lf 53332287348821) (lf 1130534361507938372) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 7896026205551489900690) (lf 711652310450946072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11511025036863824265240) (lf 12885491776) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131)) (lf 3342709)) (node (node (lf 1466531) (lf 774704906136551452) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1130531059214909452) (lf 12953575607) (lf 12953575607)) (node (lf 16040960235) (lf 135250937036836) (lf 16040960235) (lf 16040960235)) (lf 819740898585133084)))) (node (node (node (node (lf 1335443) (lf 1144001175226966046) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 9371810766343270563868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 565315) (lf 1062934733740933134) (lf 565315) (lf 565315)) (node (lf 1144045712696983726) (lf 135253084520516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 92369178402948) (lf 14228414548) (lf 92369178402948) (lf 92369178402948)) (node (lf 59926403915789) (lf 6715398561528040243240) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 882795697320525860) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 117108257235091) (lf 819750793317302288) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 864786794288775214) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 1130534362850115672) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 119307280507029) (lf 7084360455804573614104) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564861) (lf 1144030862041382996) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 8781623031379431981064) (lf 7852564517) (lf 7852564517)) (lf 83565232717840))) (node (node (node (lf 11074084997) (lf 94562832375852) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 6420223629252828135454) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027664485213765386246) (lf 1130512368053829652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705544077493) (lf 134156257230956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95118293049483) (lf 17047249022) (lf 95118293049483) (lf 95118293049483)) (node (lf 96218744414351) (lf 11274879016) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 1130533259983028262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 12885426192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258007) (lf 9371810779537410097204) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810589) (lf 140754334679156) (lf 1810589) (lf 1810589)) (lf 3391829)) (node (node (lf 1286299) (lf 1143997876692123672) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 747682759421771784) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 130851414065166) (lf 7047274535) (lf 7047274535)) (lf 116553869975568))) (node (node (node (lf 4764852231) (lf 98966986031156) (lf 4764852231) (lf 4764852231)) (node (lf 7046897705) (lf 95668115193886) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745161) (lf 1130531059885998102) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144050111280365782) (lf 9002902910864219226148) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 9961448974183116652550) (lf 819740897712504848) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385065) (lf 810742499248603180) (lf 385065) (lf 385065)) (node (lf 135804250415255) (lf 1130537659237564472) (lf 135804250415255) (lf 135804250415255)) (lf 3359007)) (node (node (lf 87421443301511) (lf 6420169582758764707864) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818524) (lf 6124994647185017716744) (lf 193520556818524) (lf 193520556818524)) (lf 3490145)) (node (node (lf 855771350710796430) (lf 711654509474201628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 1130538755527983112) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 107762206408726) (lf 15503777959) (lf 15503777959)) (lf 864774695835664408))) (node (node (node (lf 22541666230281) (lf 963875879145463872) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 10603790366) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1958031) (lf 16845946950) (lf 1958031) (lf 1958031)) (lf 141304358953199)) (node (node (lf 14161191059) (lf 774711497837576208) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 963864886579478572) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 972886381565771846) (lf 53332287332425) (lf 53332287332425)) (lf 3309867)) (node (node (lf 1253401) (lf 756688308603781144) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 117660629778496) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892515) (lf 7305649318299359805448) (lf 1892515) (lf 1892515)) (lf 3342711)) (node (node (lf 88255274378863047984037892) (lf 7895990175650529263644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 1098963530625744908) (lf 12819292335) (lf 12819292335)) (node (lf 8389501035) (lf 108862791794726) (lf 8389501035) (lf 8389501035)) (lf 89620667662364))))))
set_option maxRecDepth 524288 in
private def p23436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb60d4803d012d141639687830e9214127c6c0651f1a3e42789c19b013513060f98f12897b12f428d84c09f3f01947cf4f8d9f1a1bf27d3c5c308851cbe06f86c50e5d3e9629e81ce9f47172c0328f329f43174c1378f548d9b1e0c36645678ace1594190c33904410c7e190831f07793e7e2e385c3011f07ac0474f9d864e04f27cdc4c30cc53e662e88f049f0f15f42bf80228b873e1c398447388e614aa270c4e10a550d462e18440869f0d3c1a883bc9f2f1c4c3bf423783e608da7aac5a70bdd023e2e48f54811b0234000808e9f2b0d2c11b443b884e10ea79fc6d70dc11c8e79f87229f2707ac2e48341044110ee025843a9f2307ac2e582209e2f174c78b46a78a2e1a9c3a64f8f856e087a7c6c7130e663d3a2e3c4210b8e13142214f8b881215640f14f8986720c6437983a09e673ccc37e4f878eaa1bea7c2c5d50cfe3d742c0861e9f07163c2f34f818bce3cb43b54f7f8572087a7bec6090b0219027bdc41f0b3a12642194f338e261ccc22044f188523cca277c4ef0a4213c22d7c62b0b5e162a7bcc49b08653cd62d784ad1e693a662138e989eef0d041d04f758b8e13342214f739ede01643b78f7181161ad63aa86b486bb176c036844a86b70d6c1d4835c9e4707a479143a183d60e82772c6f70d8b1dec36246cf8016001c0b943a18b7e0184110433583d603e40c183390442055c37c87710d9d0cc619a83a106613b6e03c8eda9bbb101c772417b8b4e17a20bbc17b002605da4d1ce4b1bf20c6c6ee464983e20114108437593460dd459d46458c9215cc3224ea1803203047504f6f8b7a179a7b6c5b3042d3dae254852a9ed318ac3214f6781c6008a7b2c3ff06a93d8e2c480228ae315bc2b8861e8d2f1a5c3b541ff83d200c414f81fe9ec3153c29546678cde1a32331c6630af6199a081c1c1020614aa7adc1231eb508e60f985dd04713d7e1fc8eec8f331e74388c39d0e3e1c423c0c3450f321c163c087049ebb175433f86609eb714f473e41e5880a07920e9c1bf03a51dd63c287749eb307d414580229e7b016479e4f579d0e0e2c09c4f55867608827a9c3f908253d4635786978d2e1cb42204f4f8b96110621084409e9b108403284429e97015c0328d969e930c041de4f47874a0edc1524f4583e617642c54f439d2a1aba7a0c0890dd71bac79fc7850d611c063bd87009e7b108422080891e771cb43c186ae9e730a241634f3789421e343a0c7810e813cd62138f33808210ea798c58b0ce218bc2954f2f8b9a17aa3c4c7890d4f1a9c3ac855c8863107c2184f2d8f061cb2795cf2b1c0608f46f94f2b84aa09246f64f2983d207fa793c069012d3c962e685e88c5b19c4316852a9e470c542ca803504013c862c984590bcd3c7e0f580610672087c379c3770de61e0c38346858ab210243424e9b88023a6a34dc1bd07da05240ec449d8ebe1d8438d41e38382078a20ec3fd0d09050e0dd855d093a072209ec13d0016050a20dc1f1007e16c419282710429027e20e839f0835027604f800701391a66002869b0d313c762af867d1e371e4c3ab46d38f021b4a78cc4070d0d3c5e0f9834904da08da78ac59503fd3c162148f049b7f11e46df4f138ba608da15fc0ab057e03ba788c4290ba2112a787c30106ad1a1e33786869e1b109c21d4f0b884e07c402680229e1314ec29546c99e12179a271c7850d9111de23b84e30a55308e6118c210a553c26783876c8e531d543944f078f0a1baa782c4dd089503f607e83bc8e8f03ec0248329027d1bc626d86648d4b1a9437840ad838a02b236fc7470dbd3c0e23d847905991ab6373855f0d5a1d8a77acef50dbd3c0630582cc9dff19bc11c85d90bba1a1a77ec5dd046d3bee0f982389df303ec0b94ef787be074277ac7950ead3bce099812300453bc608f812d00453bbe2c086429ddb0a2416641d18a7a0742775c53b09713ba676b855e9dcf0e2c76041e58aae070407681e49dab06fc76a4ee58cde155430e86849dc707cc2ef82389dc31c9435ec77b0d793b4e0df8ed28e4f046439386cb8ee21b2a76fc62b0c813b763c287229db7177c11b47438f2a1d0a76cc6d70eb13b5e74787588e8f1e543c347458ec21d1a354c6a90e893b5629f8ed387b2074a768c7290eaa1bba767c3d71d691b6e29f86da9d9b1c8c3c2876c9d970a241644ec98b9e17a22f9c2890c0e081c15345f18be215bc2f94ec78d561e3a762c0af0bfa3ad2761c5d50cc13aae1e78eaa9d830f5c2094ebf8716104a75ec3871d093aee1af83b105a13ae606381d29d6f07d40fb83bc9d6b0a241554e9f8cd63a7a752cea508193ace38b86d78f161b5a081c10303c51c0e3c587029d6310ac29547b98f7a1ee40114eaf819208341564ead820e18cc25d4eab8a72180c33b4ea986020a241ed83bc9d4f06ec29c81c89d4b3a3c38b4ea387ba049c73e4ea183a6073c1ee813e9d3f14e433a4e9d825e06e274dc1c102c2078a74cc5af08753a5e3748e958f061bca38ec6ad0e393a4e07d80229d2307040f24e8f8f161e22746c7151d171e5436f4e898f361b963b086e48f271e543c94e87870a3a161ea84129d070f6c15346db837e032c1ef81d28d571aac36d41d1837e04a40e84e818b0215e40e081e302c639fe0b086649cfb06fc0e84563837614cc1e281c88ac306f42a383e703b114462b185110ac1) (q (ReplayFast.packedGroup 6 0x35866f58d8900c235826f5c05500ae01646f54f3b80ae11542e5808b1e76110a819c5a11fe940c602980f5010d3a4e0378e92a05f172c10f502d9fea03dc7a0408d8d6a0232815c0711f9540a601580f71e82405a813c193204b03dc0464f15893e3c5277fc4c3066e3bfa3bec0710ef9408e2df85e69fc700a422d8fe2a04301141094315862a07f226cc5b309b1407e3758200a01b01248064f978b423e5a80ec5531d21406e03a8349046d406602485b10652085280bc5951fe940560138f3ca02717e41494faf804e014c7d744d9809a3c3226ac4d909aa14aa808c04d1fbd12d602584b4a01f00b479e4fdf84d23f7a7bfc5c51efd403613985a906460852805c5c50ea9401618b9004a01316942f450078b4210c2802c59f0401400e1808358a003171410f4fff8d961be22f7c5d30bdd3ff603a8fde9ff7177c11a4ff98d2a1ae405e4ff783463c9a3c2c05d0f093fd601882991e513fce01b831504013fc626184449fdf018419c82208f0b028407987849fdb16c410a4feb8ba217ba7f4c15d02093f9e2d482129ec312347b04fe580ca172c7bf4fe3893610ca7f0cf810dd13f7e2e985a9046e08d410a8ea904253f762d982149fb716cc10946c980d2068404a425984b216543644fd98aae078a558c36106b60ce45584fd7824e0f7429f8e7c9f2f00e42198201092e3e5a7eac5bf049e087a7e9c6930d12103c3434fd18b96019415c86fc9f9f25444a98fcd89ee252a7e5c2c50bb23bea3bec2c50ef93eb6011816b01dd1cbe0318fac86a30e04209405f80be0d4415d872e9f930c041954fc789fa25427e2c2910b1502a62fc80a905253f0e1fe84189dc316640508033053a02f477084309f8312dc09f4fab8b9a3eaa7dfc53f1c9d3eae2d185ea9f4f100c1de4fa58dae158a1a3c34702f10c8603083209f1f0c9c25b4f819e5a3c8a7bcc5bd0882164c7c04f758ab23a427b9c5930bcd16be2fb85ae9e2b16742194eff8442170c2214e57856e087a34ec69d01bd1e1615b87849c9f0f6473e494787f6077a49bc93702aa251a3c1c7831cae0924727469d8d8a1a7225ac4b51d313b960368f109d7715640f34ca39942328c2954eb987fe3aea755c55703c1394e02e82b70b7e087a3cac5c31ed91e2e02f878a8dfb1bf4791478b9e46172c15b86fc8f0b037c772821e8dfb1ccc37e821e8f07097c1228e528efb176411a477b8aae102474847738d9600123b8c5df0895050e29981428ed3115c7b9476780ca3e9a3b0c1f31dfd1d7e0298faa8eab015c7c7456780c2159a2d7c4270b5d1d4e2108f748e9301943a4475183d23c520e4c1bb0391076e0de81da8e9f14fc75c41fd83d207f2100c1e90401072e0dd81ca885f107c2174435883e10d20ecc1bd03b1075e0de81d6843707ac10d44438842110a10fc1eb043d08760f5821c8cf719b433d474d8cd63aaa33ac66b0ce9111621084448cef19ac33b467d8cda19f238fc4591ef11b9e38f86e68dbb1c7c36e47378ec21cda389c7610ebd1a8e38986a28d6f1c4c35b46a18eaa1a82398c7550e611afe3aa86be8e6b1dcc39a470f8f161c3a34fc78b0d3d1ce63ca873889171dc4245474b8ee21df2386c77b0e191aee3c286ba8dff1e0c37f46958f061a522b6c7690ad91cf63b3856c8a2f1d4c28b473b8e9e145a39cc74b0a2d1cde3a885168e1f1d3428b448b8e7a122a232c73b08c91c3639c84648dff1cdc232439d8e1e0e7234fc70d07390a1e37f8286800b1a7c002469d8d3a001234ac69500091a8635080048d471a8c0024f7d8b563df27c8c1bf1f490d4602f83509edb01947c84f4f83e23db20ffc59b03fd3c8e0328f4e84b309647914ec187f23b0220ec66f08393c1603b8f04857f01c415f410583860412318c6710c610a4e0fa82928d0319bc34046838cde1a0a11ac1f3046908ce0f98232839b06fc0e641cf837e073a0eac1bf03a9085e0f88216842b07c410a421383e2084a118c1f3046117ee33985fa889710a4225430b83ee0c2a108c1f1042107860e081e083cf07040f341df8382077a74fc3d31d3d0d4e03a83529e33155478c477f8bb61dfa78bc0751e2d1a1633786849dc701e47714fbd87620eac1ab4ecd82b2008a157c4591d990aa615483a3055d3eee05080de9ef300dc7bc435d8852136c1ae4ea987fe3aa27cbc30d027d1bf638986fc8643093419046d18c5213341a086d09e6716f47994f898b7a1a5a766c0371e423b347bc4efd849a3e22368c1570ca23e5c368435383e60d4c77e4fb983e60d2c2ee82329d4314fc7504f9583e63e527dbc7590e7f1e2c39f4fb5861a04627bcc41f0b263de27d6c4211f593dae2598f6a9f6707ac15e821e8867107c2194fb18b22179a110c1eb04410c860f585bf06413ebe07880889db707cc76d418f8052063c04540e581ca008a7d6c4c708853dfe0f58f7e9db70d2476d4fab8b7e3e3a7ccc0f701113e562ee8f949e33187478c44e59e86021a270c4e509c13c7603b8f9889031204295477f885201dc273844a866b018419a47798a8a3c723b2c4ff1381000e2e085f50ca21de43bf87850e261d94368856d0006055a360c7830d813ea62d3843a8eef1bf431d87130eed10ee257843a8e171e54385839c9f1f07ac1238f8e9f4f131c7d3443f8d6e1c4c3998421087d3e9e210824b0b963e9c3a4c3391f21) (ReplayFast.packedGroup 6 0x5d601390251f5e02240bf8c1700aa05d4601471f8c4a342a193cbb90502067401381c503863c2c1308327055e164c23f847918263ebc3588edd08610c9e5dc8281033a03dc193419d838a070c7858bef0c4a2fec016819c85032ee4312828117d62fec015819d88f22fcc0ce8ca68b77119c5f7419d88fe0672140c6251772098401380f7050211e46474281906609842f185250a3e14a465190290c4a015c02980551a1632cc6098c570efa3f2c1a48280864f009c653419d81ea03dc5f1405f814203cc02f404f809e067463b42af88f233920cec4670049050602c8442809f0504130804f0d621ad476e876f1f1e3c82027c14104c2409c2c9804f1dba1db43128f21216a3dbc2df819d055e2fcc6858d1119663ebc1a5902b18250abe23c847b17f63ebc610419d99b611e4667404f84c200b42c9842d0e3e10cc7bd849718e2067407b9025011205fc0278057037e33147ce8c32809f067407b808900b240940c4817f038607140f982af04ca0c9c61e804f21710c9e0df81c10b7506760df8be517fe0c9c09e817f033a022c02a8be6855f06fc0e080f7204a02240bf818900b20abc2ddcef9027a0c9c63242af987a3b6c6154141a04e2ebc5e18033028208ec12a8249177a2efc157871f1ef62ecc80c8bd8855f3e545ee85bb0e423cb43128bd50bb2406c5da872f216d05060a085bb0b7e2f745df8f9504ca2ef480b86ef0e523e3a0a0c0330b26070c0df85e7055e1db45d98edd1e0e10cc7bd9033092e2f645de832700920502813c593038606fc12f90270bce0abc3b6876f1dba3c1c35a90ab175e2ecc019903308663dec5de849717b201241948140a04f097c2dc85bd21761ac481390ab216d42ee76e8f8ea17310a401150ab805a064c81290aaa04f2f548138bfa9f1f16f42dc85931f1e2f5485bc47917913e3e01684308277070c0df851f0a5204ec7c7813882eb070c0e084dd02e942d62dd85e69ec7070c0e285871ec542c602c8257216142ce12590b18326022a7c3c1c3038a3e1a857c5a30bd142b62d385ee9dc31bac0434d239a4607fa653c261106500960128c8a906301540c080868f5f028407980bc804b1ebc0128bb90a3e010423a410998fa113c643402597d220c43d78ca7215a0094313847f1835009602c842101ee0a7401280a10c4e3b84676804d0096329462081e904a607fc37486ed0dde1a5435e86b5017604240434ee181ee114477050ad88f2189c6814d238dde1ad4812417b8b9a05ea653c8310b9a147c0bd847497f300fc6354bd18a8e421a418c623191d1ebe28f81c503862f443d783a5076e0aac0e183ad038a2fe441882c903e62124011483197f220c468381c30a4a071461181f3004610a42424bf9994e42b45fc4ca785320a746534c2398460aec15b8cc09847149428f852918160ae46114d07838a070407747af8386147c0e287af17a33c2c23a47af875a0e941db82ab216211fc1638bd10386147c0e28d070f5e42ba683cbed17c62fac15b829b10611ebe1d683a5076e0aac858847f058e2f4414e883105ca1eba678c1c3038a084c0f88575004532f61f3840c983f307c12a82491939307e652823d19712f461d283b70556070c0e28bd100462fe40f88ca7053211fc3d780f3183d2f461d283b7055642c465e8bf9084e10a46788d070066172c0328bd1194e0a642d0823d1e521ba474a8e5708fe307a5e8ccbd0852341c2e5842719e200cc2ba8213047642cc691827517a203dc2288f3ca16708ec65e84291a0e01942e5842719e2113c8598731088142ce03285cb038a070437d8e53043e307c15880eea163070c28f81c503e642be011842708e920ce2de8f3c9063070c0e288331062008a856c29b17d542ae045903100b22f8c23d8bf2a153052c0eb4505898a14142e350a789fe252238cc7050e3142960fa81f3058d428e2999044a143151433681bb0a661c3a84fc4ef09e61234287509d851e0b3284dc4010aa605c40f146478af615bc32350998a6641fa0f0c55302c6078284bc55302c6078a84ac40102de077a849c53320fe424676c855ca11f14cc83f908d9db2157a845cef50a21422606381d4a10f076c842cef50ab941ce2839072a1071e4c74583f520d2076c30580cf090942062a78484a0ff0f3c05b81caa0fb15142a38a7c894b122427c84a4a0f7049c19850798a9e112424242cf8c3a0b2e16783ab05953e460948f90a0ef1874347435b84460d6a83acb4306c62d82839c12909713ef61118fbd05911cde39b905e846717741195071892a0412837c3f91d7d41b61ea8387082d419603882308f1b41943c6506b8c1e41a61fa854d0cf9411e08390469df30d2403a8ef89e03033c780441d8aaa1072833c225004541963a084a4a0c708b47b2506187d219ea1a8c3f706a1417e1e686390ce91d163a284d0a0bb0dfc209505b8ba617a282cc60f0cf91cde39b878ea0af192c0a2835aa0ab1764119505380e20b32828c7930cf9413e2488104a09b0f4c29c85fd0ced412e1eb903ca093123427550478c660cba822c10f0391410e20983ab054d410609a8e7ca07f1cdc3cd44a18e82128281ec3f9083140ee1fc82cc894f129c29550398c9e19ea3a2c7450f3540de1fb83791d0908460248210a06b051432583589bd7088c1634d6187ee0e0420b4d5f9bd6358403280631abd))) (q (ReplayFast.packedGroup 6 0x542d681eb002e01f40a2875300f634ac2ec8f4501b60ac40f4c5f70c3e1954329893701b9036e645875f00a2067401380890d5e1b047dd401583d60094028804f033a322c1db83ad03823d1c157882301121ac43578f071e5a08ac210801505620b1c1168075044a036c6528bf5183631740f4902d0532028434c8565147a054422140db8842013c0128051033a0abc04486af0d823cb42de844304be30245f58c4d0142036c0a8815510521a5212fc04f004a01440ce85bd191640a480785ba8457340c28f87511941005612f804f033a0abc64581eb104620cc012807d04fa08ac03a804f00a206741578c8b03d6208c04486af1e5a1ac47838015194a2fd460d8c5d206640b402f875319da167c6928d2b0b5e34a23f9c45d0fe51d7e22b845108ce33b212fc04f033a24047a3804f05b223fa0f5c07d004a01e40f5827d075a01cc1db82c700a20674645847908ce097c65c8c9d17da1d7c657425f804a014412f8d2519522fec67a875f88ba40a212fc2af1e8e0094028804f1efe1bec35a808917920af454a8bc508ba2f720f5c02500e601e403b8051009e01f412f827f08f206740f5875f1842189460d475f96d21abc74a87f10ebe402c69247f19972189466041eb833a322c2338505179207ac22e87f1195e314c5da875f18721bec35a883083d72f242828bf518ba32e45ea8ced0142116c0f54bc99836117460741eb83d6345c3578bb5106231025b4cfaf17d11dce774867684bf00940398079033a097c23c8c2284bf0eb40128073076e01e4163804f12010676645823b1856097c3b98b690936009403c823b1856097c5b4849b004a1dcc038819c96d309841298ca4833b097c29284850bee30ac11d83b30a521dcc0ce826104a6340c60d8ca500b203d42d6849b004a2fd400b8007004e02847a2821504260c9414a86311f720ac406f86c30d761eba0cec2610339126e022849a8ee30edc1d68fb920a63e522f7c4c916d1097e12f8bb8893716b4151821284bf126c636806b04be08ec0128be517b1126e12f824518e1097e11d85250a52305c0bf81a7035a068460f8c3303e63e545e484ed0bde1dc412f8c4b18fa320c6188c77192a018c24d45ef8b4617ba619c7ab185708ec2f84c1f8476019c035806d0f56149460f409b8076026a5f2c2a317c9307e7d58484982f08ec04e4c0b8e46063a601c2731fd52ffe12382b7030e0ce48188f4304352fe674b8f2897df00ec04c4be7838607140f98079004515ae7a08f28843f0c8c25d41eb83d61b0474a821f0436036c2b5814f0d292a7e2a681da953314e41e98676904f3a342064823990e117422b87f388ce33923f8c45d08be33a23dcc0791ff51eae643824918d91dce123826119711d9e1aa824506722a7a103c7730231055e22a8766821306242638f3a809f00945f480f301ee301c0338bb8804b0094027846702ae0edc1d28109054a081c102860503e209d47c38f630b1610a43d58025009e119c0ab83a5076e042415282051f0e081c0f88f630c0a162c214827104ea0eb4209882b05f221ea084c025009e119c0ab81c3075a071408481f10b5a00fc13a8217004610a43dc8e87105621ec17688408f7310a423387ab8386071441587b8821300942338c77009e0094233815704762fa43d583b7075a00cc635829920661bb435e87af02111eae6358c77007216845f390328213301c683847f08f60b2413781088bdb104c193425f8bda097c227845919fd17b66728ced08a633a212fcbff1a05055e2f683b7074a0eb40ab81f103e60a9460f882304be0a643d58d0708fe0b223d5c1f317da0eb48528be3056e209a12fc1bf0fe207c45f580b70f51055e3d583a5076e013c12f803f054a2fbc2f68bf917d231dc14c8a99021211e40ab47ab809e097c01f8bef04aa31aa12fcbef009e070c0e280230f56097c12a8249012a15d43f948258932228a3f9cf8718d631b4638821506fa08da3d5c5750fe6085441287aa9057042463b4825809e0eb404a82f910551fce0df87f3076e0e94152882517d202dc3d54bff889a345a5f7cc870bdb00941db8525075a168c2f685cd0ba617441648d0709092f9e768843097cb00fc6784bdd97ea0a646524bc5978a2fba5eccc6b04a231c228fc5250a3e14a45f9829919452f5660d82b719712f260e181c5084e01040114bc58532327a5e1c3b7075a07140e080ef09060b22415cebd105520960e181c5104620940114bbf9dc20c525dec0891e863dfa272c05709ca3dfa5dac1c3037e012419181ab0271067612e8cd4809f013c0ce8c8697672fb46608cb300be302a38fcf870bd11416013802d17dd126e24d8504833b067401285a3076e0eb438f905b05912ebe63b845118f91c7e0ce80250b46341c38f87298ba217a238fc52509090c9e19382e305b22452193c327121d1b367778608864f0bbc490419d804a0a040ce42af8056009c5f542818b463c920cec04f190d05d623f82c6809f0094027815708ce11e40ba845d08ae0aba0bacbc9089e2f120abc625191d013e5dc82610502067401380f7064e013c419871e809f0c9c5dc804f050206740e281c303e210a4011804901ee09841db83ad08f63c0c0ba86af1d2a1b3439486251842014c3af8cc10bbe1dc478284c31842310c630875f01f206046608157066e3bea394c6251a39) (q (ReplayFast.packedGroup 6 0x18867188e330c4238ba7bac5cf0cca15cc2f54e559cce363c12b8e549e0b155c0f18f051d213dc61ed820d02620caa7b3c2f917053d9603481789d130a241638ecb019e182c7448a9e846f0b3416385d900d608da657c60f195e3a267449068989714f46254f6381960a921a2c14906893d460a281e2993b14f464e4f4f87c60dac2064c6d9d4e3a7c0838c6c9e8f1a4c70847618ab210243b04f43878e19d27a0c65d0d0d199e3338c9a9e7b2ca46578a889e430ea41818f1581d23a42785c12f06613c160ac80e89e070a442fd4f0188fe3a4277ecb291512345c5d04ef984120caa779c20906613bbe095832a8f3b31843ce4eed8cf63b9674481d89dc319ec81a81d89db7146c23a4ed183ee333a766d0691e022a7a75dcec70d81335630e8cd48a5b14b47514ea18ce60a341de4caf8a9a32ba72bc15f1d99394e03380989bd7032c0e64d2b82b2413a074c0e91ecd34a629c86769a4b0bf43854d1187e2076a072c0eb01c9039e29c83d31a220722070c0e701c1347609890889a2f03541f88c5c9a233b1c74f423580ea08d2685c5591d35341e320832e8243048409880229a070ec41644cff82c22da267ac33117ba12f22fbc5f7054d1d863b080711ee933c605786c099db2c046208a3499d314b47584cc187620e8c1db8cc099cb0ec41d1832c81c303840114cdb865a0cbc024821299ab101c0768eec999f0c0c0114c6d8c660cca32dc65b18d93316090802299730b2465c82cc99833adc7e283bc997301c411b4cb3880e3bb2657c0d503b532a62b9856f0cc930f661e8332994f2b1403f89c8994b209c34d462f8c5e162a118c06b0461328e0558292993f15642048686993b04d40ea4c838c32162a636c6550b152f1629e8bc498cb0a342fd4c618e3a103262ec54b03b5315e30985fa98a710041de4be987ba2fa2626c1550a960762625c3db026a032c0ea4c438a7241fa620c74d0a723b1c83f4c3d87620ab261cc3dd1cf930ce129902c8ef319b43bc471f97aa1c7a272c24709c92ffe02b8bfe9863015c8594c2b88aa42c2611c2691ff930862278f78983f00247504be387e64162292cbe30a49306e2c890b480bf167c02f4c17891a41ca607c54b215120c60148830868f0f2c8224315806a0c52080c101068d302602e8e5689171094245428783da0a1a386c4230e19119621184648dff108c37f4c0783063bf233dc54d0cf515261f785488d830f4c3604bef80da2fba5fdc039200d2fd6032902e97e714d482f4bed8ba23d525f5c0371e292fa629e904097cf0924729474f837e1d3a5f2c3d903a12da62ab8b68854716b41514be388522f9a5eec04d1fb52f660268f4e8e3f1564342871f1d3617543324bd587f6425a5e4c4070c32089c7654bc59cfa074c0538ef28cf70fd433d4bc387a614e436b8e8f0392411c74f4bbd8a6a04441e981c8976b088c7b245498a9240e25d9c53720fd2ebe2a68e8b0f26076419e867a96d3101407681e6926f15142ae49238eae1572419c6931bb920a634986849047150c299855c8fe70f740e84207814200bc10347f18a96052c0ec476989fa14423afc5470cda157c3bc87570c163a2c7af80cf03b51d4e2ae87519e3619ea394c3ff1bd51c7e2ac84090d051bf624e855e8d8314e40e5423980e208e234cc4091d750a8e02282a3042d11c6238852a8bdb00ac2ca87688b77015c7ea45af9dba3c1c7cb44f19dca153c2d384f10a5314ec246852a886700e42d084328a4b169c03c8f0d1e220e9629d8f60855f01a407d819b02f107a60e181c503d10a0626d866280bf0c6c10040158b7600540368528802b00545dc805f19160edc1d6846708de16bc012806b00ce0b1c1408067180d0a06035882b18da0adc491419d80ca149202fcc8b0b46416c6458281033a0edc1d682c9055e16ec0338c2300be17b402783b7074a243c4808275054917b602783a5075a0a542f882770bd916ee00a8bb88a3f00e42d08f28855f322c28f8c8b0b461c7a00acc8b002a0abc2338bae8b5f11bc027450580e62f0a00acc8b002a168c3948c7d191616bc233846f0a0916be645846f191600541408059033a013c04486af1d2a168c2d7905b087a2ecc611902e8b5f016402780890d5e3a540128071191e3dfc636456584be06347b886ee8a53017c01245258b961bf228fc0070a4a42bc2e68485076e0eb41648d06855f00542e890af1915097e2d08ff2845308a4464811111b908a608b8113118107ae2e890ae83d307c4022802281bb03d40444015802a017e2378c8a802b009400a807100be1fc40ce8025002a01c402f8c8b03d6208c06e81e9004e18945fd41e9804a0144027819d01121abc74a8fd5057206742df804f1e7a342a06ec02500a2013c5fa8cb91a4a009c5de405f88fe00560f5802500a2005c027819d191600542d6805f1a06304c5f980a1004e1fcc7d786b10d5e1aec74a86c11ca632cc03a8c5701ba037c15882bb1a1617dc2ec8f4504be08a402885250a5207a4279893684bf322c2d68025000e013c10982950179017e0128051009e067402f84570b7a40542de8457033a2f8c7a88b688457164c218405f804a0144027819d19162fd460d80270ebe02243578e9500be317403a8cb901b7172c3aa405f9916306c5fa80250ebe017c69285f7009e01440ce802701121abc3608f2d0142) (ReplayFast.packedGroup 6 0x160454d439d873a38f22c0c23b05061b6c38c840b0b01073e06381ce82e305c45b44a35878e19da42fca8b1655057e074815f00451c162ed8f308dc7044c25243458dc61c1417f836706891c66141871910be2e0a457c3ff04460fd42a68bb519720d5a42fc85f2096405242fcba705060f6481e828314aa180c81c8e428e331b6c2c0834387b20fec64d830b8aae06fc75b853f0e9e040c78a42c585fe0f8c8228719068508161028ea685073d9c6768283202a41745628a3520be0ff41eb8a0106162d44431885f14ce2cd48208e8b189a17cc5a48f190c3a194c7af82c51d950c2e82f83fd07ae2e9c2f98bc9051219bc50090411d1622bc3c786ab0d8202bc0278eb5054a3adc1de8605040a0c2c79e858a915f0f2c69485fd151222cc4578b6f18ae31342c58ba10ca63c6282fc3fd21494176676901519aa0a0a1acc5fd055105960b283589d9b15542c5865b0c2e1a1a189d0b30daa3a2c1894ea781920a92141cba9158a33b41418ea71d9a2804544905d169e28048338a8907ea1a3464c866717060f0420687150e2e1e4c36b8a350a6e417a833cb8320ce2dba82ec22307fe3a2280cc22307fe3b2a3cec3e90f39393672690970cc5320e6418b6e9c9b425c6418e4c9e7b0c2480c4dc39b8603d46bd4ecd83ca0a0a162c289044e0b142c586050bf50c26338830907790c2e2c3802106153ae674587931d993a9e6768283151b1a24825457b87ee4172141d08919da2ca475c82e1146a2e9c5c183d707962a342bd86c11d4e02bc1418f3ca0bf2dbc5cc854920bd422684490b796520b845c14a29822628a2859c5371d8e2fca858c371201e0d1a630cefd18c142be0f881f304f53c0623f81de9c8f10043078e470aae3c02855c20501920aa2844c68921113afe1fd8ebea153053436650a587ae4172844cced20e70fec836c3d70831419e1b18b4ea0c7197478c505f874a2e827a0c4031e81416e1fb837f0829416622e85e6a0a717442c54eb994022d3a681c2231d7133b66768ba68583088c39482cb07620b021add0530e51075e0eb814506b62ed433f8d02a0a70ec45da4efd87a6414a3c0c30717690b0e248848f061502ae16180aa8d9b0fbc32787810a911a8e08581150d4516ae2d586cc842b16a410a46e585123b143cb86e11d9915ee36a8e8b1e790e762d285eb0af6190a189cefd074a2e62141c3d30a7206ec33586e10dca3a3c33b8e9f0bfa0c4c15582830739414e36b8e8f1d4e0c6474f4537879614dc08b81c8a08f1c5c822c3e308193b161e985390dae3a3c7624ecd87ea3b32626c3ed189941061e985390daa1e1c762c6c11d8a19da81ac6d703913f760268fdc9ddf169432140958016004c04a4045808a3fb2641c64f1741184e3098c82803b007400780cc84130824777502f8a9a0fd40ec4baf87ea2eba54fc3f5153d3c9e29d84748427084c01f832a940340d4793838514022a6a793d041205e1a4c6ee90148d9f1b3c7935041a05e0f5480a8407082540e62378ed4a05f40bc81aca010b0140be80a83d507f240b63448416a0531a248364d8f849a363a813c55901da2da430e8f1920431dfc2424aed851e0304056458185f20bc457645798b0215e4332479d8f3a19f2160c67f0581406e2a8868697570f7464e81351755084e1958f210425406607282c7015a419a809c5ad0c110b0616083568c37185430d858a859b1e4c166860b20d10b3633683ed037a3a2c3c98a9f067e033c3858283059905ae0b7816b00450cfe1f7854d0cf60cfc0ec4a9b85ee0bc454d4999a0322662055c0ab2025347629f83dd1a393be624a852a82630f740988ef89e2b155c7588f14998b1b8c369819698732fa41ee81bf0a7e3f5c3a78c1f198a30e2657c1bf0a7e3ac25d5cf2120420caa545ca8d175632bc5454f3d9e7a2ea2770c54d07ea3a2c3c98ee09e430cac2d8832e98a7155c7904ad58602314a52aca5515a93bce0958ef282e701bc0b9501980fe2a9a80bc3fb1d2140561728b289fd7176c3304b038aae3a6a363c6c7023129565818e3114a92a361f883f315192ace5598feb1ad13e562e68f94a01f3acc206500b85120a9a803c537200d2ae617c82f71571057e0af8eaaa00f04440e4422f815a186c011822f05a13ff60b2906292ef25dc4cc4ffb87f6105a776c5d90c3d32e632581451dd9280617c8cb914020fe45c14ff3817e02b27f5c261048e3992500c2f9197228041fe8b829fb703a47554f8f87a63a9a500c2f917063e3c7c349df940238c44ef4f878d12027a772c3f50a9a3b948344cb99ece0f6c7c38fdb08320de41c28feb05121a242eec61d1e32177465c4feb87b610647c38ecb0c3a1a22744c3f51d113f6e7608f869fab0c041aa4f8785f23e1c5c14c6d87a631b27ddc06900ce077a7c7c3851f1e3eea7e5c5571f8b078c0378e909f5f0f6c09880c50399026e04a809b007a07327c3cf87070a3ebc7ddc2f7154d3ebe7c383851f1d3e7633786889f2f03a40ef4f958b9e1a1a7c7c2dd15893e1e17c83db08262e0a7bcc03b012d2dc62e78660962b019c04c8009801203ba538c5070365272e5388b1492ef25dc65789ca8a97152c1fa854902aa3b92538ca7116e238c61f88cae9bdb38c412b824b1bd938c66b3823f1ac92ace559824d049635c2559ce0304c6359a1f5caa71566291c56483eb195d)))) (q (q (ReplayFast.packedGroup 6 0x30720bac6730ce207c40ba84290b1e16cc2c585d70c4e3dce3128d3188ce34c22c7c4290ce619c40f8858f0b1616dc2eb8f731a67189467b4cbf8c4a34c22c7c5ad0b62163c2df8627197d163e3138fb11a6505d61dc83af217a163c0ba8f8d19a232b423f878b181942d62de85bf19693e36339866f1f1a175430f4f8d8cde42d47c686891a813e3619d90230b263e3467350b5996a428c658458f8ce619c40f884270b66162c2db85d50b1e189c2338cbe8b1f42fc2c7862719b23e7c2338d0899b3119c720458f99c242d42c78cd8a17f189c7d88d1b1e6a119c69950bda17a189468650bd8c4a189c69890a308ce33da66cc46719b1346e2338d1aa17734146778451179d42e62c9859119f142de2e5823d18123a5c28f50a985363ca2852c06b007e099c04c50a38b26113c7b74f9987b2073213ec5cd0bb209f27a6c063099a1112789c60f0ef1361e06a8d869cab0f4430187729b0f151c2988b349a0f151c3b94cc587ae3b123bac3ff1a0d1c2636b8e8f0e26050e0a18e9e8e0f04447c78ed9214515a60a4869b06ce3312022c3250089159e034803d1e250dde19c83770e0e15a474a85668ad31c2438387751d2a15a237bcc090f5e1af437b46f38de63db211fce55049608fc6c34dfb804e091c7cc4def80ae091c044463b8b963d322b4c63b0ad23fba6b4cdef1bf609046b450a389ee208a844c5470abe3c6c33d47518a8a1d42843c14907da34a261ec3db040630f276bc5390ab63b5c74f508585fe42a2841c3fd0d113eee29988e48f3313ec28842858cda0a143cc8be28f1b2fcc31c878c8bdb0f2c0e4425b84b617b2615c02b1855307e0df8c1e9de70f147dd46c987061b22695c3891de5315e08f8d2a85230a4462b405f806a017a781c3cb2145185630a8f028ebf0fd43af506d8a9a420a558c14515613eb60378fac8da3019436847738a621dca807c3c5201d0c260e18308a0cf15145484fc78a8a3f1c2ae505f931613f457e505d87a219d2828c3cf03953eee1e78fbaa01f403c0e54303823a0c0a820c531207b14cc51b4b4981aa2d2281cc5450a8e23f280ac3e70fe11d4e2a383f50ea5344606a8d109ff7153c2754deb8a421212225c077089536a66f5855e8bbf177c2c54d498eb2157a6a1cd431a9203dc6d44fe9939e140c5ca4fd5879e07223a8c7510abd3f1e828875691d707c44754fc387d21de27a9c3d51ea53eee1e98af0993b0f7464e4aab87ea2aaa78acf1512912b560e08ad49f4f048473e4f6597861d625dac5450abd23b621585870afa198427948eb83ea0a9a16ecbb505ba0bcc47642dd85ba23aa7a8c5fd00290c0e24a83029e7b3cf44f882e113d93cf617682d713f53cc636b87590a2125168538f1512893c86298852f16f53b463278b7e9d6b2e9427b8b9c9d3715143a94d8b87ba3b44197832d03e204826c0ce9b1b1608f46c04e9b84a6091c72843c3878632f2332c555081219940f149cb83e23ad2332c5550812327c84b8e9b0cca272a78ac50311a10c0e1818fe89df718fc19648ed91da0b9c5da4a95952a3bd627e8503171912ae7e388d0894f12ac25346658b1215fc3324a2d8a6214cc2978a2c9d6b07cc13c4e4d86c210321b4ca7906d229226a1c0f501e6350a1e1c3c507860f1c4fb4e4780da390e01f80989bd73bd40ec4d298a8e42140ec4d078cb61a1a676c66f06023e9a508cae3126a424c5084ccf92fa140c55f4a6794ce271c27b89c096572cac5bf4cb9823a04ac0724b8b8a02140c5c54a3d80de01c47ea42dd85da28f216dc2db05b92a861ee81bf1d6e333c1de4a55a14e252a482c5470abd0b7652a82dd120a2a5a52acacf15420ba449042db94aa0b6a653c9790a022a0260bca8709ee2a025e4c54707ce2cd25daca4314a20ba44794b8396f213fc5bb436986d229ca5b7c9b30a022de25a8c82703b52d261f88bd0920b0b4c16b8904966b1ab40ed4b2b89ee2de255cc8f91537151c1f39086952b271c27d89ba8c570cbc3158a8b9e42341a544c7130a21299e27e8501172d0b6e16d890f05ce240252ac2ed05c20bcc54a44618a06020423049df85c20bb456b42db85aa0b6c47f49cb82c63c142c3857d0cc90b7616e82d3122919261e986d71d1e1b0469480af06b10a0e12189528423192410881cc84870a0c1218ddd216e0f647e14999825207521a2c3ed068925de2d886428acb14f460b434f805a159215fc2bf069d00260338009012d05ce03a8efa803300640b9485f818a04940e640ef87fa41b204ac0951ec9006600c801301dd18be758862f0a551e062f4827a85070bdc141471981d60b2a372c38b013d073e29f8125039d1b260ad87808b03155c7a843eb87be37aa121c24317510c4e1eb83f90dc9090e5008b4f0486160455c42438e320f5c500824306262f948258d6107d625dc322885f1c9618e45cc43eb8b023fec70889cb06ca0faa189c7192096090c38c83d706261b244bbc38107f639345b743138506105c6b08e1107f60d944e542438e32412c12183130d932ca41cece3115110c4e2c0871907ae28047fd8a550722391c4cc42438e32412c121885f193632644ef8b290a720fcc189834712ed090e141871907ae160450083fb082e090c6538d7a84870e447ec83490d92381c01e803f134637e4121839c94ab0fec6bd8fbb013528a60878a288e33) (q (ReplayFast.packedGroup 6 0x15c7bf8be71f1a34c42eb8cd918363e3433885e108fe3094192c32512ed0c861918bd8833f023c1398c88828311a40a0419d833a11a45fb419d87720e9c057814188ce0aaa047c5e31912176c639808f00020e9c29183af076a149c0f885a90bde05042e785cd06ae067419d84e908861054190819f13762d841b58b76833f19c41d383b50a0e067c545433b888619bc5b08b95171a193c6a04321a0ea2dda0cec3b5075e0d5c0f885a90bde067426c8321067a344a190c45508860ee41d383b51a423ea4256846708d20cbc1558bd8833b110c2c78d14828307c42d485ef0bb631cc04780010ce619c41d783b51f1a162c0a08cb5033a0c8419d835709d6344a19dc6710cde1a5a0cec6710cde067432f866109be05a43288d00833b32d41d783b506ae344c19d886e8283050422885c3033a0ed41d7835709d6110c665419d847633240ce8fd11a6d170e0a08451047619c4337865f0cc2130c26f8169066e170c65b865183261faa2e1c7950c75050611d86710cde32c42e5865119f6197c33084c309be0cdc1908f6d0b860502328c6511961176e2f18c73011e00040f88bcf0b52176c7c686688bb72f041dc83af076a173c2e6835717be0b242ed8bd68cd317bc5e58bc10ce619c4337858b0cd22f7c34583210d2f137c32f468b8b96019411d86710cde197c77f86608cd32f04328c3af076a192c19d835710e917be33986710852414a2f1c0010bc609fa2dbc48317ad16c622b80591f11133634b8fb0833b19cc337861f0562067219ac47917ad05d622b845d19cd023e1da83af06aa000411d83b90a46149c13f8175066a16dc2e685d1059213cc0478ce1199231a469b83390b61023e6af83af076a0d542f7808f067b0ee41d782c9196a176c686408f87720ebc164866f011e313c661833d099a2c5c3078b6c811f023c19d86fb0e623d342d88c628bdf0ee41d782c9076a0d546568c5119a233741a084cd0e5d163e67e845117c10cd60f883b5075e0d54000827f0b5205d433986711f1a162c21483b5075e0d5419a858f0bde2f7c689845119f517be43a833b068231422c7cbc1196a114465844eb867621d2221c3a7075e19bc2f743358a46149c21484f3076a0ebc1aa866f10de224444d864f19c2332419c8c6886430c845e68d0108a233aa190c321178e11546734321889a116c5e541758ce219bc5b840018ce20ebc33783b504ce09c4000817508860d541908feb066a0ed41d783550a4619bc29384eb0cc50d76669845319a10cd61ae83351f1a17543454335876a0ebc1aa8335089e31546588ccd067232c41dc8671075e19bc76182c90b6233da19ac3b5075e0d5433886251a2a3d746864321888605d4000827104ce08ec1d383af0cde19a42c78321066a34542f7c4130d1d0cd62278c788643148c29384f3007e0e9c1da85b309b23cd424b84af065e085c1f5832119c233246348c47180e34ea190c3a7076a0cbc85a83af06aa0c846568c5119a230dc66f8341099a03e43688b33021e284a190d0b50642313c65a8c35198e0cf4266831916650c8619d832118ce30b462c8591063218a43bb8f6c86430c8437c874b066a13346878c07187d0cd619d833516d62ccc32886351889163e291852709e60ed41d7835509ce163c6808cd1196a316468983390bdd1cbe15c8b12887716cc21d468b8c4a3242334c47904e205d41d383af0cd1110e01f8ff70002110c0ba868b0e5e11643bfc4791a651cbe31284791a3d1a2e1d784431f1a175c1388175074e19a620982af8cde1a2c15745db867616c615c8b16888700040ba85b1088631fa2d8c03f1fed163e22986271a35139e273844f08a633aa273cd0108b2339a221c45319090abe3128d3882eb09d4644400184ea000415781751a090abe0008275217a099c7c08cba82eb000413a823b217a3a541388cd704ce32ec0ba8c5f0ce219bc23d8c1d056e0174604821b011e16dc19b84e71a5905d6030874906723dfc682821b0b1e349a000d0bd1e5a3a54138826704760ebc1da800106aa16c42df8be702ea0abc0308fef1efe303466e8cd30e5e120c66842af8ce2148c337852718a230141578c6908f6316427580650cd23dfc2ea8c62855f316c19d8f9f088505d65f385bf02ea314460282af18d20cec7b68443843a316415c848318c50abe1ae8f2318b105d62df8fef1eee33841ae8f2319a1000611d826704e205d43b68edd000216dc2df82af2169000611d90bd1d2a19c433780010b622f9c11083370efe110c2ed84e789ce19a2221cf2d04763a547bf8221066e19c433784430cd217547918d0c8887130c2218c7e8eff08ec85e8e951efe09c43bf8c0d19ba120c7c08cd08eff08ec85e8e951efe3cb40478c271a6e120c7918d128b63099c63742af876a0ebc13382710efe0d5c214803f0ce619c428e852703e23e342c58cb10b62082c6638beb186a0abc0cd80fb09ba3f02000c23b04ce09c485e81750eda3b7474a86730ce20eec291851d0cde07c400090bf218210a42ed835d09ce1c147c686690b620cdc60c8cb719623dec6634c1997ce087415c90c3183230447bd8c24a18711fc64850c184ce31fc0328c6ea17f099c13890bf18de31cc19d8c96a17f099c13883b5075e0d5c5b050bd8ed609c41338275047605d46444f8d8ce619c40f884270b66162a2c7c2b70906) (ReplayFast.packedGroup 6 0xb1c19d8e2e858f0c6421382c68583100c16043198852388a163c44f1c290ae624f831b10b90abe70a8e2308a235ba04cc47f1b3d00ce2a383ed1b51008644a8429002e003c213833b0066384c70b84571ad6026421380330852384c44a833b1c2e114c01085110eb21b5c7c784571ad638541578e8f15323a7c31982b9035a38240d18ddf180e37f418c810704ce1924198829d10710ae600b800f012d00861638033084e10a470988950676385c2298e1508ae35ac0e3830d0042374c08782b90fca06b470440218042003c0d4813885730c342ba8587084e0c643218e1c855f00cc21384291c26225419d8e1708a6385422b8d6b002e003c36086d70dba1d643c8872d012e144474f8dd3035a0b1c18c8e088067225419d801705721144226844f1c5e35c41a68e0b006602bc360872d0dae1b746eb87590f22144474f8319058d00ce44a82b9089e0cec2268e2f08a235c41a68e0b002e003c6d780330e5a3fdc04b8dd71bca05fc07c82af0eb21444163830d21660cd444e42af855e3bf43938e8f055e3a7c2ce8434869b005c00781ad012d0ae644a84290676389422c8e2318fe109c41585750b0e0ae43198641094e150476b88b285732254214833b1c4a116445985110eb21b5c15786c1114602bc15c433d8222375219dc57d0aea17a219ac5750b0e190c15cc427085614ec25f8475020e17f415c8f8e865307b40f7869e864b0fc46c343218db21d0425142db87d21032163c7c91402218a15ccec715310abe36b8e8f1f1e127c74f40e78c66041c07342819d762a62043c0f1010d015602a828085470164015856a850300ac0c382570115035602b8dfb0e460352126cd6f01ea36ea10fc3d10c0614c433b419f87b22f1206ac59901a906760ce8de1099238aa0cec4c7098a379a0a0c59b053609447944001828200020bac3d31d4a2a6206ac033086101ae02c8029031a022a000cf9d02ea03546978d3919fa00043138d348003164c03580010ce6126c8098c01052a00cc21887250d7a1ebc23f8c2882eb189406a8f9d1a5d01ae03580d5800217c2035c06b1911023e0ba8bcb089e2f1a035c08f00d631fc22b8bba80d7023c000803f033a067c10a8fdd1fda087c6828d0f09ce027403590b500d2316465a8067182a148c1d783b502fe06b40d48cd101aa30fa10fc001033e3f7401f8215033a019c034806b013a31e41d783b9058e113c2268c1d1976346415b81ad0501035618c80d4833f000404e819d00ce148c00b808f0ce619c40f8819f043e34142d482a30b15087e0ce8069011e31640358cb500ce30540bf830d0002148c1d783b5216a035466881ad043d03560f38361049a0ce41aa89031482035478f419f833a05fc186806900d6067c229844f05720d8419082db074e0ed462d82af18a90c861d383b5196e32c4157c1a9055d0b6e19c824d0de50ae61d383b5043e06b40d48ccd055f3cd4197421f811e147429384e706ba136420d821e833f06740338523011e067c64482a38b9a1212140cc5f19760ebc1da876719ad067e1d783b9033a019c03582c7002e0004339867103e2162c1078ebd05b506760008e42811f00040478e470501023e0cf808f054633bc0478001033a2f72151c19f08be10a4000867307760e9c291851d076a07c43bf85b31fba3e3426c87050bae189468f843b095a0cbc7e98d388503067c5e38141800205045ee419f833e11745dd80011c8d067e644808f83e216a42f74001800207c4047819f0b5a0a04313833a8003000463f419f8ce619c421485de800300045dd819f0503023c1348c88843b10fc045419f811e08ec33986710b7a115c0cf84270b663d142d88f831ee5067e0478265033e016411d8c21043a33e4140817f032606340c38ceb1876315425887468503087467c84570b7a016411d84410e661adc04590250c4e00a45f88cf318760ca4151421d8476115c2de80590999067e2218ce2811f31bc11d8001033e16fc157808f064a1dac74a8be71762087419b8f2d0eda0cf45ed859105022f3419a8bcb057211641908bc685732f6c5e68edd05723e345e38499085d0ae61dc83af0bae0b245eb82b916410cd6337806508a6171c31d8f9b17bd0a060cf8001055e023c11d85bf064a1dac74a8be717620874796828117be3ddc5db8335179601947f881a50a190cd626e848307720ebc33782c917ae0ae4597864f164d087610e8f6d057216dc5e5428185020cdc1a683a1176d0a06338866f05023b0c5e58fe517ad0c961578001064a2f1c0cf862708ce2f4a192c001055e067c11d90a31796189419a42af833e0abc192845700ae3cca190c46707720e9c28e852709b211a425d82ab06410c960cf832508ce189c684833b88f232fa192c08f067a0abc74a876b033e16fc85c823b20b21dfc67342af80ae067c047823b064a117422b833b070a2f9c157847909d10cee7bf833b19ce11e467b433b97b205061dc83a702810c960478671064a067c19d835709d6015c11d819f06761dac7bf8be719ee30442418f8119cd13ae0cf833b06ae1dbc35a85bb005a0b946f74357a17208ec811433d8ce20c9219dc23b00ae3dfc0cf8be71f1a0cec3b786b51bf60cf42eb835709d311fc60a4357833e015c7c4833a867b11a45fe433b8476015c7bf8f8d033e023c139862706761754698433b8c4e))) (q (ReplayFast.packedGroup 6 0x1e0e0f88847053637e23bfc29b1ba111062a081f503ee11041de81f118d60a6c423444188221dfc0f881f30881161645a858510c91dfe20889cb1059150600a85411d6d1dae72882491cc515062a0857f047615dc0f881f30bd63caa2c2c639113d150641683d907aa1614006801b215e03342a0458587b20f54006801f08223d5c43285770b12190c0f889a28a8316142a0858903e236c47068df50ed63bbc41a83171c7d160e0fa81f707ae23ac7a883bc867b140419e42af8b060aba324c649208d1dde1e590b08eeb36ac18b8dac8edf3dac23a476b853a0a646fa4767998a1d623a5c82703b11d1e0a584fd1a511d0630e8f5e8e5f0fe4743472d89fa1572393c5570b6f3a447e285b68e4b150c32847238cb2194c2c5470589fa208a37cc5471a211bce1fd830a8db31514368c52f0f122fca35ec61d1965120e1e2848305b51a5e74585608d031544340468b8dae3a3c7c78ead0ce919ce1f48e9a8c23185c308858a844300ac120805717f20882334c2471efd199614e80bc814f029c021800e8cc33a441cf81d28cbf0cc45ee8f2681bb014c06e465b80a6009c04346518a5e1572103cf8f040e1b02007c00f1d25067e007819e8c83003c3ba463b801e3e9a30fc00f1b15186e0078cb88c27003c5504121801e04820b5c00f02d5057e007815e8bdf003c72b45e3801e3b322f0c00f1fb5177e007861a8bb7003c30945d7801e30e2117c00f045d17560078f968b9f003c78245c7801e314a072c00f01c903a600780e881c3003c07045c3801e33022dfc00f0cb516de0078bc48b67003c77845b1801e3eb22d7c00f1eb116b60078f448b17003c2c54023801e008a121c689048516460248fde8b0f302c7f145838b0635b42268d6a8b07116c22a8e12885314c42a28428833714d43c6403d81f6066c01e85ae8afb1e3c3558f028aeb0d8c822456b959a29242a58ab48a83168c30441039f3a326a07fc0ff02060e7c73e452786e2149a012c025054d148e1fe901a83d325f455783711575009600781e9004913a62748d71048e380a274c2610492359a26ec40102c20df4801400f801e221417c87d0893b14cc49b849d05b5131e7d28758898b0f041b8840c8877151421d8be285b70f1416d434f84ae0d3a256c3f50fe213f484544438eae1442007c00f0db6131200bc3f7002d10762a28be288370fcc789433b87f23b2a15ece051c8a0af46e0421787ae41ba007c00f0989023e1e79006802f0de4801400f842e003c00b88b309ba32bc2aa808e858f180c683425187ea1fc210bc2170a7a06fc00b8eb10aaa1a2210bc8b30836107419d40218f06094412a823d1cc9003e007802111661ff43e888bf0a8a14cc2af87590dae42644244021801e15f42ba82c70bd60f64344809f0a7e39f40d38216801f22cc0078021002e161a010c8190a8e008427442c7802e0b1c26284c7001e32bc2a0855117ca22cc2b5852f0b221d5c3ac8e8b1d1e12b45f98442898f22cc344833b8676023a142c3f30509003e20d800f0cc900862998021211a131a163c523058e1ef417888408a470e2c1fc85690a4600843d182f10fe9148e1c583f90ad2200427a88b303ca207442787d90a8e424a28ec53109131e2410f41a1835a068427744298f1219da213c3d906a110561fc84148573151484940178cde005c16388b3011f210444b889b003b151472a40178a4614742be80171f3a402415c40178a3a109c00b842908ea023c00e44298b0615d4304408f8a3a3b4c2378c8c802f109c28e85fd08ea00741d38017011e1cb473e408f884e10a404788410c06225a229c5350912044c3c642b98572114a2cec3811d81096e7988f02842f05fc2ba8429001e38b471e8d7b1d46085c12d8df88837106c262866f0b0f1554657456b8ad62042256c81d0b0e1f6223ec0150c4e321a218c3f51f8d023e04790ba883716742be85830c3e11f420d860b03ca22cc27a84290a221d5c7458793086216b441082f70a8e20bc256887707da31340ec88ad028a23b22d6c79303ca22cc21485450cfa0fbc836880905ee12b4401459d916611f430586910b3a326c64c8ce88b3b0cec44d8fc310f516661e7829d039516462af85471031163e00083b9074e0a9a2c3c8a91a2e21622b5c8530f860c94452456987b2104a293d0151d1a32f2275c14b1bd113a63fa8e551001139e84885368677109c19d8e2089bb143c16344cd893a1032263c7d92132213a262c7fd004222e225bc1130ad1105e1bc8416895b0dfc7c344a787aa117a24dc409212d12662288d7089073acc0e4445f86020de4197445995121e3a215c3c71e9d0d56180837907ee0d5219dc4291c5a0cec2278e3c85730ae464c8eb085730ed41d3800108b2117c1998483000232ac2138cfd0856312425f82b88907000465581ab19c60c5c4344333866606ac196445f912a10a468a8427002e003c04b858e88b3109c67e842b096e20946904453885634f469f852a88873f5c36d8e55107111066f68d68887f1d647478bf288773c6c2ad44318f4e41a43ed442f84aa08f4735441b858e22521ddc3fb20390e861eb904286bb0e1c7a9435787f23ce2163c2c706ba114c1ab857d0aea109c2f48e1686bb109c1ab84291c250d5e163844d08b210a419d8e24869b166c85443358536147a18dc29b216d0c6628c8e7c858f) (q (ReplayFast.packedGroup 6 0x383c64a804b006a379c2bf8e05049603ec7d48e37032607c464b845500f2370403780a71b66009c8128f3b0d5e130c74a8f6d066e05f40ee8f6b09b101e60288df7005238ec64a8007009600d46f3857f1c0a3ea471b8455201a383c125819301b603d404686fa806b001c0148e3b1f5238dc0288df7201a383c64a814500f238ac0ab8e050b1209a4038803480f3001c0148e3b1f5201446fb900d00fa05140db8e371c1e064c2d3804b192a325c11e8525096a3c340098e051c92125c1258377061a2f6436d813880a3001c0148e3b1f5238dc2d3804b192a325c03c8e2b1e1a12cc254807b1bce0624240805080f717441d2844a80a3001c02580291c76325c03c8e2b0a4a3814120802b00a101e60148e3b00f208ec12090ad1c0901e600380291c763ea471b845500b210f401580791bce06740c4821c80f301ec7028007005238ec7d48e371e2e383c03c84b51c9101ee00380291c763ea471b84550056169c0258c95192e04242e58de708d2119c6d98f0d1c823dac2cd81ff053e348c3748221054605fc74a833701e22fd46e082b103ba006203cc59f005630ac18b8257203d019e6f380a71b81014e0188e04809b3c8c70240478c4a1592003c0071c7600a63138cd8800f376c64a8c97000e37040338e2b09e235e401480f5008e381401882471bee013411e84d900ee125c6f3818101f22ffc4188e0f0d6209cc2718fb50429011e64b8c9509e235e407a802900a601e4292823d008e37dc6d982530532028403d80df05621ee41368e0f03d60c54375903080f7028401486c30d8a1aec78386b3017607f4087865a80cf001c6e08ddb08d236cc01780671c0a11a46d980a101e6169c2338e410cca1afc37786231c8a3cbc11d826903fe37da033c4691b66169c2e584671c820a7437b823b1e5e188c72240519b82014c2348db3010e1ac478381ff19b100d603e8bed215a01ea003cddb006a01bc03380711bce35e470280311bee00a407c818100a2001c12384d9092e03dc70782731eaa08542e6830d1c8a04647ff8f7e806b376c64a80351bee160c70282b504ea09cc6bc8e0f01ef00a40f584691b6603dc272817b1c890ad615a85cd1ea908f678883a509b100d66ed80311c0a11a423d8db31c560a6401a8fa11af2094c07b8059215a09b47078bbf03d7064c0c68e371f52376a018c1eb1af2325c0188e2b192a08f470f85e389e2171e31d8e3a847b08f42f58dc0847b00e42e38db300ba00c4715823d08f239147bf86f51e0e0d342ca45c780ba00c4715823d0bc640ca0f5c5c71c3e00ac0188e2b03d6123a31dc6250bb917ae01885bb88f638aa247c47b1b8107ae15b80311c5608f42f5834d1c82123c0f58e3a891f015c11e845d0b763a5424741eb806207ac71545eb80ae178e3748e951efe17722e3c0311c5611ec6e0823d08d236cc2e385dd88f239122e3c5c50f090ad6722862319b100c62e58065047a00c470f80390b420ad437a8f071fea0d346d9859588de390215acf7f1812391423f8dc08063172c032823d03f2119c2348e411b660ad40ff80310dee1ba46e08e951efe159623f8e44891f00ac2ca86af0dd202241788f28807b376c01e876c88e7123c7844179837e154424684730ac9002e005800702f1170e7818ed90e0916460b58b68830b0f1438a87171d161b5c2b0818503910b161e082c48a4f0f042934589800216421b3c3672109160e00090108aff0004611457780ae19a20bac3ab02e915063028c64845f15fc11742c586c60b12266c4070bb9106610c8ab087730f7431d42818806178a104c031186507de1c4820883eb07dc2e341758772170a073c5311595007e266855c801b211c00683d703ea07c415280cb116a07d40f883d7054a02bc47585fd05021fe2006c00d11020b8c2a087b0801b003444088470206160a006c84703ea07c42bb85eb001a0d8400f80e70b11007e43283710fcd0036321800d073e0f8447585fd02ea1622006c64303ea07c42c48539001a17f454c878f0d561b0405782a507b621941a38418801b07d40f982c9038e102c006801f03e20aa474180af0272219436086dd0f223a7c31990771345190e0fa81f10bd71fe41ef8f628aef211c17a81f10db61fe41e285890aee0d8432482f90f520e0c3da45778afe15dc0f981f105f21e043d4458985f21f522c2c14505fe1b322c1c3f90b05150617c82e510a1110627d882281cf0f6c073441985f21e82169c2f90f99039e0fb81f1065a039c19542b5853a0a6c6d541a78a8e1a6a05bc5311e85008628086508037006c1fc802110aa211c169882c804302dc2bb80210afe17a2066c7930e160ad433e40b78036211c1fe83f707f20fec45a83d1102a21cc0de88651176215417f854d0509006e00d83a71f3a1062010c385215d006e2a084410042211c0d383d507b2006c05b87e70c061dd200dc4410042069c1ec83d5016e211c2a0857f0aee07cc2c481f1035a0e2c321801b105a161425e8f551e55006e2bb85890c8600340f8801b019a1e0a0d3c8470a8207d40fb83bd03e20a6c63540b7801a007c0d381388043211c20980b703e207cc010823b0afe15dc2f5477583e221ac3bf87fe816f15041ea83d9105a16248578eef0ff2219400681f1003603343c187cd016e1dd23c1c29d053636d2220c54108821e0a3bfc10f0efd) (ReplayFast.packedGroup 6 0x88463a8c81030612bc6174073828a202c43684011fb101c6212842108461a9c2408c7a808708f4784401b884a108c00f839907361a9a009c3d9029605140098e7d0a7a087440740138296205c0a2814b003605344a3801301c2228200dc3d90266010c40781d307f6006a009c145002601cc0388241027e0d544384241883e108470984af1c4508fe4588421084a150c26786a90eb6144211ec49100cd08ae1ec83fb001908961ec83fb01c908862848c80843b0fec00d8e4e843722dc29a866b092e130c212842303fa142c10d8c810a861a9a10dc86114021f1a104c66f041108567ca85e8841305e47c842019ec212340e281c30402059c2249048840301640118439097107fe0ee84c90cf507f620f842517e618e479b41f18cf20cdc0f84041808201b404b41f38236022a0f8c6630c9e001a0f5c6d719e1044629c841f084a04441908bbc83cf14e420f8425094604443f441dd837a109421185170dce07620cfc3c719790676250873a83270f547a4418f885e1daa0c6c06303cd062664e813507ba2eac150832a830f39c46d0824b1cd9060621184250e1d05f61ff8fbc82f70f4c3b9416b8a022fcc0cd878f0a2a1c4c010415f969e2e6431c8ba682af15142a38a8481ff157c2a285471521003e2ab853f00ce03fc1d783a703c6003c73e40ff837e03fc295414187b21bca09ccbbd0243140479841098a62157a07dc0fb0212259408b89b88213043c0898a2081f7282c4d08111168103de15b805d04350036006872681e700342c840a7801a029a078c00d0c2103a6006872281cb00342db400f801a003a070c00d033d037e006864081bb00341dc40d5801a18ba05dc00d0c3502860068120811b00340b5408b801a057a044c00d0bdd021e0068280810700342f0407d801a177a03dc00d0bb501e600685d680ef00342ea406f801a173a035c00d01c9019e00680e880c700340704061801a16fa02cc00d0b65015e00685b080ab00342c54023801a008a029c0611f25006e28c81e2801b014c00d82950019014e169888080a308fc7338e5904823642026c3f30a623c4a023c7931d16153402381d880971dec23f8828808f415c33d4045844a1c6201ec5e50106118a01ac27f007e09ea014c0f900b61a52013c05b01421a72003c0271c76001c70f8029089e18ec71540318632078a014c0291af200c401382611c7500c601880271c76001c70f80291af200b43b68edd045500c60038e1f004e38ec2c98f6f0bce38ac0138e3b0b721772014c029006a2afa014c035004e38ec0148e2b0b7a00c470280071c3e099c1358df71c1e01148518259007901166f38063004e38ec0038c211c3d00d60138e3b006a09546fb4035806242947024031804e38ec12480291c5600c43c58dc08063009c0238e3a8053171c013c5f1005235e401380511c0900a60138e05000e387c0148e0f006a114471580311bee16a460140358052383c0138e05000e387c01a80450096376c0268df70b5209cc797404d80ae16841208586809700a470780271c0a40340254045804e38141238e45006a00a470780271c0a015c0268df7201a376c0c786af1d2a15da01ac0271c0a012c01a8de70052383c0138e0500ae001c70f802d201a09cc6ed8181048e022c35886af1dba3a545f585771c9239140228fab1b66035472040358052383c0138e05006a01346fb85a904e615dc7978e44809b009c02940359c6e3c7471580271f463812014c0271c0a015c0038e1f005a092c01a80290df61ad43988c31011638dc0c38de71e3a01aa01ac0071c3e00b40138e0508a2116c7158e371e3a11ec6f38bff1b8100a60148e2b004e38141258057006a11e402c40358b7600a601a8df703e2009c702824b00ae001c70f802d0e922fd47b68de705620cdc02687330d6e00a404580891bb605fc02480fb00aa03a400c405581ea3702026c027009900d601a80550d623b74033406b9e4638aa033c00717f6387a02cce051c8a0af48004055804e381402b80071c3e00d41a78ddb049600b461880551c6e379c78e8e2b004e38140038e1f0b423f841009005061a392480484b10c8d00d60138e050496015c0038e1f005a114422d8e2b1c6e174478e847b1bce402419c8e49200a1ba474a821b08f20af2013c0071c3e174c2f8823b04de09a41368d791bee383c016802708a2116c7158e371e3a11ec6f38dc1030e40c43588f07200a40247244027804e376c0038e1f0be209a46fb85a104de35e41368e0f047607cc01a8e2b00b208246d980670d623c1c0354067800e387c01680dd00aa019a035c0071c3e17c41348df70b4209bc6bc80351c5601641048db3005a09b470781410b2900d60038e1f0be209bc6bc802d04da383c1348df7047600d43588edd1e0e10cc0a0851f200a125c72082951efa392201ac0071c3e17c41378d79005a08ec06e848e804f001c70f85f104de35e4016826d1c1e09a46fb823b031a009c37786b5206237042dd802988a201aa013c25704bd001e0138d79005238ec0038fa11c09001e01a8007005238ec7d48e37004e35e40378567033a13bc6f380311bee40347078245083101be0148e3b004e35e4028c275009700c46fb4035804e35e464a8c970bc5009e64a8c97005238ec0288df7006a379c0138e2b00ee08f2013c007005238ec0288df7201a))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e298852f12990c561f484c4805300a40c3418d97e627120b5c4050319044e089816a85a713fc28842c18b5e02b215ec4930c610a8e1e08574833f059c15140c5817e031205bc9cf0a022e72001c7930cf63a2c2b080b7146a067c3148597175e000a15ac43f0abd08ce82a82330a450a8e0ae8022853f18e44e04083a12e0ea40b18c57010508862a38220818b0314011429d80fe0dcc0cc415992a205641788afc82b301c44a8815907ae0a7483782f715850a764a882e5164d0806144820082b3254417c8b7e81c33bf416d4031880a0a241ef8275006203840318ff3011100c60ac811b00610a661e581ca850317f476d427b87ae3afa13ac3df10bd074633785591e121244239840903a104160bc8ed4811702fc28d808b01120412100c61d099a0cea0e7c557039e14fc0078eab04021982137cf3f213100a61318d8e8027004c01440278026009a103c013040d09a600986a2800b004c00240038026000a133c0130e790986009856c84bf004c350414187be0032038c07105f22542038cb7f174205040f2807084b33b543a78f5b018202340704141974601c412c89c70cde050412f8a3116962a5412d425f9462254409c825f172e2a54288875904c23a3c82642618a761d643ae86d71d1e1cd43608f8f1d3e02bc083863308ea30f454a8b8d085a00f4561425f98822bf212ccba3174a14c420d8b2684ab3f2c03c425386d63292038c95105f22dfc5d0895100e22a1c12986db04aa2e8a129c54704a60f5c5d185310abe1d647628a3084a709542a3825284ab151c72a8afc84a728cc8478afe847b3b143ac407192a22e8c54380710db608f2110c6ad0df101c611085470a620c944ff83d30abe1d5c3ac8e8b0dae3a3c34d81c9068e3a7c589810700e22c2a120c0cb1d9d075e11182c1019e075a11ec547064a39545694221864a265a10dc3450d3508261eb8ced06f201841078ce48403030404441ff82f6079e3118fc28303035c088c6d700260f4c29c8f8f039603e40178ff881cb0fd433681bd1d161e4c19f870a814f0c041bd88ae8027004c441821b01ca409c17188568083100c32e801a802722dc02082210412229c009866b116214cc0dd85430301010610088b10082029c3f685031131029e11088170382004c45b866b116214cc0dd81810cde010405388b10a8608f42818241111d03961108816808301044588013116e1f3c07287e10a223edc0f340e59162004c20f8421022214443ae873501c9010645880130a66109421188b70cd606ec35382210402010440f81ff048b070411fc1030749010645880130a66109421188b70cd606ec3538543044219bc11e823f1026088420f8421074a1e944068c7d18ee02040208bb8847f22c40098533084a108c33581bb0d4e150c20f8421047e0914288875d0e6a118444742458382090633783a4847f22c40098533084a108c33581bb0d4e19bc2a181c1074a1f1211ec8b10a8608843f187dd03820e92115c65d002d0886110866b116d088600988b10a66151c0dd818183023522053c0a71161086e10088bc84132f5440b4201916215140098533084a108c8508d4883ff22c42a18545115507f620186550d0d077e283819c83a310dc21c80f1008601dc8108c9e833b14ec1004013802622c200dc555003501ce1fd855300e60eea009c0130ff505e606080c7004504a62248ffa802722dc00981290339029e05387e88253004c0ef88bd0252228409485310cd6109421181ff09363f5c40b8867037a151c39b41299dee2f940e88f91074e04a4445883d02f221fc0eec5431ca904a60e883bf025214c433584f5084a108c0fe81bd0a8e0f9c0ee8739028a1c5472681b283fb07441cf81fd212e082440f41fd83a20e7c7c881cf018207f440988ab0ab202240f141fd89f6224a0efc01303be07f20ffc8a709ee22820fec8a709f613dc27e81fd0436229c27d86db0f760bb441f41fd8cd614c42a288a703fe13f40fe87dd17ca1e9417c880a83ff109421181bd207e07fa10dc21b0fc208ac3ef421b91422f9443c41ff87ea07fa0fec81309ee203a0efc1df037e07f40e883a7074907f600988a109fe224a0efc013033b1fa42818892814f1404450400f81c6003a009c0131162029c45b40e588c22232053c531084a1514211866d0d4e0e5421483990c463f1a038c633094d004e00987fb00e222da039c0a703c501c645388bd116201cc2a3807080e71f3c17c85511106205c1ec83fd01ca3f14450807300f2219a00dc6930d05004e3fd80131162150c00d88b700e306f40ce401b803601c440d81d1039e0e7c037407180363bdc5f288b10a8619ac29887cf00e2202c176880480e314fc0df81d1039e3e441cf83a7018202240f181df0a4201c200dc21b0442006c3e08fd700e61eca00dc21b0036203c36d81cf10860bb410e887c803722c410d82210a861b6c7eb81cf03fa107c11e801b0c7231d474c8c92847b216c10e880683fb14c40fe82ed106d088640d87d70db6213411082ed111108860e7821d87f601ba10dc8b1116e06f42a1819d8846109433585310d4d0386202806303bd01ce29a81fc803719ac20f8425084614d431c819c80271fa411f814b00261fbc0a687f708021602009c23f029a052c45885430436130c0098073116e107c21284230cd614c41e386a70036) (q (ReplayFast.packedGroup 6 0x148c344401980060f5c12680690db6040c001800907160e141d3848d0a9e0e940e080150a0a006431184f31f0a323a034c00307ae15ec034806d1dc6040c00183d708261b6c1d683e107fa42040788203012d03c60048fbb21020e943058779083d01a6344800900060e141c586db074e1234036826504d63b8c2a88069090901b600183d70af601b2077c8fb20d62562036c0ef0206000c00483d70a9e104c36d83bb07520eac1d683fd040a0e9407d813b040601b404882c1092a057483881a909da192c078406d877601b209dc2a508de0a9a07dc0ef0a9e04ec07d848481e33eec20f9089075d03be081800300120f5c1c583850db60e9c07883a4812f09cc776406d8d9e01b2004c0030012412c15485f1030e000c1eb8009013a358411886db0206153c0ef80ef1c0e38f41248096830f0aa4157800307ae002413e8d6120ca033c0c385f101de13a40ce42af8012370a0c3c009030d025e51680968553000c00486e504fb00242118309067109e62e5844484e70a342fb425f81a6034412f42718a820a242a781c30d123d0426641c3851217cc1028227038601aa004c0090d11068611683568013000c00483d720c63c6430e82010ca6196419d8ec104ca0c6480540e99c02388c7e88e3281ab18ac00b4097959a106c554404f8aa23d02004c689009e11fc23d854f00060024138810307fa3d0429185f10666194c32c80e909d20c6407380d504e6025c1548419041e3f7206ac5f10a9e2f540f18ccf09be1882027c00307ae002413c809d06a2153c02784851f0a0684126404f8a9e040c5f784471c8e11e402782a90a821a24303846b01aa148a13cc1030012350c139c54f00060f5c2f880c9018611b423483bf0046112420c827309d20ccc03a83f706a2427c1a5841284e70b945514271962a2f5404e409795460884522406d8a9e025c036909f1f0a1212004c00307ae0024126d083082505ce544879a82db153c0ef413b9dc604ec2e8827e827709fc219827881f709fc13c85a91e4900260048103091a000c1eb854f1e1203c61db80150bfa0a9c139847c80130024001838b0a1d01a67c2827d02e613ca004c00300120f5c1c5848d020614ec1d283b7009e11a4102813b09710026001838b070a1b6c09e840f00d211fc23d80f102da002412680fb055e119c26c8469055109361848dd482db153c0f1816d00cd03c62a790ab0c0e1a240748fd280d3000c1c2838b049a09dc13886890c8a03c423784691ef216d4034844901d213ba078c3d705520a9430383b101d20af40788522849b0c24126429f853e2732184cb8b0655093e71782491c01061e83980028053061c0148d91049e399a0e1c30900a9050e3708e8b0dae3a3c3ab8142833b039c0ce822115560e6207ec1c301f90cae172832a86673b8c832905521010cae4ca84ff13250676525841b147d012e1e683cb1439000e215804b05121a4c001836b0db607946ee907d170628b471c855d0eae3a2c64c86670a9e2e1c53c8a9f20da143c06784d508920c0c235819d0581012e001893f00062e0c1bb800317061b6c1b5804b08c20caa023c3d3008d0cae51685110eb21b5c195841b13f62c6c58f8bbd13210cae5be8a1f17122ef44db40478f2e1c243cd40038d260dac0238c9b19323aa417c86db193632647dd84c303ca37741d29039068a29540bf855d06561d5c3ac87631d1e1c7447c895700060f9c02d8d28833b0f6c75740478d263264333819d09ea1b6c17c8fbb06d60f6c2a783a506660d3c180909b20720cac2ae80cf0eae0d1c181837d11f2255c1f3906d008e11243dc81f705810d3e19986670d2632641d2819d09ea1b6c17c8fbb06d6130c22b834502fe118481c832b0aba1d5c3ac87631d1e1c7447c8957069e34a2230c30307b6425c0f083ab00ce08347534333833a13d436d82f91f76012c230854f0d263264333819d06d60ccc26b84db0ca61964295848501e20c64236820f05510cce349819d0cce32641d2836b0a1e153c1ed801b0d020ea41d5861709020ccc741831908d618b2240c3030a9e083c10680f10582124c224816709e511860678ab8833b118433382f909021a442a7819c8903118433382f90aa21a4c0cece39033a2952230c2f90d263c5471c445d977a253a22bc3e307ca247a074c67f01d1115651184ff145503a62a080e8889f29dc531853713b5112e2988533143910be5aa842f173910ce2d485e8885f14dc51c441f883e253a1b5c36b08571a4c21144258a0e153c081819c8847040c64c83a486d70dac52a851112961d6436b86db0843239429b892e883f23a449990b312b1106620c841f089e126220fce2508ba35b220cce131c2e115c6b5436b8d26191472582f906d5101603382c0877f070c77c43b98d0a102478043a78a1e04f41d343af91ae23c447b90b311f50e9e4a282291ba90b0616080c3004508a611488e3119e043c496439f87be008c062812503a90e6e204801a8733151c59a43958a022c8a1bbcb1d0a221d5c74586f914f10c863be832086d72cec5c2863916f10d7e1b1801e869f016c001c79320d224fc0018954868f29543468338868b25144ab85450aba1d8c38e893f12aa23442158938867f17ec02a43398a1e38e2195d0390aba1d5c74588f915362a7c4a1432186020d7a18cc6070c0a0152160c2c10045) (ReplayFast.packedGroup 6 0x40409bd09915ad040612489ec80ff2494588807f1549028e0518b2680f30d0c03c40aba1262b5a051c663000e2cbc3278b168143002c04dc3931639025e33180070c9e2cda005c2e5001624ba04ac6d71d1e1b0454c80af011b17f420f403584fe00d47fb400f8aae0f643a7800f202d015e3bd85590812328c0558e81193d002e00580a300ae102475e405787260b9449f40438eb2077a005c0a308020404140808d0ef6038c7c5800307aa0574005830106f20b0402b813703e9002e14084091d0e3e2c0018761012a3e2c00584091d0e1dec2ac866f0382010c2858a67012e25f2046c77b01c6102474385591f8a3e2c00183d50cde2fa47d780a10136142c5338613011a3e643b082a11b0225f2140c2e507aa0a04204830a850305747dd83270eb23a3c36b85590cde070420a8f0903a223941408954882b25540ae894b0e0e23920fac54314ce28b42ae875912ce2f0c4e641eb8a6205ec2af85fd0eb207ac76d41018146100417288d112aa10ac7dd85590ef63e2c071903708123f141ea88e5082a01c40058101064e07d47b244158cde07041d28415123110ae20483d5061719bc185441f83a23c9a20ac41511c9105e1058efa85031b0454c80af050110561e7894b0746401a207c24913dd100e12489f488030c84001869306d90fbe27e89b286d72a5c72a8abc82e72dfc27d8b768147028c1c9836b127e2e1c0b983f307de000c200864b09ba09f2200c5330ea10fbe0b98545211e2bba0b9c36b02e50f8627b8a2a86d70fec81441739fae286a051c0a3072605cc1b58a1b083614c42978be916f50dae0b98b8684ab087c462417382e6259c1fd825486870fec1bc8a3d212905ce1b581c10d120d0c2a2817300e204fc01083bb847e28aa0b9c4fd02e610721d7c8e70757087c46d436b87f6095451c40738a7e393c03981d284c33a3c36b83d30d823e3c33b80af020e17f432f41398a92269a05ec26104ce122c38686a6814704e41d6836b0146056441187590dae0b944ac845d11a9028e299813906d6056441187590dae3a3c1d585430aae06ec0e08bad0cd60f4c3608f8f0cee00bc2ff81031e12121c35380a30dfe1ae417280bc8757087c1d5436b82b2071e27e84fb137d04e60e0823f011d04867989098811f000c0e383ad0242023c57d8139131d023e0e38003075a04840478c4111a9023e620894f043e3b1c047412193a20dac0908b9e875b14cc20d43ab8a8625644e884fd21250e9e27b8b4487473b1c10f439385c60e2e17c892686ef2bdc27f8af486eb2e7451c8bb3160d0dce5829099146d0db654a850d1c710dae51d8b09213225620cbc5030a21040633781c10202065c1de43579a4a3b8208fc307023e413a1a7cba90cc6320c003411d823a04ac01141f78dbe313208cc1f700450016002811883df07b40f7870a8697193c4d5434985c60b644c3434787a61a2a1a2c9631362045c4cf43398526264417c88c685270b8c17288cc840f03e41034197832e0a4a107c37f02650836180820d07b6083a153c4fd0a8a0fbc32782a70a263a6a153c549029a0a9a199c3d5082d0cae31c86e2864f150c396432183e20c9a160c3d7041a0de47e441d78c6608220cbc0ab058104ce1fe81d70829048e08381330246065c0a2816a863310f426943099ea60e1410042c18af2327a145cea9193209c4349420f9d1e1b5c636420d840619bc1ed8ad50516100c18081c11d42083c1068061011a327c19086988413100c33783db060206fc1de828b1d420de47b882090c3e005c03a8f0e857b066449342af851e062a09dc06302750aa61d883a3065d04fe3ab8793083903f607e813e828310040a0407f829a01fa153c64f0e890a962a4893884fb3b445ad425387ea1d1a0ccc3f10e8d06161f3825283070f14299854707ce06142ae801f030634a203fc07f06da0662139ce55131506461c2841483170ffc7a44185878a06440c28cbd0daa062c34b41918ac60f140c28191197907a61c98e1103d20dcc1ba424d8a8e0932138c3791ea509960818476849f1b5c217424d8a0212da0a4c1491275092622c821e848f3cc483f4239844a252a11ac98b0a022bda118ca7f0a0625e2117c6251c5d08162a7906c80db2e2c03641838306131a0f9c12503e50616299818483e3277c02341d1838207420efc4f70e4906261d8818883270fdc0c941a9898607c20cec67108e5061e27c845280970f04025415d8006056209dc2890e5103ee1f3874a81e301ac11740ad8a620f1c00f409f86e20f0400f406d8eca26ea002c6cb0009011e17282f1159d002674883ab0159000e00180092096000c00483f907ae1a2435e861d04e20cea00cd0871279002600480f10845002600c800300da03c4004809f17aa40e402385f11c7a17944a440478db6011a078c689013f153c036866f03be000c036801907ae027c1a88232813f000c004801900da24241fe83d70be22954209824f035a13a2023c9011216011c486406d813e01b4211409f80da00244a28338813b0ccc2a787b91f720d24279406d803201b434487b9000615441198f410cba176411a909e812f38041238d6e80db006404e8019001224242f884e880d305141154047920e2364023841c803300640018009013e1b941c286db08460e9a00cc00300320f5c2bd401980d2000c00c82392056))) (q (ReplayFast.packedGroup 6 0x40dc117861d1e3215e46548f750c121882117c50d04571a4c18680190e5e08240c8820d9ea6101c11f861d1e320edc3b882c884131a24101c19108460db20bbc17709d605d20c8c30d003206446ee806d061a0064101872f0d25080e18680190322187428785f1045e38ca0c8c50f00da1a2471c418fa06a1d6203ac075098106264c28549131d04e609c89b68303103c50b41758986198c003834b139d01461d8841702e900a60148fe700a1054e1e78533039105361bd835a82930ec4182807b0591050e3609051123504d61ea8190813b0dd44ab404f861a079400cc04f028600641bc83f701390376298853312d100660fa8017009e00640a1800b06f20c041ea854301d21d5c3ac8e8b01ba04d41f881491a2e076462e82950f3e234c4608153030104d64bd8bc312b50376074837907aa06fc06e8ced026a06247e4820312f205263ab87591d163a3c68b825511a5037606e87571d1625e468b88d08287006400b800b12f226ac6268e8b0eae03a62a1855f0a62273206ec1df0a86130c533855d0a62270a054c0851505006600b804f03ea002c00c40a18cde15542954085843e294a00cc4fd0032021204ec3d52059023e53982a7152102160478a8f0a620c9c3ae87350eb23a3c36b84fd013a312c4f08a991f1e1b0474f85fd020e02bc3198f27187a10b4524808514fd027629883270eb23a3c10f8a56811f023c27e8a810a5e0e4a047c3d5151e14c419387590e7e3a3c10f808f06020de45e18a5713c20fac10481070c661294540408f8986142c27e8177011e0274537814d1bc5027638389e0811f14c419387591d1e087c36d8a56809f005c0fa800b009e0a4c17184fd0db6112c0cc832714f6276c3ac875d0e0e0f4c36b8e8f0e6a29dc0e481cb0cee19d408380af0bfa18cc61e8f27148610b453a8085810a1794231404f802e07d40058349009e023c171844a811f066413f404f809e0d22034c9871caa26d2027c27f17d20fc43f88e8b0eae06640ef85311e420b5457c401987e2422c3f8401782b207d415080171fae00642128a2d04422954110843b12ad00660bf81f50cde05b4516804f00d2023c00c866f02da28b41108a54811f000c2a381430df22464050894880d308844aa404f945a0884472401987e22d243df8342802f0a8410681f50016013c1ca804f002e14c42978069062d005e027808f0a9e000c1f88547044225145e8855d1a521d5c3ac81450f263a3c08180ef075606fc29f8ed5002e0efc0bc8019089241b2034ce31173d006600c88d4809f000c2a383d5009e2fa40348531047e0ecc0548b490aba02743ac83790dae3a3c1aa80150b320eaa054c2211e2902762988547169215743ac8e8f17860eaa034c04f17d2123411f806906f20e1404e903d0be205243d58cce80d30ff4742404f8006013c29883f10a8e01b45a48d290aba05143ac822b1d1e087c1aa404f87fa000c2a8866f07aa01a40df853f1a3a3b5460f804f1cfa14ac06e84131d0e0c8c18f8449046602a42918deb09ae17c42348e5300da063c20c80e880d30fc4516806d029201a46944355918a421c489414987e22d24694814911a50a860fa800b05420d5220ad06721250a8620a8fd7084a0a8420d441580063f5c20a88fd14b6279429990990dae1d6407f44159fae000c3378415151e05b447c8a571882115220acfd700060484200c24914ad048647d8a590242278a1aac00b06a90e563448422872710ec54843558006295c547823104910d0e1e9854717a234a42ae8ed9026d050e1e9814286172e7427f8b94858314c429989e2854314cc29789dc8503274c10f89e2822314c42978a8280b714cc1f885471a522f442ae805b01ae1d64747874d022109fe17182d914a108360ac8003064107d604d8b0c814313fc28e409b8142026c596800b14be0e1c1ea81f516462f94501820715ae05742a38531041a157a103c5471ca907d61c383d50a6207d40ae8207140613dc2a38651041b1d5c3ac8e8b178631341808b16840f05742138033162d07d62a38e5515ad075e2a3908e826f016c10381c8805f151c7458baf0ac2076c8078483029e04da002c02f0009064e299852f13f902860508b0c826f00bc01341018c4610a2019c15500650286005840107aa028452f8b2d1406151c72a85310abe2b5c3ab875902ba3a2c36b8e8f189a3e3c74f8b17020e18cc22f40a194be266c59685471caa14c42af8ad70eae1d640ae8c4b07d63a2c39f82531646041c6268b2f094a075c58b407f837e08fa027c1bf0cde064c02780a91da901e6298852f1649005e0678193002e0d5432b84e1210215c42fc85ac80170e4c0058079161a01fc58e40959606028a03fc3fb1d7901e60058b0d0142002c03c401d940e27b400e8a0480f3266c03f8095020201e436d815d02020f542888759165e280c1538b1706020de45e18b2c80f301e4493410189fa2c9a03cc09500f207d2055c137140501e603c80a2812b249c0e0827f000602540558545165d02561ea8073140501fe4cd83d5050201c427e800f012a2cb429883270eb21d6c36b8e8f0da6280c383820d0d823e3c54c8e9f015e041c2fe8633187a107c03f4095924e01c427e8543165a14c408083270e0e424c3ac809515a10a060e0800300e609fc49381f583ea2cb213fc23f072907d628887590dae) (q (ReplayFast.packedGroup 6 0xe2408e815906062c141e98bc30d823e3c74f867707620c1405781070c6617f469583310c2a03c41058054808b2f44067861d008a40ec84e83b10231047601483d5011e0e24626811d160e029c572411d8a8e04cc572406b823a151c03582ed036d04760f2811d0a8a050c0a7883313c9053e4198414828720cc52d411d8322295a013d02f004e2a7a05ac3e1146101d605a8afc80d70be4577402980522fa4035402980522554047806b025e01d40098029127e0e1c27a8cf50c66079408e88f90a8e3eec0a7411d80522462035c02914aa004a014c11d17d2023c08e812f002613d403a802900d6151c0a1838719ea18cc0b4908f146d05a6298814f9dd241720a1c547016739545c24029811e0474097801309ea01d401480ff15de0f541c380b319ea084c31983b3045627d45828ae503ee3a7a08ec08f1fae004c08e8b9b09fe2e4a08ec01300d6081c1bb40b589ee2bda059c08f0052040c08e406b83ca2a3c52b89e10746426201fc791043d004e0b4803f00ea00a40f2830d011e05fc7dd806b092e04bc05a85470aba1d6436b817707aa0e1c1098301035e1f4c48d88e71276050c0a983ed016602e46948bd1029e004c36341af861a023c09783d5070e084c1808fbb0a8e15743ac8e8f092e05fc10f8fbb11b6244c3d683ed068505de7dd85470aba1d647478497061a023c0bf88e112821edc74f83430c660fb4130837d126902d6047812f1f7623ec46b88f307aa0e1c10983b5016a1d6441181ae816b3a3c130863302ed01ae01f8fbb00ea00a4158808f127e0f541c3806b0a8e23942ae87590ec61b5c0a180b50fa6246c4a681530172043408382130602080649d83ed1a52009c5e840b591ca3eec36b81431d1e06f433583d317862a6417e830112320a5c38883ed127101ae0f288f9007f00fc5f4803f00ea00a40f2806b0242151c05a8b05212628da0d7c16d02b102d62a3808f025e0f541c38213060214c42ae87570eb23a2c74780b5212641743198cf50a0e0564626840e816b151c298855d0eb21d5c745808f025e0f541c38213060202d41f68c4d1a5206b60ac814514e102d674789ef016a3a7a0c8d09313c103fe0f28a56816b18cc130406b889601ac2a38201035e151c2ae87591d1e125c186808f02fe20ec4f883431d3e0fb43198a1106fa0982035ca7b0492294201fc07504ae2e140c885470a6215743ac8e8f0eae3a2c0478029016a097c03a88330d1a2bbc82e863301fe0c0c01f81ad1c7100fe12f812707ba084c83d82a9075200fc035823681ff056462680fe84bf049c1ee830106fa084a05ac1910a8e28b42ae87590dae02d41b9411d870e0f54180811d0425080650e909315e102d60c8854700ea00a40db82490402023c1c383d50a8e28b42ae8759016a2f0c4fa40b5945a0fb45e880d11a52053c33585470aba1d6474786d7037a0ac417e89f5108a0f4c3608a990bfe1a7c05a824b84be0a1a100c3f9011e0e1c1ea8547145a15743ac8e8f0eae0804849905d0c66285418084a7065a000408e4201811e2b941808ee104262c1c337811c836f2bbc0d7d0931435064603a808f03ca0d7453c412183ca04840f2840082ef3a7c82e89d282d33f5c047407585f201d448440bb881605a2014c08f1fae02ec0478029070e05dc047866702d905de0bb808f00520e1c1b081af1576064449f41af945a151c37e83c282ef023c014838703ca05a205dc08f00520e1c0ac837d03ca20cc2b580bb05b905a647c8a7902570bb452b40ff96b22d7c297827d0ea502ee03a8b5b0a962e1a03ac2f302ed00a605d868901fe023c0d781b902563a740db8e391af63844014816904c601d207fc1e5011e06bc0dc8127017603fa0b4c3ff02d20ccc10040ff81ce092c07f425d9d6a305c27b854b16c504761808ffd038a047205dc08f035e06e40958e9d036e101c41983d504ba187478c80bb06a60b441d8828f033e32a476f8cda84bb023c1808ffd0cde071408e862b1e31092e3ac86d7049506be0d7825787f23af404741af84ae13d40f286931bba06ba12bc08f07fe13d40f28ebd0d2635ec70882dd04ba151c073836b153603d417788fe8497099c54e41af811e1a346bd8e1106d2095c0d7814504e2092c1318e0700eb01d471e427181ce34a41fa83ed156d095e2a3808f020e04bc0958127145a15743ac86d704e2098c12b8e3d1fce37e2138cabb153a158c17688e4838b071415741a383463e2a133c9eb2132242212acb650a922e7a100c159165613dc7e782ed15ed064617482f315dd05de173891882eb24ec8478ae6811f06441868019011e199c0ba8ea90d2632620bac04f032205740ba830d00323774349808f83220574027830d00323d4c1388385040205d2027c191061a0064027866f05160c3400c804f10660644027830d06120062027c19107b60c3400c8289009e1a24825808f02ba000c33381771932062a047c30d0032013c0c8868920960f6c144815d0cce32640c5808e846725d427d8972814b06f42ae87571d161d641fa8fc71d362a7c81783290bea170432684cb04ce1a9c052870c845f14c429789c2845708fc0ac420d8a062e4a104ca33189a285a101c6190cb2148a0c8c203061a0064104819117d208ac11786930e5e0832117c1590956417c2a184fd211e259a115c69304120c3400c872f0456) (ReplayFast.packedGroup 6 0x704002853b0036342c81381d10142067410e8057058604b438f83bd082200d425e81b90b5600ec76d4035803601540e08559008e0674813871f081219bc0028d0b0a7602841618057077a104410e812d0ec21dec0718bd502b2150c7c584f5034611fc64f8ca900b23b24354803515661d6c073855a8037011c0e0823f008e01542ac81c1033a102400d86930d0a185c73f83b8810714ec25d84bd092210e40b540598c9614ec0a28161011213446548439090e3da425f405580aa01645ea815880b3011c02a81590a0e12340b18129000a07840718059213606c40d9808301260e3202ac1cf014e150c26180bb0a66079458180550836028a05dc0a71606237c17889ee814f029c0dd81e500160f2c05d81a905e22c1a05dc2ff0a86255c4938285123102d627d8948814f0794472809d85ca280a04dc0051419024627d851c80eb15245b94047839e011c03a809117aa2de2048c047129605645158af70a86423a03ac1e5008e2bdc16a8b22808f02445ea807503ca011c49f40758136079400590b300ea0b84596407580ea249a04dc09117aa079479e88e481230014048809b02b2150c27b81df21261d6436b853715b9026e0f2800b013627cc0ef843f13ed026e0f2800b012205640ef87591d1e2fcc16b8a04812325440ef87590dae0014210407ba11a14da035c5491429014610f8b808053193c50a40178eae1d643c98e8f0312152410f89ac802b079400540139712152c5ae4005800a0c340098017001600540ee8a8e802b0c340358005802a4104002401580a21fcc0474005861a004c00b807b0136023c028817f000a00a447282e1143500161868013002e001427d8af4800b023c02887f32082014404787f3061a004c00b85430aba1d6436b809b07e234a40a8875717a2036406b807b00a2125c047817f01220b5450d8ef3002a3f548288887000902461f8830d011e05fc4fa8ef3002a07240e5884b000901ee028830d011e004c00b809b17ca41040bf807b005228dc19288e480530fc424b854301220f3c4aa80290e9901ee82082211231015605d8ae480a30c3404780130016014402a8fd713c101d616a891880ab0c34047807b00a2004c00b807500a901ee2968a2c80eb130c7eb80b480ab0c340478013013601445a48fd711c901461868013002e150c261800b00a2305c02a807a80a314cc1868013002e130c04d808f07e20144180837d00ea02447e788231a521d640a286d71faa0b54083893f07aa0352048c26f1a2d01d629984c300ea2d2448c407b861a01ae009800b14ad014629983f100a201ac0eb893880d714cc26181551a52075c7e7405187e2130c03a8b491a520554489401380a201ac00981e5021901ae00980c080ab424c47c4051802603fa014c7870f1e3a2c35581d9002b3a2c33581bd03b607bc09b401380260054014805100aa241429882ed12a9015601485470abe14c45824051811e2f942a380b302122bc2014c75700a20bbc3ab8051011e004c014801517ca01540ac883301390156035808e80a33a2c0478013025e00a400a805500a201ac0ac8c4d05f2244a035c3890a0e0242028c08f002600545f2805080ab0f741c4810100023f22028c83301e1005600a90411209005604780290712151c009812f0eae1d64745801507ce15840ed81450366033c283814d02b231340288ae4802b1d6474787571d16023c01483890a8e005403d80a700aa1a2403580e480f700543ab8e8b0eb2023c01483890a8e004c097805107da31340d681d880a33a3c028874d02e9014610f8a16802b1d5c745808f00520e242a38015014e014402ac83307aa04ca028c68900d62bca00ac0290026023c0788833080e1d6474787571d160e241ea801502b2313457389ef1d3e2f0c54c8633060a17f47858291041601541138148802b19bc0978507091a15440288eeb0bfa00542384051871204bc1ea820300a20464785832f04160c1403d833e823318fc31e861500a90146028863d055103c6344806b15dd02ee49e908f1431004e0f28013017603c2086c2ed11f104061c483dd06021b240e28ffd0262008a078c01301830794014872f14f102762a387570eb23a2c7478c4d01ca029c72a8b5c81230c0c09383dd1a3a14fc0ea80c102f2067c0484013802600a4397883280270274009830b03ca00a40ac80a704b9004e04e84f5011e004c09383dd060600a41c4853f03aa05e40b38091812206d204ec09d0d1201ac17785471e4215743ac8e8f043e2e12072c21f17110276344806b15de0274298852f15f1027658383e71f8e2c141e38100808b423c49f402f8a660be41f3802f03da0392009c013008a2462009c1e5008a004c04e88f7043e1e3c38982d311e90276009804503ca23ea009c09d145a151c2ae87591d1e01141d780f1013a28b42a3855d0eb21b5c3ab8e8b008a0ac404790511faa02e44a687d3021a0bbc4a083d5070e009c4ac801302660802078c09d145a151c244409d808a2952035c13500510116022837708aa075c0f28a8f14ae31044f04045945a00a403583f90242151c2ae87570eb21b5c0789093008a02741b980a707a20b3450a40458a8e424c516855d0eae3a2c1fc83d5011e0e240998249030208241f68303008903c64fa8a2d0242151c2ae87591d1e1b5c3ab8e8b00d60fe41ea808f0052)))) (q (q (ReplayFast.packedGroup 6 0x150c2e184fd0a221d5c3ac8e8b0e863a3c140814b181e033c2aa8f190c3a192c18c848480b7016c36d80670116151c037409d931a0bac4bf408b803609ca02dc019004a016c045897b12b6230c620896c8117016c2a388d11316081c847896880b7006400d802585120f5c1fe866f0aaa1d0478c861d01d60cec2a081c3099a037c15f8607004900fe0ae801a8033016c00c81c10016003c0458113007e05740ac83bb011b3c0c36b86dd0eb21e440cb874d15e900fe02d8019001600fc00785c30139022e02d8019001e002c51b8f030dae1d64030c20d0a2100fe4aa80190ab2016c337800b0382044c030815d02b2013c0458f030dba00fc48c408b874a238a030c1130b8608e4472401980c207d402d817f00322d4c298892f044229a2030c08d000605642a1805b0cde02d41e68187018a022c0df83eb019614fc3b985fd019a018454040cd8a620c9c3ad86d307d6041c27e8325029606540408b20818b000c0ac85c3018a1b6c46b40c58a620af205ac00302b213f44aa85110eae3a2c54786f91659023602d808d037e02d40668113018a081c1248a8109fa08aa066c531037e249c47c8113033208ac4a540b592aa0bc4582408d80b6023405a80c51882081c4f040c594ae0c9456b40b5923223942be821e811b2554547904104422cb2045c5310b86033202dc08b0db6022c00180b500b603740ac85430016259c1e5855f0eb21b5c0e58537015e27340bd808d138102d6045805b04f602d455482f7124d02d602d808b04f60b9416f890880c315543b7405b80b6266c02d8061016a0c944bc40b580b62342030c9cd00b7022c36d808b018a016c501800302b2150c29881f500ae0f341eb83fd14be2c8c29d855f1a0e1d5c3ac85fd1d161b5c62686c1162e02bc23a8381007610e421b82ab07620a342d7806102c9016e17280c511ca23e4045800302b21f2c05a805a818b2cb404589550006056406289e30df23a2c3ab8799144903162998221151d022e045800b0ab2006c00280c5009e0894285864514ce0a7c71a40c58036019c062895f1302310446340c58116002c033801b0ab2070433782d912ba42cc4c481d1047e3c240ac854303d5022e00d806f0116267410389808117006c033832511a101be00d897880cf006c4e64011811e2322004c067023607cc00480110189019e13a806f07520f7c0e6808b1cf900262ab8125023607cc033800881cb05e40e940e3a0fe14dc57d40e18a7a266206cc5330a8613dc273407396ba01cc5ac40d7940e0d9c4fc40d586e20f9405640cd93c2066450140c193c2094451c40bb87d2273405980e881730b8c4cd40ab861e02aa059c3cb0eb231843b140898a8a14cc04440b194f2038454740ab87e619b406640a18a6219ac1f38547037a0f045e4855f05661d643b1869f1d1e1c747a183111979021e1e385310a8e079c3b940738a6a0caa027c3d900e500d60bf804e80330c3400c402f8a6607fa00dc01b01422bd200dc01b020600d4050816d15f9006e05984410eae3a2c050801b14ae1d6436b8035005e2f940588555189a14ec48c8b0515ca345c1e98d070d8202ac2fe80af0c3a11d414881fd086e021a058c0b308821d6436b875709f6006c0508a571d1631340598533037600bc050800512322b744228b0715ca345c1e585ed0532042c33683f508622a7c1c083f7022a02c41ab860d049502ce050802f006a2f944fa40a18142151c72a80a10a8e02cc8478954816702cc10380a0816700bc01a8be5146d0286017803517ca006c4f088f918822a3a04dc8ef211e2752048ca910a8a23e484789e080f7150c0484035806a2bdc03d85470a5e00d40028b05056a2b7203dc01b14ae00d601a801b01422a02022c00516a500d600d8005006a29fc5a18b9307920b1a01ac045006a14bc27f807b0a8e2d2429784ff0ab61d64747802f07b2001404d86d1165a41bc10885f1159607ec2f28df28137087c5a9407b800a00bc01a801b09fe2a3c534851d0a2a066c0838fbe808b006c00288f9125e151c85386d112a900d600d8005006a13fc53f807b168500d6059852f048e00d42a3809b0da20112059c01b000a23941e788f9125e14bc08b8092814f275c47882b914d902862a38e55173501ee297854700f6288a049c547031e1572044ceb9124501162a38a2d146e139c5cd401f8a8a007a017c04515de00bc0df8093047e006c0228089014e151c05040a794ee0b4c53a40a19e42157a049c089008a0282044c7591d1e1d5c7458093008a006c0448833043e29ec37c8b1e8147395453d40938126011457740a182e61442049c01b008a41f40594089808a24fa02bc43f03bd007e1f4801e808f2e245be90b3167d00be02b8533008a00bc06780470a8e02cc5788915064a2b3c4198088808f011402340899caa0e641fa8af280af286c022c2ef05f2246201dc15b023d00be0178aef007600bc02b85470089015e01780468077286c017c2f900ae0164002802f05de244419082f5059e3c6447f82190c96088c1628912805f0014177891d12220b8c017890f12260bd447f83830075016617c88e480af006c47c40278eae3a2c81787590dae14cc1e7815320a202e407c8e8b037a19b41fa81ef004d011e00d8a78805f0f14151802f0e2900ee45783b10e5100d64f0801b80aa10242ac866f008e) (q (ReplayFast.packedGroup 6 0x3400581c112420c5438d87130042249411f876912a10026006899b009a02e400680290a8a002402080550006006404a4055803201544c0908f12bd010602683fb0aae003400588c70082006c13d8b031202078c48f83650b0902e602d82f9001a2c7202dc00d124d0106006803f118d0026026800f009a002419c402980820036006804d038200a411f8ef500b500a602680b9001e03a40148a2d176902e6026800d038200a405c823f01a71da40ac40b9801a05fc02d82e316dd016e2888029827e03a2006c0e9075a00344b3805b003601345ea800d01d22c0c0ae80190cc6001c1d68028815725a429b89c280b702ac170800d00b603a41d6896280b70b8c074801b00b6106a055c00d01d201340058fbb127e1514472855f03760f041f987570eb21d8c36b871d0bda02ac206400d809a02e4027815907b20fec0058009001a273402b89c08173013407481c10172056411f82e3001226c4297841a8173013400480e90172002420e89af01a61e6a074c2e500dd039e127875881cb00645ce40df803228e206ac23f0032065c5c740d38e261e62066c3471a9103164b885c314c502de00c89ce813700645c3407f803214cc2978a2e809b01fc2a280c502ba013405b80cd01362932066c019083614cc04889d2816f031406a80b6818b013403f80c514be130c20e879b0e26144427e8232818b01fc05b804d0106297c160841a816f013405b815d00fe297c00d841d0f361c4c653851080ff013403f40b7809a01fc088841b03ea298402b8a5c80ff0064548404d818a02dc0268019019a05740ac80df01a614cc03f40d38a8e00642af87590dae034c03fc07f0039037e00d8547003201e42af87590dae034c00e83f500f20be406e83d90a7e1de43058399019e153c83c8103077e039206ec1f513222c7c0898b1a81a7006c0fa8f03211e2602066c0cd018a013425680b713360fd433681f50a8e06f40418a030a662c842af875107321de427d87570eb2034c068860d1a52037426584650e710336062804d095a0fd433680b703ea151c0de80790abe1d441cc87790eae1d6406980d10c1a3a2c81784cb0e72119406e80cd00b2265402b899c81bb1b5c1e585ed065209a2066c1f5140a015c4fe40c5808202de0268e31009a1be4745875704420c94299852f0a2203140ae801b016e033406ac1bf0455033600c896b032e289a05bc019016d0316288801909fa03144e88019010628e2062c019138a0164517404d924e01bc026895108363eec03f8316809b01bc026801901de183c3cd8ee50e26052c0ef88d3129a006c77b8fbb083501be00c895680832cbc00cc06f008207d41718041001600645c28a79008207d400c8325127d02b617c88fa811b14c42a183c106e213f419383eb019602b43ac8107072e1c0c747831d0cee07e41ac40839dee006a033c01b118a044c48b40619caa2ba2004c0090035016636d801a808726cc50d8b79003614dc0ae86d70085011600d89872126258a020c04500b201840208067204e044c04681bf01062c8c170894a81071564337852880cf01042ac804500c2044c1e6853100b2006433781590a8613f419387570eb21d6c3a18e8f0da619dc33a85fd0c66019c1b880d507160e6c325808305f2252a041c53f037e05fc091852b090e13440a2850d0105019e00c8b79204e006429f81d108ea032c1904041808a0164030811300ce02341b8817f061a0064020838f1e8d02360df8019047e2de2033c04500c2016403381590a4e23e436d812a80cf14c400c8b7f14f206644198b1c80c3019c547808d00322e141e0804506e20f94206871b0e260182046d0271659019e0228019170a0f042a38527030a03345d1405980b21544022806701ba044c3378003011a07042948af705da252a046c059000601140bf801900ce03741b88113061a01041c78c71018a023451581830255016602280dd02b2170c02c40dd8032286c78186d70eb2065c5bb4067808a00640339041146e170c3bb8ba307c603360208b72818b0064020823f071e31c2022c0450032234417c89b28143150c0844045808a01be00c8832808b01140508009014215640e080cd00de0114001815900ae150c33780dd05c2280c0628b2281bb150c29888e5124e0f94059855e8143033403782f911f2028449340cd80de0064022800302b2015c5bc8b1d019a3bdc50d40cd803201bc022800302b224fc02b8b790a8619bc1928a7903821564062c1d103d63c22037c06705f22552033c0191709016e7908ef70895011600d8019008a26cc17688d0808b006c4c54019808a006466a8067008b01bc002805b008a2b741038a68816b006c00289a51306081c4b7405b80b601be0f2801880b7016c033c0250031016e03381bf00b619bc0378159016a044c06283a5150103163378207074a2bda05ac06f02b2016c0338a8f037e19bc05a8b73049a0e945cd40b5a0c60062037c06f00ce0f6402d80190a8613f428887570eb63a2c36980b51caa295c0a581a7053a2b941078a9c816b01bc02d84fd0a221d6c36987571d16019c547805b09fa150c1ec80190296069c14e8b73041e2b2a046c23f129501be47c854712aa395448c406780b605fc00c806702b23c64831864b00de08c412d89e080df151c037821b02ea285a037ce55011a27d2033c05b0032) (ReplayFast.packedGroup 6 0x406f400b8002002400c8a2d003e002c2a2855d0eae1d643b187930dae1c7401083cb00923c0c14c85370a9202bc4d48255003610a477e85fd05b63b3c5ac40218002002c515800100a1002e00f804d001600a479880348017013400c803f009e002c023401f800228b400480210a8a15743ac87630dae1c7402a83cb1e060a642f68537015e007c055822908523bf462185fd05b626247678344803f000451680210a8a15743ac86d700aa14dc1e580090036003402183e9003e3f1c059836f0c1640645604043800228b401085450aba1d6436b80551e06010a02ac0011456000401080518db228da011c1c107fe0a241eb8ecf077a0324061830700c606840114021800200640268021007e039c4114021809a00240148159009200d42a386dd0f2201440b8802080a300640c689d0809f01340048019003600fc1eb80d9104608f45cf404d800200645178a3b0226015c01f896a8093057401f80010a6615743ac86d71e0617b429b822921262622020c00112cd002e1e0800100fe150c00583e306bd00a600c85c3005100d60ae803f000201fc00c8f0301c62352014c0d913890036004859d0035002e0008019143203645b340018062000417c804c80030034000800b006a00a4020800b006a000400680290a8a395436d8a4e808314c4000800b006a094c0ae815900821514298855f00921d5a020c20715b100a600c8a6d040e1b6c570400d808200340df822b0052002a020c001001600d402086db05de2b7a026c00b006a000436d82ef122101060068001001600d459e8a6b168e1404256804d169900a627e8511001600d400087571d160944534400d8002002c01a800c8043006454981131509000600081bf047e013a000c02900020f0400583710a7e06fc00480410a8a0c543ce87170e36182c74787130042013c00180a916d203b41329080809f002c0208001062a1c6c38980d28083000400c82f912ad00a600c800b00020dc41e08cbd0e2a1e4c2a3802920c2192c3ce860b00120f9c5a880cf01f6051420580350d22102c0204029801600a400083c106e232f438d87130a4e06fc06a40298016151c0008371078232f438a879307ce2d4406780fb028a102c01a801900121a44014879d20c2182c325804182fe07a47088d03071d00a6000800b0a8e0dc41e08cbd0e361c4c01080e48003002c00084fd02b206fc11f8b8a800301441e6800b022614c40208001005215140df80090aba10a43ac85fd1d1e090433a86370c6a01540ac804f00b208fc04240598a8a15743ab87931d1619b40de83f5153e40bc834867b03de03440a385c10bea02f202ac0550012002c0008051079a00a421485fd048215141b38e5515c9015602883cd005200240058001085217f412081130a8a14c42ae875700160154129804902b101560048e5515ee015452b405180b201440df823f0052002c0ac836716e5016602881bf047e0024028800b000201540148159095a2a3a028c0511716002a028c00903ca2a3c0008029001612b40ac804d888601262a7853f040a040c22483bf02090106005804109fa05640df823f001601040bf894480830104000802900160024024804f00aa05641b38938809301040df823f02b223e401484ad001501060008029001225541e684290bfa180c120806680032e14014800b022615140df800109fa05740ac823f00c100065c283cd005214c42a281bf0012157421487590bfa3a3c0008049009a08fc020404d805215145c2800b00120f3421485fd0a62157400080490eae1d0c1b38253009a06fc08180ed0aae2da45768f09033a051424384cf087a121403e84371db6031c0798b5700f62b8a026c0a314a101261ef828901960aaa000c0290a8a2e14298855d0eb21cfc1e684290bfa002c089803502fe002472a8ae902ba0f7c14480cb07d60ab41b38073009200041ff80fc808301445754029802e002c089817f037e026c01483cd001614c42a183270eb23a3c33b85fd1caa002400c8241160d00a6038815d009e08fc00c8afb02ae395200bc0191759002e00582f900121b6c02086db0052151404580590052013400485450db601a41fc81bf131a26b41e4801702b2013c4bd823f045e157c1668756802f00a402680590db6006400b87991379013600582f9009901561ec8258809b016401485450db601a400c868901160f6482d809c8083079405a403383ca25ba018c1e5001100a602c80b6803b06a4539400f80662d7a006c01916a9002e4688009001a002c1ae892e801706fc037808300321a3401f854300363f3418b855d0eae326c005400d8012006c018803f11f20f7c037854b12720ffc006853d01c200ec05f839f045a3a22006c94b00ae2552005c0090f260a94754892e8013013400681c100521514004800f00b6010411f800b02ba27fc8478ad2801701342ab80290a8a002400c800f0172016c02083fb001a002c0e085c301ae007450283cd0ee617f40818f0909220bdc4f390ab00ee05bc2024041801a013400581930abe1d6436b8f03001a280a007c0090052013400581c1001e010402a823f02b20d9c0f8804d001e070411f8159001a002c0a08b0f011a2c6202ac041009a003c02a815d03e101560268009001e05fc0148545001a002c27e807901ba0fa404f4041809a002400780290a8a))) (q (ReplayFast.packedGroup 6 0x351a001c00f000600c61788012804f00c4013403586fe1a42013c6451aed006622d8018804b114400c4023889a0062010ccd50049007e02e8034803b020400c400180620002008c02f002100562058692801b004c1eb857b05ee0052001c00305ee0012001c03d001a000c00f86db003a00140118e31004e0c4c010400d807a009400640038006001201ec27b002900ee1728008800304f432280011bb100d62e28fb28003000451440338002090a018c00102bd00be0008a00805300044e4402780022a9a011c001148d00860008ac6803f0004564401d800227a2001cee7042e0ff413d8001165200041ce800280370004141401980022e4200bc001069d00560008ac480270004580401180022d3a007c0011ecd00360008b2900170b94002400980022ca2002c00112a5000e5d48001801207940018001011e00fc002801d00160004047800906ba0014001803f0a96021c5ad400b8002023c004835d001602b453d400b8002023c004835d000a000c01f80190a96004c17c893a800b002400080050512023c1ae83db00321a3c64c8c9b0315000e000808f00120d7400c800311fa0be453e400380020014047800906ba006400b868f1932326c7548531007e150c00182f9127a1ab462640038002023c01f800906ba006400740018002008c01880430016310456e4001803e008c0188043000200440ae800d00a9000600c800b002200fc00d800307ae010401f85430022002400d83d7006214c40058001003200a45074011806214c4335800b0012009c0108545008a0f4c0088033002a0574006855d08521d647478e9f0b2e02940f282f90189009e0108045006200bc1e9803f0a86006c298866b004e002c00482f90ee6157c2fe86010eae1d643ae87930dae1cd42a486c1006a02bc01d8f27167210b421c84fb007a0294556813b14c500be0188021008a00fc2a1800b005e24aa022c00b0002237417c8a088043002c00c8021126500c60058009004614cc018801f0a8a24c48478adf0ebe07945354043801624ba020c351012d00ce2a2908e802b0be456c4011801600444958183002a23c2018c00b00620be459e4031801624c2013c01f0a8a002c0118027006224b48478adb074e0572018c00b0a0213dc01f815d0022423c4c140278046002c00080410066009c0188019027a029c5328a4f067a000c285402780660004020813d004614cc00f85450aba002c129815d004e424c56d850f0679009e00580090562009c48840338082008c299801f0a8a002c0048011211e0be44c1899f0ebe00ca020c023003e002400d828900820fe404480090016079453440418016007c01185330a8a15743ab8793007e152401a801b0eb21b5c000800919fe010447882f9089d010600483ff0512022201acb3105f224a2011c00100162832010c2f9167d007e00c800b16a9003627d84fd0a66151400482f9135e1d9c2af400b801613d4006801f0a66008c2a2802102b201b429d848d019a08344e6402189862a5200fc001003d0036006800b0012006c01f83d709f600845c98ec50eb20282014cec51a910086000803f2082150c00d80191472157c1eb87570f2615241a88a14801b002c00c868d006a00840148c99001a08ac27e80bb07dd0036006822a8053006c00180210052002c17c8172805300fc02389550052028201ac00b006a2dbc4a28a6705da000c11a40358016006c01f80031f9a0be4595401f803e0102011c0191fd1007e2818a22801b00640e3400b801a008c00f8545001614cc2ae87590dae3c0c01a804300aa014446840438a8a14cc2ae87570f26234c4d690930a9205744c640358a8a14cc2ae87590dae3c0c3b1871d0eae1e4c0008019006a010c77e849d008a04e40ae4043936a26b41b1849c8017007c005800d0092151402585310aba05743ab80230002285402189668093003400f804b0a6215142ae87570f26008c000854912c2094c01889d8803f0034011804f003d008e004801900362a3401f802310461d5c3c980490a921d640268efd093a2d6a026c03f0046208c3ab879300ea012600d800900322a34011803f10461d8c38e801916ea0a8c5c34023807e150c000801f004600fc00081a9142d008e298855d0eae1e4c035400d80920034026802280ab00240ae83d7047a208a026c3cb0a660024026804f0a8a10a42ae85fd0eb21b5c7818299015e23447678051a126262a027c25b016d01362998009009a15142ae87590dae3c0c4e6404d879614cc00c89d10b86043c0ac809302e22a4a011c04b0a620124006801f0a8a15740008967079a10a42fe87571d16100c00c8001001205742c780230181012e0008a36801b0034024c009008e151402480210a6615743ac86d71e06012c1f4849d0ce602cc7e3836106de192c305817d12fd012e29985450aba1d6436b8f031d1e0004336804b001226d4466804508523a7c0ae8637014a07940624049808e0084024803f104614cc004804d07d2127433980b31f8e0bcc1b0864b0c1605f4565404d8042011c299803f10461d643b1871d1d1e00242a2866d0002012c5c284291d3e18dc0528cff0161012601f8823005324fc1f480b312a9008601082f90051011e037801905f22e1a021c0191d16069c4fa8a31048a024201ac8cd0546232a014c0011435008600088e4803f) (q (ReplayFast.packedGroup 5 0xb94009802100110006000803320c600ea000c02f02fe00cc00783fd0002002c2b48391000e009c17882e504d6002430e8014800300bc008817f0002001e019800f07fa154411f800708f9005619d80128017000c00e8028800f08542f88005000e16a42d1800b0742003a005c0310009001e2d182770036001c00580f51ae5002e003801b001609b42d18479002a0aec15b8e6e802b002c23d826d08f20b2c493400780360054005826d04ee16a411d8019003e35946b383351d2e001a00fc01b01ea0012003c56f0ae6302407b85c9066e1bc40034019802a002c00f80190c4611e4719401f8016006c00a826d04ee16a411d8d651ace0cd43748e95003e11e46ba401b8016006c23d86231b7d006e23d85a31b79005600585a70b46386431184791c35002e00585a7002a384a005c5a704ee00546b580410c46008c2b985a70b52005400d823b0d12002c72d803508fe3c646e282b70011002e015834d0dd23a540058bf48047005413b85a71ad6384c2d185a7002a386400a85a90b4e37c42d38015003608ec015834d0dd23a542bb80db1b9211fc739401b84da37f200ac023004a09b46ff8023004a168c00a8e290c46389a00ac037004600b401285a9047611fc00a86f50df63c1c35a8039066a328400d8dc6807300dc011802d004a168c11d8c8b1b9a006e01e817f2061005623f801b006e008c01285a90b4615cc11d8035002a014c2e48755182636e40d2803c806b3d7433f8034802b39847208dcf05360cd415b80f50dda1c0400a82fa806f008c012801904da09dc2d485a30ae608ec01f8e691cba0cd43748e950aee39dc73d847f1b9603dc60483370b923d7473c402384ee35b40118037007209dc1368d66806f00dc13b85a90dd2359413b85a304760cd46458d9d035600f6287823f0a1900e611d82770046169c74a8f6d066e172c60480651efe3cb401e80450986143404c8d4e806f09b413b85a90b46169411d8039006e011c0218d971b1a368c1a6831b1e961ba46a88e951efe11fc6d240399ab2355c6aa8d5b00ca00e41a6831b0dd2351474a8f7f08fe3572023c047009100f62e580651d2a3cb47b68f7f181201142618ca9007a11fc6cf8da7034a0d046b1403d9a9e354c0d283410079012613682770b52168c2b9823b1afe36246c9805f0dd23a543118d9508fe353407b8c09066e17246cc8f5d1b35011e24f803704da09dc2d4858d047610d4390872b1d2a1a9402f8d7d00ca172c6048f7f1a9611fc6c1404580ca09e2020c2770b4e168c020403f807e364c0118d9c8087397c0128d84808335cc70c80251c4d00fe00c80251ce900f66dc8db7004a) (ReplayFast.packedGroup 0 0x280030052003c00082f100190006000801705e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23436 : (runProg 6 (evenMask 217) (s23436,get4 s23436 0) p23436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h64 h72 h80 h102 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s23436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4184 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R Z5110 u112 112),Z907,Z907⟩,⟨(R u93 Z1591 93),(R Z6100 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u56 Z2745 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z159,(R (R Z4542 u60 60) u124 124),Z159,Z159⟩,⟨(R Z1041 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3258⟩,⟨⟨(R u65 Z446 65),(R Z4785 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2255,Z6576,Z2255,Z2255⟩,Z3547⟩,⟨⟨Z567,Z4952,Z567,Z567⟩,⟨Z1445,(R Z5741 u126 126),Z1445,Z1445⟩,⟨(R u113 Z2515 113),Z6799,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4252,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z960,(R Z5150 u100 100),Z960,Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6154,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2841 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4663 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,Z5329,Z1127,Z1127⟩,⟨Z2157,Z6366,Z2157,Z2157⟩,Z3325⟩,⟨⟨Z491,(R Z4815 u72 72),Z491,Z491⟩,⟨Z1345,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2318 109),(R Z6652 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3632⟩,⟨⟨Z599,(R Z4981 u100 100),Z599,Z599⟩,⟨(R u93 Z1485 93),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2532 49),(R Z6873 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4332 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5196,Z992,Z992⟩,⟨(R Z1788 u39 39),Z6210,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7481 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4733 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1187,(R Z5401 u126 126),Z1187,Z1187⟩,⟨Z2188,Z6434,Z2188,Z2188⟩,Z3382⟩,⟨⟨Z510,(R (R Z4857 u72 72) u126 126),Z510,Z510⟩,⟨Z1380,(R Z5610 u100 100),Z1380,Z1380⟩,⟨Z2382,(R Z6712 u64 64),Z2382,Z2382⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5039 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5980,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2586 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4451 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1008 24),(R Z5233 u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1840 u40 40),Z6278,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z3047 u124 124),Z7537,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z340,(R Z4757 u72 72),Z340,Z340⟩,⟨(R u24 Z1209 24),Z5442,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2229,Z6528,Z2229,Z2229⟩,Z3462⟩,⟨⟨Z544,Z4909,Z544,Z544⟩,⟨Z1413,(R (R (R Z5669 u60 60) u100 100) u124 124),Z1413,Z1413⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6770,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3763⟩,⟨⟨(R Z772 u80 80),(R (R Z5070 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R Z6028 u64 64),Z1553,Z1553⟩,⟨Z2626,(R (R Z7298 u16 16) u80 80),Z2626,Z2626⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z923,Z5116,Z923,Z923⟩,⟨(R u93 Z1595 93),Z6114,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7434 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z164,(R Z4547 u126 126),Z164,Z164⟩,⟨(R u93 Z1070 93),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126)⟩,⟨⟨Z460,(R (R (R Z4796 u60 60) u72 72) u124 124),Z460,Z460⟩,⟨(R u93 Z1299 93),(R Z5508 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6584,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3582⟩,⟨⟨Z574,Z4959,Z574,Z574⟩,⟨Z1453,(R Z5752 u126 126),Z1453,Z1453⟩,⟨(R u113 Z2519 113),Z6809,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4265,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R Z5173 u112 112),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2895 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4688 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2171,Z6386,Z2171,Z2171⟩,Z3333⟩,⟨⟨Z498,(R Z4826 u72 72),Z498,Z498⟩,⟨Z1353,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z6662,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3639⟩,⟨⟨Z606,Z4995,Z606,Z606⟩,⟨(R u93 Z1489 93),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4360 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z996 24),(R (R Z5205 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u103 Z1809 103),(R Z6232 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7486 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4738 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1196 u88 88),(R Z5411 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,Z6444,Z2199,Z2199⟩,Z3413⟩,⟨⟨Z518,(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),Z518,Z518⟩,⟨Z1394,(R Z5638 u112 112),Z1394,Z1394⟩,⟨(R u45 Z2394 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3725⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5048 u60 60) u112 112) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),Z5994,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),(R Z7136 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4460 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R (R Z5244 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6288,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3051,Z7598,Z3051,Z3051⟩⟩,⟨⟨(R u103 Z344 103),(R Z4767 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1213 24),Z5457,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2236,Z6542,Z2236,Z2236⟩,Z3488⟩,⟨⟨Z548,(R Z4919 u126 126),Z548,Z548⟩,⟨Z1418,(R (R Z5695 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u49 Z2496 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5083 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4228,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,Z5127,Z930,Z930⟩,⟨Z1645,Z6132,Z1645,Z1645⟩,⟨(R u103 Z2827 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z175,(R Z4568 u100 100),Z175,Z175⟩,⟨(R u93 Z1083 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨Z472,(R Z4800 u72 72),Z472,Z472⟩,⟨Z1311,Z5525,Z1311,Z1311⟩,⟨(R u45 Z2297 45),Z6594,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3596⟩,⟨⟨Z581,Z4968,Z581,Z581⟩,⟨(R Z1463 u124 124),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2524 49),(R Z6838 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R Z5180 u60 60) u124 124),Z983,Z983⟩,⟨(R Z1735 u38 38),(R (R Z6174 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2942,(R (R Z7469 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z249,(R (R (R Z4699 u60 60) u112 112) u124 124),Z249,Z249⟩,⟨Z1148,Z5357,Z1148,Z1148⟩,⟨Z2178,Z6412,Z2178,Z2178⟩,Z3352⟩,⟨⟨Z502,(R (R Z4836 u72 72) u126 126),Z502,Z502⟩,⟨Z1357,Z5587,Z1357,Z1357⟩,⟨(R u45 Z2332 45),Z6676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3649⟩,⟨⟨(R Z613 u80 80),Z5005,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z5960,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z88,Z4378,Z88,Z88⟩,⟨(R u24 Z1000 24),Z5211,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1822,Z6252,Z1822,Z1822⟩,⟨(R Z3023 u60 60),Z7494,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z302,(R (R (R Z4748 u60 60) u72 72) u124 124),Z302,Z302⟩,⟨Z1200,Z5424,Z1200,Z1200⟩,⟨Z2212,Z6500,Z2212,Z2212⟩,Z3430⟩,⟨⟨Z525,(R (R (R Z4891 u60 60) u72 72) u124 124),Z525,Z525⟩,⟨Z1404,(R (R Z5645 u112 112) u126 126),Z1404,Z1404⟩,⟨(R u109 Z2420 109),Z6745,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3739⟩,⟨⟨(R Z720 u80 80),(R Z5056 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),Z6010,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2604 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4487,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,(R Z5253 u112 112),Z1029,Z1029⟩,⟨(R u102 Z1967 102),(R (R Z6306 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7722 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z354,(R Z4771 u72 72),Z354,Z354⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5462 u126 126),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2240,Z6550,Z2240,Z2240⟩,Z3496⟩,⟨⟨Z557,Z4926,Z557,Z557⟩,⟨Z1425,(R Z5701 u112 112),Z1425,Z1425⟩,⟨(R u113 Z2507 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5091,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z6064,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7401 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4244 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z5137,Z936,Z936⟩,⟨(R (R Z1656 u80 80) u88 88),Z6144,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2831,(R (R Z7448 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4587 u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1107 24),(R Z5317 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2150,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2150,Z2150⟩,Z3319⟩,⟨⟨Z483,(R (R (R Z4810 u60 60) u72 72) u124 124),Z483,Z483⟩,⟨Z1323,(R Z5530 u126 126),Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z6632,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3616⟩,⟨⟨(R Z590 u16 16),(R Z4974 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1475 29),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2528 49),Z6854,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4320,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R (R Z5191 u60 60) u124 124),Z988,Z988⟩,⟨(R u102 Z1756 102),Z6194,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2965,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z264,(R (R (R Z4724 u60 60) u124 124) u126 126),Z264,Z264⟩,⟨(R u24 Z1155 24),(R Z5368 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2184,Z6426,Z2184,Z2184⟩,Z3372⟩,⟨⟨Z506,(R (R (R Z4846 u60 60) u72 72) u124 124),Z506,Z506⟩,⟨Z1368,(R Z5598 u100 100),Z1368,Z1368⟩,⟨(R u45 Z2339 45),(R Z6700 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3665⟩,⟨⟨(R Z617 u80 80),(R Z5014 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),Z7059,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4416 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R Z5220 u126 126),Z1004,Z1004⟩,⟨Z1832,Z6260,Z1832,Z1832⟩,⟨Z3042,(R Z7521 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z317,(R Z4752 u72 72),Z317,Z317⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5432,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2220,Z6516,Z2220,Z2220⟩,Z3454⟩,⟨⟨Z539,(R (R Z4903 u72 72) u126 126),Z539,Z539⟩,⟨Z1409,Z5656,Z1409,Z1409⟩,⟨(R u109 Z2424 109),Z6755,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3759⟩,⟨⟨(R Z747 u16 16),Z5061,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z6018,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4044 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4515 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),(R (R Z5265 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6312 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3211,Z7780,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5492 u126 126),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2246,Z6560,Z2246,Z2246⟩,Z3503⟩,⟨⟨Z562,(R (R Z4934 u60 60) u124 124),Z562,Z562⟩,⟨Z1440,(R (R Z5735 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u113 Z2511 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3852⟩,⟨⟨Z883,Z5103,Z883,Z883⟩,⟨(R u93 Z1581 93),Z6082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2720 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z920,(R (R Z5112 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1592 93),Z6106,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2749 56),(R (R Z7417 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z160,(R (R Z4543 u60 60) u124 124),Z160,Z160⟩,⟨Z1042,(R Z5296 u126 126),Z1042,Z1042⟩,⟨(R u103 Z2022 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3260⟩,⟨⟨(R u65 Z447 65),(R Z4787 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R Z5502 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2260,Z6578,Z2260,Z2260⟩,Z3564⟩,⟨⟨Z568,Z4953,Z568,Z568⟩,⟨Z1447,(R (R (R Z5744 u60 60) u112 112) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2516 113),Z6802,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4254,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R (R (R Z5154 u60 60) u100 100) u124 124),Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7454 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4664 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1140,(R Z5330 u100 100),Z1140,Z1140⟩,⟨Z2158,Z6368,Z2158,Z2158⟩,Z3327⟩,⟨⟨Z492,(R (R Z4816 u72 72) u100 100),Z492,Z492⟩,⟨Z1347,(R (R Z5569 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2320 109),Z6654,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3633⟩,⟨⟨Z600,(R (R Z4988 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1486 93),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2549 113),Z6875,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4343,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z5197,Z993,Z993⟩,⟨Z1789,Z6218,Z1789,Z1789⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4734 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1190,(R (R Z5405 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,Z3384⟩,⟨⟨Z511,(R Z4858 u72 72),Z511,Z511⟩,⟨Z1382,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1382,Z1382⟩,⟨(R u45 Z2383 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3716⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5040 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5986,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4452 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,Z5236,Z1009,Z1009⟩,⟨(R Z1844 u40 40),Z6280,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z3048 u124 124),Z7546,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4761 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5443,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2230,(R Z6532 u64 64),Z2230,Z2230⟩,Z3463⟩,⟨⟨Z545,Z4910,Z545,Z545⟩,⟨Z1414,(R (R Z5690 u60 60) u124 124),Z1414,Z1414⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6775,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3764⟩,⟨⟨(R Z773 u80 80),(R Z5071 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z6030,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2628,(R (R Z7300 u16 16) u80 80),Z2628,Z2628⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5117 u100 100),Z924,Z924⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨Z2787,(R (R Z7438 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z165,Z4551,Z165,Z165⟩,⟨(R u93 Z1076 93),(R (R Z5305 u112 112) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2107,(R (R Z6330 u16 16) u80 80),Z2107,Z2107⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z465,(R (R Z4797 u72 72) u126 126),Z465,Z465⟩,⟨Z1304,Z5515,Z1304,Z1304⟩,⟨(R (R Z2291 u112 112) u124 124),Z6586,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3589⟩,⟨⟨Z575,(R (R Z4963 u60 60) u124 124),Z575,Z575⟩,⟨Z1456,(R (R (R Z5771 u60 60) u100 100) u124 124),Z1456,Z1456⟩,⟨(R u113 Z2521 113),Z6811,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4272,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R (R Z5175 u60 60) u124 124),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z5339,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2174,(R Z6400 u64 64),Z2174,Z2174⟩,Z3337⟩,⟨⟨Z499,(R Z4827 u72 72),Z499,Z499⟩,⟨Z1354,(R (R Z5579 u112 112) u126 126),Z1354,Z1354⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6666,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3641⟩,⟨⟨Z607,(R (R Z4999 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1490 93),(R (R Z5868 u112 112) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4361 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z5207,Z997,Z997⟩,⟨(R Z1815 u100 100),(R (R Z6234 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2999,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u102 Z293 102),(R Z4739 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1197 u88 88),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2205,(R Z6448 u64 64),Z2205,Z2205⟩,Z3417⟩,⟨⟨Z519,(R (R (R Z4886 u60 60) u72 72) u124 124),Z519,Z519⟩,⟨Z1395,(R (R Z5640 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2395 45),Z6734,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3733⟩,⟨⟨(R Z695 u16 16),(R Z5050 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z5996,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2591 49),Z7138,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R (R Z4037 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4462 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z5245 u126 126),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6294 u16 16) u80 80),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7612,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4768 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5458,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2237,Z6544,Z2237,Z2237⟩,Z3489⟩,⟨⟨Z550,Z4920,Z550,Z550⟩,⟨Z1419,(R Z5696 u126 126),Z1419,Z1419⟩,⟨(R u49 Z2497 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5085 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z6046,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7323,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R (R Z4112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4231,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z5132,Z932,Z932⟩,⟨(R (R Z1653 u80 80) u88 88),Z6134,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2828,(R (R Z7444 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z181,(R (R (R Z4579 u60 60) u100 100) u124 124),Z181,Z181⟩,⟨Z1091,(R Z5312 u126 126),Z1091,Z1091⟩,⟨(R u109 Z2121 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R (R Z3316 u112 112) u120 120) u124 124) u126 126)⟩,⟨⟨Z475,(R Z4801 u72 72),Z475,Z475⟩,⟨Z1317,Z5526,Z1317,Z1317⟩,⟨(R u45 Z2298 45),Z6596,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3613⟩,⟨⟨Z585,(R Z4969 u100 100),Z585,Z585⟩,⟨(R Z1465 u124 124),(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R Z5181 u126 126),Z984,Z984⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨Z2946,(R (R Z7470 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z255,(R (R (R Z4700 u60 60) u112 112) u124 124),Z255,Z255⟩,⟨(R u24 Z1151 24),(R Z5358 u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2180,Z6414,Z2180,Z2180⟩,Z3353⟩,⟨⟨Z503,(R Z4837 u72 72),Z503,Z503⟩,⟨Z1358,Z5592,Z1358,Z1358⟩,⟨(R u45 Z2333 45),Z6680,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3651⟩,⟨⟨(R Z614 u80 80),(R (R Z5009 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5962,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2558 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4396,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1001 24),Z5215,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1826,Z6254,Z1826,Z1826⟩,⟨Z3037,Z7495,Z3037,Z3037⟩⟩,⟨⟨Z305,(R (R Z4749 u72 72) u126 126),Z305,Z305⟩,⟨(R u24 Z1202 24),Z5425,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2214,Z6508,Z2214,Z2214⟩,Z3434⟩,⟨⟨Z530,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),Z530,Z530⟩,⟨Z1406,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2421 109),Z6746,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3741⟩,⟨⟨(R Z721 u80 80),Z5058,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),Z6012,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2605 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4041 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4502 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,(R (R Z5255 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u102 Z1968 102),(R (R Z6308 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7765 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4773 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1218 24),Z5463,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2241,Z6552,Z2241,Z2241⟩,Z3498⟩,⟨⟨Z559,(R Z4927 u100 100),Z559,Z559⟩,⟨Z1427,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1427,Z1427⟩,⟨(R u113 Z2508 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5096,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z6066,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7405 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4247 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,(R (R Z5145 u60 60) u124 124),Z957,Z957⟩,⟨(R (R Z1657 u80 80) u88 88),Z6146,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u103 Z2832 103),(R (R Z7449 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4588 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1108 24),(R Z5322 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2151,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2151,Z2151⟩,Z3320⟩,⟨⟨Z486,(R (R Z4811 u72 72) u126 126),Z486,Z486⟩,⟨Z1327,Z5535,Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z6636,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3618⟩,⟨⟨Z593,(R (R Z4976 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1476 29),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2529 49),(R Z6855 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5192 u126 126),Z989,Z989⟩,⟨(R Z1762 u100 100),Z6196,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2970 u60 60),(R (R Z7477 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z268,(R (R Z4726 u60 60) u124 124),Z268,Z268⟩,⟨(R u24 Z1158 24),(R (R Z5370 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2185,Z6428,Z2185,Z2185⟩,Z3373⟩,⟨⟨Z507,(R (R Z4847 u72 72) u126 126),Z507,Z507⟩,⟨Z1369,(R (R Z5605 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6704,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3670⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4011 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4427,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1005,Z5221,Z1005,Z1005⟩,⟨Z1833,Z6268,Z1833,Z1833⟩,⟨Z3043,Z7527,Z3043,Z3043⟩⟩,⟨⟨Z321,(R Z4753 u72 72),Z321,Z321⟩,⟨(R u24 Z1206 24),Z5436,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2223,Z6518,Z2223,Z2223⟩,Z3456⟩,⟨⟨Z541,Z4904,Z541,Z541⟩,⟨Z1410,(R (R Z5660 u60 60) u124 124),Z1410,Z1410⟩,⟨(R (R Z2456 u40 40) u64 64),Z6759,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3760⟩,⟨⟨(R Z748 u16 16),Z5062,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z6020,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z4516 u100 100),Z139,Z139⟩,⟨(R Z1037 u88 88),(R Z5266 u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6313 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z3234 u64 64),(R Z7781 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u72 72) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1222 24),Z5493,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2247,Z6564,Z2247,Z2247⟩,Z3505⟩,⟨⟨Z563,(R Z4935 u126 126),Z563,Z563⟩,⟨Z1441,(R Z5736 u126 126),Z1441,Z1441⟩,⟨(R u113 Z2512 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3854⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨(R u93 Z1582 93),Z6086,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2731 u101 101),(R (R Z7412 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4195,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,(R Z5113 u126 126),Z921,Z921⟩,⟨(R u93 Z1593 93),Z6108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u102 Z2770 102),(R (R Z7421 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z161,(R (R Z4544 u60 60) u124 124),Z161,Z161⟩,⟨(R u29 Z1044 29),Z5297,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6324 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3261⟩,⟨⟨Z455,(R Z4788 u72 72),Z455,Z455⟩,⟨(R u93 Z1287 93),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2266 u60 60),Z6580,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3575⟩,⟨⟨Z569,Z4954,Z569,Z569⟩,⟨Z1450,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1450,Z1450⟩,⟨(R u113 Z2517 113),Z6803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4256,Z35,Z35⟩,⟨Z968,(R (R Z5155 u100 100) u126 126),Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7455 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4668 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1142 u88 88),Z5333,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2159,Z6378,Z2159,Z2159⟩,Z3328⟩,⟨⟨Z496,(R Z4819 u72 72),Z496,Z496⟩,⟨Z1348,(R Z5570 u126 126),Z1348,Z1348⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3635⟩,⟨⟨Z601,(R Z4989 u126 126),Z601,Z601⟩,⟨(R u93 Z1487 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2550 113),Z6878,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4357 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z994 24),(R Z5198 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1791 u39 39),Z6224,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z290,(R Z4736 u72 72),Z290,Z290⟩,⟨Z1193,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1193,Z1193⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,Z3385⟩,⟨⟨Z512,(R (R Z4861 u72 72) u100 100),Z512,Z512⟩,⟨Z1383,(R (R Z5635 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2385 45),Z6731,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5041,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5990,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2588 49),Z7085,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4458 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,Z5240,Z1017,Z1017⟩,⟨(R (R Z1894 u38 38) u39 39),Z6282,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z3049 u124 124),Z7582,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5451 u60 60) u124 124),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,Z3465⟩,⟨⟨Z546,(R Z4911 u100 100),Z546,Z546⟩,⟨Z1415,(R Z5691 u126 126),Z1415,Z1415⟩,⟨(R u49 Z2490 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3767⟩,⟨⟨(R Z774 u80 80),Z5072,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z6034,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u56 Z2647 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4104 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4215 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5124 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z6128,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u56 Z2789 56),(R (R Z7439 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z166,(R Z4563 u100 100),Z166,Z166⟩,⟨(R u93 Z1077 93),(R Z5306 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R (R Z3313 u112 112) u124 124) u126 126)⟩,⟨⟨Z466,(R Z4798 u72 72),Z466,Z466⟩,⟨Z1307,(R (R Z5518 u60 60) u124 124),Z1307,Z1307⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6588,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3591⟩,⟨⟨Z579,(R Z4964 u126 126),Z579,Z579⟩,⟨(R Z1461 u124 124),(R (R (R Z5776 u60 60) u100 100) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2522,Z6815,Z2522,Z2522⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4302 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z5176 u126 126),Z979,Z979⟩,⟨Z1712,Z6172,Z1712,Z1712⟩,⟨(R u113 Z2927 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4692,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1146,Z5341,Z1146,Z1146⟩,⟨Z2176,Z6408,Z2176,Z2176⟩,Z3339⟩,⟨⟨Z500,(R Z4831 u72 72),Z500,Z500⟩,⟨Z1355,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1355,Z1355⟩,⟨Z2329,Z6668,Z2329,Z2329⟩,Z3642⟩,⟨⟨Z611,(R Z5000 u126 126),Z611,Z611⟩,⟨(R u93 Z1491 93),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2555 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3989 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4363 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z5208,Z998,Z998⟩,⟨Z1820,Z6238,Z1820,Z1820⟩,⟨Z3011,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z294 u72 72),(R Z4740 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1198 u88 88),(R (R Z5416 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,Z3422⟩,⟨⟨Z522,(R (R Z4887 u72 72) u126 126),Z522,Z522⟩,⟨Z1396,(R Z5641 u126 126),Z1396,Z1396⟩,⟨(R u45 Z2398 45),Z6739,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3735⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5054 u60 60) u124 124) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z6004,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2602 113),Z7140,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4471,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,Z5246,Z1024,Z1024⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6298 u16 16) u80 80),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7622 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4769 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1215 24),(R Z5459 u112 112),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2238,Z6546,Z2238,Z2238⟩,Z3491⟩,⟨⟨Z551,Z4922,Z551,Z551⟩,⟨Z1421,Z5697,Z1421,Z1421⟩,⟨(R u49 Z2505 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5088,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z6050,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7398 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4242 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R Z5135 u60 60) u124 124),Z933,Z933⟩,⟨(R Z1654 u88 88),Z6136,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u103 Z2829 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4580 u60 60) u100 100) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1095,Z5313,Z1095,Z1095⟩,⟨(R u109 Z2122 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317⟩,⟨⟨Z476,(R Z4802 u72 72),Z476,Z476⟩,⟨Z1321,(R Z5527 u112 112),Z1321,Z1321⟩,⟨(R u45 Z2302 45),(R Z6600 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3614⟩,⟨⟨(R Z587 u16 16),Z4972,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1471 29),(R (R (R Z5787 u60 60) u100 100) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2526 49),Z6852,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R (R Z5184 u60 60) u112 112) u124 124),Z985,Z985⟩,⟨(R Z1737 u38 38),Z6184,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2953,(R (R Z7471 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z258,(R (R (R Z4722 u60 60) u124 124) u126 126),Z258,Z258⟩,⟨(R u24 Z1152 24),(R (R Z5360 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2182,Z6416,Z2182,Z2182⟩,Z3357⟩,⟨⟨Z504,(R Z4838 u72 72),Z504,Z504⟩,⟨Z1359,(R Z5593 u112 112),Z1359,Z1359⟩,⟨(R u45 Z2335 45),(R Z6688 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3656⟩,⟨⟨Z615,(R Z5010 u126 126),Z615,Z615⟩,⟨(R u93 Z1495 93),Z5966,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2574,Z6956,Z2574,Z2574⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4410 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1002 24),(R Z5217 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1827,Z6256,Z1827,Z1827⟩,⟨Z3038,(R Z7500 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z308,(R Z4750 u72 72),Z308,Z308⟩,⟨(R u24 Z1203 24),(R Z5426 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2217,Z6510,Z2217,Z2217⟩,Z3451⟩,⟨⟨Z531,(R (R (R (R Z4901 u60 60) u72 72) u124 124) u126 126),Z531,Z531⟩,⟨Z1407,(R (R Z5651 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6750,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3756⟩,⟨⟨Z722,Z5059,Z722,Z722⟩,⟨(R u93 Z1527 93),Z6014,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2612 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4042 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4504 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,(R Z5258 u100 100),Z1031,Z1031⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6309 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z3181 u64 64),Z7777,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4774 u72 72) u100 100),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2242,Z6554,Z2242,Z2242⟩,Z3500⟩,⟨⟨Z560,Z4931,Z560,Z560⟩,⟨Z1430,(R (R Z5706 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u113 Z2509 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5099 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z6078,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2682 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4248 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5146 u126 126),Z958,Z958⟩,⟨(R (R Z1658 u80 80) u88 88),Z6148,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u103 Z2833 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4656 u112 112),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u24 Z1111 24),(R (R Z5324 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,Z3321⟩,⟨⟨Z488,(R Z4812 u72 72),Z488,Z488⟩,⟨Z1328,(R (R Z5539 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u109 Z2316 109),Z6638,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3619⟩,⟨⟨Z594,(R Z4977 u126 126),Z594,Z594⟩,⟨(R u29 Z1483 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2530 49),Z6864,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z990 24),Z5193,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨Z2982,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4727 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1167,(R Z5371 u126 126),Z1167,Z1167⟩,⟨Z2186,Z6430,Z2186,Z2186⟩,Z3375⟩,⟨⟨Z508,(R Z4848 u72 72),Z508,Z508⟩,⟨Z1370,(R Z5606 u126 126),Z1370,Z1370⟩,⟨(R u109 Z2362 109),(R Z6706 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3703⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5019 u100 100) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2578 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4444,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1006 24),Z5228,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,Z6270,Z1834,Z1834⟩,⟨Z3044,Z7532,Z3044,Z3044⟩⟩,⟨⟨(R Z322 u39 39),(R Z4755 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1207 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2224,Z6520,Z2224,Z2224⟩,Z3458⟩,⟨⟨Z542,Z4906,Z542,Z542⟩,⟨Z1411,(R Z5661 u126 126),Z1411,Z1411⟩,⟨(R (R Z2458 u16 16) u64 64),Z6760,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3761⟩,⟨⟨Z768,Z5066,Z768,Z768⟩,⟨(R u93 Z1532 93),Z6022,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4055⟩⟩,⟨⟨⟨Z141,Z4527,Z141,Z141⟩,⟨(R Z1038 u88 88),Z5267,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z6314 u16 16) u80 80),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4783 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5496 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2249,(R Z6568 u64 64),Z2249,Z2249⟩,Z3506⟩,⟨⟨Z564,(R (R Z4949 u60 60) u124 124),Z564,Z564⟩,⟨Z1442,Z5737,Z1442,Z1442⟩,⟨(R u113 Z2513 113),Z6793,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3855⟩,⟨⟨Z904,Z5108,Z904,Z904⟩,⟨(R u93 Z1583 93),Z6088,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2734,(R (R Z7413 u16 16) u80 80),Z2734,Z2734⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4203,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z5114,Z922,Z922⟩,⟨(R u93 Z1594 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u102 Z2779 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z162,(R Z4545 u126 126),Z162,Z162⟩,⟨Z1065,(R (R Z5300 u60 60) u124 124),Z1065,Z1065⟩,⟨Z2083,(R (R Z6326 u16 16) u80 80),Z2083,Z2083⟩,Z3263⟩,⟨⟨Z459,(R Z4792 u72 72),Z459,Z459⟩,⟨(R u93 Z1292 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2272,Z6582,Z2272,Z2272⟩,Z3581⟩,⟨⟨Z573,Z4955,Z573,Z573⟩,⟨Z1451,(R (R Z5751 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4258,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5156 u100 100),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7456 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4683 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R Z5335 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2165,Z6382,Z2165,Z2165⟩,Z3331⟩,⟨⟨Z497,(R (R (R Z4823 u60 60) u72 72) u124 124),Z497,Z497⟩,⟨Z1349,(R (R Z5574 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u109 Z2323 109),Z6660,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3637⟩,⟨⟨Z605,Z4991,Z605,Z605⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2551 113),Z6879,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4358 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z995 24),(R Z5203 u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1808 103),Z6228,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2996 u124 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4737 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1195 u88 88),(R (R Z5410 u112 112) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z6440,Z2198,Z2198⟩,Z3412⟩,⟨⟨Z513,(R (R Z4862 u72 72) u100 100),Z513,Z513⟩,⟨Z1389,(R Z5636 u126 126),Z1389,Z1389⟩,⟨(R u45 Z2386 45),Z6732,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3722⟩,⟨⟨Z671,(R (R Z5044 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1504 29),Z5992,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2589 49),Z7086,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4459 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,(R Z5242 u112 112),Z1018,Z1018⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6284,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z3050 u124 124),(R Z7587 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z343,(R (R Z4766 u72 72) u126 126),Z343,Z343⟩,⟨(R u24 Z1212 24),(R Z5452 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2235,Z6536,Z2235,Z2235⟩,Z3467⟩,⟨⟨Z547,(R (R Z4918 u60 60) u124 124),Z547,Z547⟩,⟨Z1416,Z5692,Z1416,Z1416⟩,⟨(R u49 Z2494 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3769⟩,⟨⟨Z776,Z5074,Z776,Z776⟩,⟨(R u29 Z1556 29),Z6038,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2652 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z5126,Z927,Z927⟩,⟨Z1639,Z6130,Z1639,Z1639⟩,⟨(R u56 Z2796 56),(R (R Z7442 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z167,(R Z4567 u100 100),Z167,Z167⟩,⟨(R u93 Z1082 93),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨Z471,(R Z4799 u72 72),Z471,Z471⟩,⟨Z1310,Z5521,Z1310,Z1310⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6592,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3595⟩,⟨⟨Z580,Z4965,Z580,Z580⟩,⟨(R Z1462 u124 124),(R Z5778 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2523 49),(R Z6817 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z981,Z5177,Z981,Z981⟩,⟨(R Z1733 u38 38),(R (R Z6173 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2933 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z247,(R (R (R Z4698 u60 60) u112 112) u124 124),Z247,Z247⟩,⟨(R Z1147 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2177,Z6410,Z2177,Z2177⟩,Z3351⟩,⟨⟨Z501,(R (R (R Z4835 u60 60) u72 72) u124 124),Z501,Z501⟩,⟨Z1356,(R (R Z5585 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u45 Z2330 45),(R Z6672 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3645⟩,⟨⟨(R Z612 u80 80),(R Z5002 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1492 93),Z5954,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨Z87,(R Z4364 u126 126),Z87,Z87⟩,⟨Z999,Z5209,Z999,Z999⟩,⟨Z1821,Z6244,Z1821,Z1821⟩,⟨Z3018,Z7490,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4744 u72 72),Z300,Z300⟩,⟨(R Z1199 u88 88),Z5420,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,Z6498,Z2211,Z2211⟩,Z3427⟩,⟨⟨Z524,(R Z4888 u72 72),Z524,Z524⟩,⟨Z1401,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1401,Z1401⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6741,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3737⟩,⟨⟨(R Z719 u80 80),(R (R Z5055 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z6008,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2603 113),Z7143,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4476 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z5251,Z1025,Z1025⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6300 u16 16) u80 80),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7623,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4770 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5461 u60 60) u124 124),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2239,Z6548,Z2239,Z2239⟩,Z3495⟩,⟨⟨Z555,Z4924,Z555,Z555⟩,⟨Z1424,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1424,Z1424⟩,⟨(R u113 Z2506 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5090,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z6062,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7400 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4243 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R Z5136 u126 126),Z934,Z934⟩,⟨(R Z1655 u80 80),Z6142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u103 Z2830 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4584 u100 100) u126 126),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1105,Z5316,Z1105,Z1105⟩,⟨Z2136,(R (R Z6344 u16 16) u80 80),Z2136,Z2136⟩,Z3318⟩,⟨⟨Z478,(R Z4806 u72 72),Z478,Z478⟩,⟨Z1322,(R (R Z5529 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u45 Z2312 45),Z6630,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3615⟩,⟨⟨(R Z588 u16 16),Z4973,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2527 49),Z6853,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R (R Z5190 u60 60) u124 124) u126 126),Z986,Z986⟩,⟨(R u102 Z1755 102),Z6192,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2964,(R (R Z7472 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z261,(R (R (R Z4723 u60 60) u124 124) u126 126),Z261,Z261⟩,⟨(R u24 Z1154 24),Z5362,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2183,Z6424,Z2183,Z2183⟩,Z3359⟩,⟨⟨Z505,(R (R Z4839 u72 72) u100 100),Z505,Z505⟩,⟨Z1360,(R (R Z5595 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2336 45),Z6696,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3661⟩,⟨⟨(R Z616 u80 80),Z5011,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),Z5968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,Z7058,Z2575,Z2575⟩,(R Z4005 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4411 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,(R (R Z5219 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1828,Z6258,Z1828,Z1828⟩,⟨Z3041,Z7516,Z3041,Z3041⟩⟩,⟨⟨Z314,(R Z4751 u72 72),Z314,Z314⟩,⟨(R u24 Z1204 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2218,Z6512,Z2218,Z2218⟩,Z3452⟩,⟨⟨Z536,(R (R (R Z4902 u60 60) u72 72) u124 124),Z536,Z536⟩,⟨Z1408,(R Z5653 u100 100),Z1408,Z1408⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6751,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3758⟩,⟨⟨(R Z746 u16 16),Z5060,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),Z6016,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2613 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4043 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z5261,Z1035,Z1035⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z6310 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z3182 u64 64),Z7778,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4777 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5491 u60 60) u124 124),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2243,Z6556,Z2243,Z2243⟩,Z3501⟩,⟨⟨Z561,(R Z4932 u112 112),Z561,Z561⟩,⟨(R Z1437 u60 60),(R (R (R Z5714 u60 60) u100 100) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2510 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5100 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z6080,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2708 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4251,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z5147,Z959,Z959⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2835 u120 120),(R (R Z7451 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4662 u60 60) u124 124),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1114,Z5328,Z1114,Z1114⟩,⟨Z2156,Z6362,Z2156,Z2156⟩,Z3323⟩,⟨⟨Z489,(R Z4814 u72 72),Z489,Z489⟩,⟨Z1336,(R Z5540 u126 126),Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z6640,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3620⟩,⟨⟨Z595,Z4980,Z595,Z595⟩,⟨(R u93 Z1484 93),(R Z5852 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2531 49),Z6865,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3973 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4331 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z5194,Z991,Z991⟩,⟨(R Z1787 u39 39),Z6200,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2992,(R (R Z7480 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z281,(R (R Z4728 u60 60) u124 124),Z281,Z281⟩,⟨Z1186,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1186,Z1186⟩,⟨Z2187,Z6432,Z2187,Z2187⟩,Z3378⟩,⟨⟨Z509,(R (R (R Z4856 u60 60) u72 72) u124 124),Z509,Z509⟩,⟨Z1376,Z5607,Z1376,Z1376⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6708 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5020 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u49 Z2579 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4021 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4450 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1007 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1838,Z6272,Z1838,Z1838⟩,⟨(R Z3046 u124 124),Z7536,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4756 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5441 u126 126),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2225,Z6524,Z2225,Z2225⟩,Z3460⟩,⟨⟨Z543,Z4907,Z543,Z543⟩,⟨Z1412,Z5662,Z1412,Z1412⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6766,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3762⟩,⟨⟨(R Z771 u80 80),(R Z5068 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z6024,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2617 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4079⟩⟩,⟨⟨⟨Z158,Z4531,Z158,Z158⟩,⟨(R Z1040 u88 88),(R (R (R Z5274 u60 60) u100 100) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6316 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3242⟩,⟨⟨(R u65 Z441 65),(R Z4784 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),(R Z5497 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2253,Z6574,Z2253,Z2253⟩,Z3524⟩,⟨⟨Z565,(R Z4950 u126 126),Z565,Z565⟩,⟨Z1444,(R (R Z5740 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u113 Z2514 113),Z6797,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3857⟩,⟨⟨Z906,Z5109,Z906,Z906⟩,⟨(R u93 Z1590 93),Z6090,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2736 56),(R (R Z7414 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩,(R Z4182 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23436 ok23436)
